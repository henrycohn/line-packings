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
private theorem box17503_12_gram1836_run : box17503_12_gram1835_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1835_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1835_left

private def box17503_12_gram1836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1835_left 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1836_left : Option (Grid 11) := box17503_12_gram1836_leftRows.map Grid.ofRows
private theorem box17503_12_gram1836_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1835_left 0 0 1 8 (127412003606019) false = box17503_12_gram1836_left := by decide +kernel

private def box17503_12_gram1836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1835_left 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1836_right : Option (Grid 11) := box17503_12_gram1836_rightRows.map Grid.ofRows
private theorem box17503_12_gram1836_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1835_left 0 0 1 8 (127412003606019) true = box17503_12_gram1836_right := by decide +kernel

private def box17503_12_gram1837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1836_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram1837_run0 : Option (Grid 11) := box17503_12_gram1837_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1837_run0_eq : (box17503_12_gram1836_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1837_run0 := by decide +kernel

private theorem box17503_12_gram1837_run : box17503_12_gram1836_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1837_run0 :=
  box17503_12_gram1837_run0_eq

private def box17503_12_gram1837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1837_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1837_left : Option (Grid 11) := box17503_12_gram1837_leftRows.map Grid.ofRows
private theorem box17503_12_gram1837_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1837_run0 0 0 1 10 (162524551325042) false = box17503_12_gram1837_left := by decide +kernel

private def box17503_12_gram1837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1837_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1837_right : Option (Grid 11) := box17503_12_gram1837_rightRows.map Grid.ofRows
private theorem box17503_12_gram1837_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1837_run0 0 0 1 10 (162524551325042) true = box17503_12_gram1837_right := by decide +kernel

private def box17503_12_gram1838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1837_left.bind (run row17503Orientation.signs 3 0x91a451a4a081))).map Grid.toRows)
private def box17503_12_gram1838_run0 : Option (Grid 11) := box17503_12_gram1838_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1838_run0_eq : (box17503_12_gram1837_left.bind (run row17503Orientation.signs 3 0x91a451a4a081)) = box17503_12_gram1838_run0 := by decide +kernel

private theorem box17503_12_gram1838_run : box17503_12_gram1837_left.bind (run row17503Orientation.signs 3 0x91a451a4a081) = box17503_12_gram1838_run0 :=
  box17503_12_gram1838_run0_eq

private def box17503_12_gram1838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1838_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1838_left : Option (Grid 11) := box17503_12_gram1838_leftRows.map Grid.ofRows
private theorem box17503_12_gram1838_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1838_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1838_left := by decide +kernel

private def box17503_12_gram1838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1838_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1838_right : Option (Grid 11) := box17503_12_gram1838_rightRows.map Grid.ofRows
private theorem box17503_12_gram1838_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1838_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1838_right := by decide +kernel

private def box17503_12_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1838_left.bind (run row17503Orientation.signs 8 0x9041a28582a0a28582a0a28582a054a14081a25153a851a884a1a381))).map Grid.toRows)
private def box17503_12_gram1839_run0 : Option (Grid 11) := box17503_12_gram1839_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1839_run0_eq : (box17503_12_gram1838_left.bind (run row17503Orientation.signs 8 0x9041a28582a0a28582a0a28582a054a14081a25153a851a884a1a381)) = box17503_12_gram1839_run0 := by decide +kernel

private def box17503_12_gram1839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1839_run0.bind (run row17503Orientation.signs 6 0x9041a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram1839_run8 : Option (Grid 11) := box17503_12_gram1839_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1839_run8_eq : (box17503_12_gram1839_run0.bind (run row17503Orientation.signs 6 0x9041a28582a0a28582a0a285)) = box17503_12_gram1839_run8 := by decide +kernel

private theorem box17503_12_gram1839_run : box17503_12_gram1838_left.bind (run row17503Orientation.signs 14 0x9041a28582a0a28582a0a28582a054a14081a25153a851a884a1a381) = box17503_12_gram1839_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9041a28582a0a28582a0a28582a054a14081a25153a851a884a1a381 box17503_12_gram1839_run0_eq (box17503_12_gram1839_run8_eq)

private def box17503_12_gram1839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1839_run8 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1839_left : Option (Grid 11) := box17503_12_gram1839_leftRows.map Grid.ofRows
private theorem box17503_12_gram1839_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1839_run8 0 0 1 8 (115346340908974) false = box17503_12_gram1839_left := by decide +kernel

private def box17503_12_gram1839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1839_run8 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1839_right : Option (Grid 11) := box17503_12_gram1839_rightRows.map Grid.ofRows
private theorem box17503_12_gram1839_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1839_run8 0 0 1 8 (115346340908974) true = box17503_12_gram1839_right := by decide +kernel

private def box17503_12_gram1840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1839_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1840_run0 : Option (Grid 11) := box17503_12_gram1840_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1840_run0_eq : (box17503_12_gram1839_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a050a89184954384a193814381a0818031)) = box17503_12_gram1840_run0 := by decide +kernel

private def box17503_12_gram1840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1840_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a98121a0))).map Grid.toRows)
private def box17503_12_gram1840_run8 : Option (Grid 11) := box17503_12_gram1840_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1840_run8_eq : (box17503_12_gram1840_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a98121a0)) = box17503_12_gram1840_run8 := by decide +kernel

private theorem box17503_12_gram1840_run : box17503_12_gram1839_left.bind (run row17503Orientation.signs 14 0x809490a2905292a1a98121a050a89184954384a193814381a0818031) = box17503_12_gram1840_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a98121a050a89184954384a193814381a0818031 box17503_12_gram1840_run0_eq (box17503_12_gram1840_run8_eq)

def box17503_12_gram1840 : Tree 11 := .close 14 0x809490a2905292a1a98121a050a89184954384a193814381a0818031
private theorem box17503_12_gram1840_checked : box17503_12_gram1840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1839_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1840_run (by decide +kernel)

private def box17503_12_gram1841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1839_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a050a891849084a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1841_run0 : Option (Grid 11) := box17503_12_gram1841_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1841_run0_eq : (box17503_12_gram1839_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a050a891849084a943954384a1a981a38193814381a0818031)) = box17503_12_gram1841_run0 := by decide +kernel

private def box17503_12_gram1841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1841_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a050a891849084a943))).map Grid.toRows)
private def box17503_12_gram1841_run8 : Option (Grid 11) := box17503_12_gram1841_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1841_run8_eq : (box17503_12_gram1841_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a050a891849084a943)) = box17503_12_gram1841_run8 := by decide +kernel

private def box17503_12_gram1841_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1841_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a2859052))).map Grid.toRows)
private def box17503_12_gram1841_run16 : Option (Grid 11) := box17503_12_gram1841_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1841_run16_eq : (box17503_12_gram1841_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a2859052)) = box17503_12_gram1841_run16 := by decide +kernel

private def box17503_12_gram1841_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1841_run16.bind (run row17503Orientation.signs 2 0x90a2a092))).map Grid.toRows)
private def box17503_12_gram1841_run24 : Option (Grid 11) := box17503_12_gram1841_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1841_run24_eq : (box17503_12_gram1841_run16.bind (run row17503Orientation.signs 2 0x90a2a092)) = box17503_12_gram1841_run24 := by decide +kernel

private theorem box17503_12_gram1841_run : box17503_12_gram1839_right.bind (run row17503Orientation.signs 26 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a050a891849084a943954384a1a981a38193814381a0818031) = box17503_12_gram1841_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a050a891849084a943954384a1a981a38193814381a0818031 box17503_12_gram1841_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a050a891849084a943 box17503_12_gram1841_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2a092905292a19081a9419180a920a2859052 box17503_12_gram1841_run16_eq (box17503_12_gram1841_run24_eq)))

def box17503_12_gram1841 : Tree 11 := .close 26 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a050a891849084a943954384a1a981a38193814381a0818031
private theorem box17503_12_gram1841_checked : box17503_12_gram1841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1839_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1841_run (by decide +kernel)

def box17503_12_gram1839 : Tree 11 := .split 14 0x9041a28582a0a28582a0a28582a054a14081a25153a851a884a1a381 1 8 (115346340908974) box17503_12_gram1840 box17503_12_gram1841
private theorem box17503_12_gram1839_checked : box17503_12_gram1839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1838_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1839_run box17503_12_gram1839_left_eq box17503_12_gram1839_right_eq box17503_12_gram1840_checked box17503_12_gram1841_checked

private def box17503_12_gram1842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1838_right.bind (run row17503Orientation.signs 8 0x9580a285918484a082a021a0a28582a0a28582a0908454a14081a251904184a053a851a850a840a1a381a081))).map Grid.toRows)
private def box17503_12_gram1842_run0 : Option (Grid 11) := box17503_12_gram1842_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1842_run0_eq : (box17503_12_gram1838_right.bind (run row17503Orientation.signs 8 0x9580a285918484a082a021a0a28582a0a28582a0908454a14081a251904184a053a851a850a840a1a381a081)) = box17503_12_gram1842_run0 := by decide +kernel

private def box17503_12_gram1842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1842_run0.bind (run row17503Orientation.signs 8 0x9580a285918484a082a021a0a28582a0a28582a0908454a14081a251))).map Grid.toRows)
private def box17503_12_gram1842_run8 : Option (Grid 11) := box17503_12_gram1842_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1842_run8_eq : (box17503_12_gram1842_run0.bind (run row17503Orientation.signs 8 0x9580a285918484a082a021a0a28582a0a28582a0908454a14081a251)) = box17503_12_gram1842_run8 := by decide +kernel

private def box17503_12_gram1842_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1842_run8.bind (run row17503Orientation.signs 6 0x9580a285918484a082a021a0))).map Grid.toRows)
private def box17503_12_gram1842_run16 : Option (Grid 11) := box17503_12_gram1842_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1842_run16_eq : (box17503_12_gram1842_run8.bind (run row17503Orientation.signs 6 0x9580a285918484a082a021a0)) = box17503_12_gram1842_run16 := by decide +kernel

private theorem box17503_12_gram1842_run : box17503_12_gram1838_right.bind (run row17503Orientation.signs 22 0x9580a285918484a082a021a0a28582a0a28582a0908454a14081a251904184a053a851a850a840a1a381a081) = box17503_12_gram1842_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9580a285918484a082a021a0a28582a0a28582a0908454a14081a251904184a053a851a850a840a1a381a081 box17503_12_gram1842_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9580a285918484a082a021a0a28582a0a28582a0908454a14081a251 box17503_12_gram1842_run8_eq (box17503_12_gram1842_run16_eq))

private def box17503_12_gram1842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1842_run16 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1842_left : Option (Grid 11) := box17503_12_gram1842_leftRows.map Grid.ofRows
private theorem box17503_12_gram1842_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1842_run16 0 0 1 8 (115346340908974) false = box17503_12_gram1842_left := by decide +kernel

private def box17503_12_gram1842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1842_run16 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1842_right : Option (Grid 11) := box17503_12_gram1842_rightRows.map Grid.ofRows
private theorem box17503_12_gram1842_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1842_run16 0 0 1 8 (115346340908974) true = box17503_12_gram1842_right := by decide +kernel

private def box17503_12_gram1843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1842_left.bind (run row17503Orientation.signs 8 0x908490a2905292a1a98184a0918484a1a08140818031))).map Grid.toRows)
private def box17503_12_gram1843_run0 : Option (Grid 11) := box17503_12_gram1843_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1843_run0_eq : (box17503_12_gram1842_left.bind (run row17503Orientation.signs 8 0x908490a2905292a1a98184a0918484a1a08140818031)) = box17503_12_gram1843_run0 := by decide +kernel

private def box17503_12_gram1843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1843_run0.bind (run row17503Orientation.signs 3 0x908490a29052))).map Grid.toRows)
private def box17503_12_gram1843_run8 : Option (Grid 11) := box17503_12_gram1843_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1843_run8_eq : (box17503_12_gram1843_run0.bind (run row17503Orientation.signs 3 0x908490a29052)) = box17503_12_gram1843_run8 := by decide +kernel

private theorem box17503_12_gram1843_run : box17503_12_gram1842_left.bind (run row17503Orientation.signs 11 0x908490a2905292a1a98184a0918484a1a08140818031) = box17503_12_gram1843_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x908490a2905292a1a98184a0918484a1a08140818031 box17503_12_gram1843_run0_eq (box17503_12_gram1843_run8_eq)

def box17503_12_gram1843 : Tree 11 := .close 11 0x908490a2905292a1a98184a0918484a1a08140818031
private theorem box17503_12_gram1843_checked : box17503_12_gram1843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1842_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1843_run (by decide +kernel)

private def box17503_12_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1842_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a92050a892859184a9439543905284a192a1a981a38193814381a08190818031))).map Grid.toRows)
private def box17503_12_gram1844_run0 : Option (Grid 11) := box17503_12_gram1844_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1844_run0_eq : (box17503_12_gram1842_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a92050a892859184a9439543905284a192a1a981a38193814381a08190818031)) = box17503_12_gram1844_run0 := by decide +kernel

private def box17503_12_gram1844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1844_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a92050a892859184a9439543905284a1))).map Grid.toRows)
private def box17503_12_gram1844_run8 : Option (Grid 11) := box17503_12_gram1844_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1844_run8_eq : (box17503_12_gram1844_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a92050a892859184a9439543905284a1)) = box17503_12_gram1844_run8 := by decide +kernel

private def box17503_12_gram1844_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1844_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0))).map Grid.toRows)
private def box17503_12_gram1844_run16 : Option (Grid 11) := box17503_12_gram1844_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1844_run16_eq : (box17503_12_gram1844_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0)) = box17503_12_gram1844_run16 := by decide +kernel

private theorem box17503_12_gram1844_run : box17503_12_gram1842_right.bind (run row17503Orientation.signs 21 0x809490a2905292a121a0a92050a892859184a9439543905284a192a1a981a38193814381a08190818031) = box17503_12_gram1844_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a121a0a92050a892859184a9439543905284a192a1a981a38193814381a08190818031 box17503_12_gram1844_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a121a0a92050a892859184a9439543905284a1 box17503_12_gram1844_run8_eq (box17503_12_gram1844_run16_eq))

def box17503_12_gram1844 : Tree 11 := .close 21 0x809490a2905292a121a0a92050a892859184a9439543905284a192a1a981a38193814381a08190818031
private theorem box17503_12_gram1844_checked : box17503_12_gram1844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1842_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1844_run (by decide +kernel)

def box17503_12_gram1842 : Tree 11 := .split 22 0x9580a285918484a082a021a0a28582a0a28582a0908454a14081a251904184a053a851a850a840a1a381a081 1 8 (115346340908974) box17503_12_gram1843 box17503_12_gram1844
private theorem box17503_12_gram1842_checked : box17503_12_gram1842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1838_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1842_run box17503_12_gram1842_left_eq box17503_12_gram1842_right_eq box17503_12_gram1843_checked box17503_12_gram1844_checked

def box17503_12_gram1838 : Tree 11 := .split 3 0x91a451a4a081 8 10 (-87961694398549) box17503_12_gram1839 box17503_12_gram1842
private theorem box17503_12_gram1838_checked : box17503_12_gram1838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1837_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1838_run box17503_12_gram1838_left_eq box17503_12_gram1838_right_eq box17503_12_gram1839_checked box17503_12_gram1842_checked

private def box17503_12_gram1845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1837_right.bind (run row17503Orientation.signs 3 0x91a451a4a981))).map Grid.toRows)
private def box17503_12_gram1845_run0 : Option (Grid 11) := box17503_12_gram1845_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1845_run0_eq : (box17503_12_gram1837_right.bind (run row17503Orientation.signs 3 0x91a451a4a981)) = box17503_12_gram1845_run0 := by decide +kernel

private theorem box17503_12_gram1845_run : box17503_12_gram1837_right.bind (run row17503Orientation.signs 3 0x91a451a4a981) = box17503_12_gram1845_run0 :=
  box17503_12_gram1845_run0_eq

private def box17503_12_gram1845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1845_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1845_left : Option (Grid 11) := box17503_12_gram1845_leftRows.map Grid.ofRows
private theorem box17503_12_gram1845_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1845_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1845_left := by decide +kernel

private def box17503_12_gram1845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1845_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1845_right : Option (Grid 11) := box17503_12_gram1845_rightRows.map Grid.ofRows
private theorem box17503_12_gram1845_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1845_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1845_right := by decide +kernel

private def box17503_12_gram1846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1845_left.bind (run row17503Orientation.signs 6 0x903191a4a981938191a882a5))).map Grid.toRows)
private def box17503_12_gram1846_run0 : Option (Grid 11) := box17503_12_gram1846_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1846_run0_eq : (box17503_12_gram1845_left.bind (run row17503Orientation.signs 6 0x903191a4a981938191a882a5)) = box17503_12_gram1846_run0 := by decide +kernel

private theorem box17503_12_gram1846_run : box17503_12_gram1845_left.bind (run row17503Orientation.signs 6 0x903191a4a981938191a882a5) = box17503_12_gram1846_run0 :=
  box17503_12_gram1846_run0_eq

private def box17503_12_gram1846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1846_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1846_left : Option (Grid 11) := box17503_12_gram1846_leftRows.map Grid.ofRows
private theorem box17503_12_gram1846_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1846_run0 0 0 1 8 (115346340908974) false = box17503_12_gram1846_left := by decide +kernel

private def box17503_12_gram1846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1846_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1846_right : Option (Grid 11) := box17503_12_gram1846_rightRows.map Grid.ofRows
private theorem box17503_12_gram1846_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1846_run0 0 0 1 8 (115346340908974) true = box17503_12_gram1846_right := by decide +kernel

private def box17503_12_gram1847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1846_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285906292a1908182a095a8a28591a4a9439543605254a19381438182a0a25053a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1847_run0 : Option (Grid 11) := box17503_12_gram1847_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1847_run0_eq : (box17503_12_gram1846_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285906292a1908182a095a8a28591a4a9439543605254a19381438182a0a25053a851a850a884a1a381a0818031)) = box17503_12_gram1847_run0 := by decide +kernel

private def box17503_12_gram1847_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1847_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285906292a1908182a095a8a28591a4a9439543605254a19381438182a0))).map Grid.toRows)
private def box17503_12_gram1847_run8 : Option (Grid 11) := box17503_12_gram1847_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1847_run8_eq : (box17503_12_gram1847_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285906292a1908182a095a8a28591a4a9439543605254a19381438182a0)) = box17503_12_gram1847_run8 := by decide +kernel

private def box17503_12_gram1847_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1847_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285906292a1908182a095a8a285))).map Grid.toRows)
private def box17503_12_gram1847_run16 : Option (Grid 11) := box17503_12_gram1847_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1847_run16_eq : (box17503_12_gram1847_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285906292a1908182a095a8a285)) = box17503_12_gram1847_run16 := by decide +kernel

private def box17503_12_gram1847_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1847_run16.bind (run row17503Orientation.signs 4 0x90a2a0929052a920))).map Grid.toRows)
private def box17503_12_gram1847_run24 : Option (Grid 11) := box17503_12_gram1847_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1847_run24_eq : (box17503_12_gram1847_run16.bind (run row17503Orientation.signs 4 0x90a2a0929052a920)) = box17503_12_gram1847_run24 := by decide +kernel

private theorem box17503_12_gram1847_run : box17503_12_gram1846_left.bind (run row17503Orientation.signs 28 0x90a2a0929052a920a2859285906292a1908182a095a8a28591a4a9439543605254a19381438182a0a25053a851a850a884a1a381a0818031) = box17503_12_gram1847_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90a2a0929052a920a2859285906292a1908182a095a8a28591a4a9439543605254a19381438182a0a25053a851a850a884a1a381a0818031 box17503_12_gram1847_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90a2a0929052a920a2859285906292a1908182a095a8a28591a4a9439543605254a19381438182a0 box17503_12_gram1847_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2a0929052a920a2859285906292a1908182a095a8a285 box17503_12_gram1847_run16_eq (box17503_12_gram1847_run24_eq)))

def box17503_12_gram1847 : Tree 11 := .close 28 0x90a2a0929052a920a2859285906292a1908182a095a8a28591a4a9439543605254a19381438182a0a25053a851a850a884a1a381a0818031
private theorem box17503_12_gram1847_checked : box17503_12_gram1847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1846_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1847_run (by decide +kernel)

private def box17503_12_gram1848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1846_right.bind (run row17503Orientation.signs 8 0x504242a04296928582a0648095a8a9439543605254a1938143814081a251215053a851a850a886a787a184a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1848_run0 : Option (Grid 11) := box17503_12_gram1848_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1848_run0_eq : (box17503_12_gram1846_right.bind (run row17503Orientation.signs 8 0x504242a04296928582a0648095a8a9439543605254a1938143814081a251215053a851a850a886a787a184a1a381a0818031)) = box17503_12_gram1848_run0 := by decide +kernel

private def box17503_12_gram1848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1848_run0.bind (run row17503Orientation.signs 8 0x504242a04296928582a0648095a8a9439543605254a1938143814081a251215053a8))).map Grid.toRows)
private def box17503_12_gram1848_run8 : Option (Grid 11) := box17503_12_gram1848_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1848_run8_eq : (box17503_12_gram1848_run0.bind (run row17503Orientation.signs 8 0x504242a04296928582a0648095a8a9439543605254a1938143814081a251215053a8)) = box17503_12_gram1848_run8 := by decide +kernel

private def box17503_12_gram1848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1848_run8.bind (run row17503Orientation.signs 8 0x504242a04296928582a0648095a8a9439543))).map Grid.toRows)
private def box17503_12_gram1848_run16 : Option (Grid 11) := box17503_12_gram1848_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1848_run16_eq : (box17503_12_gram1848_run8.bind (run row17503Orientation.signs 8 0x504242a04296928582a0648095a8a9439543)) = box17503_12_gram1848_run16 := by decide +kernel

private def box17503_12_gram1848_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1848_run16.bind (run row17503Orientation.signs 1 0x5042))).map Grid.toRows)
private def box17503_12_gram1848_run24 : Option (Grid 11) := box17503_12_gram1848_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1848_run24_eq : (box17503_12_gram1848_run16.bind (run row17503Orientation.signs 1 0x5042)) = box17503_12_gram1848_run24 := by decide +kernel

private theorem box17503_12_gram1848_run : box17503_12_gram1846_right.bind (run row17503Orientation.signs 25 0x504242a04296928582a0648095a8a9439543605254a1938143814081a251215053a851a850a886a787a184a1a381a0818031) = box17503_12_gram1848_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x504242a04296928582a0648095a8a9439543605254a1938143814081a251215053a851a850a886a787a184a1a381a0818031 box17503_12_gram1848_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x504242a04296928582a0648095a8a9439543605254a1938143814081a251215053a8 box17503_12_gram1848_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x504242a04296928582a0648095a8a9439543 box17503_12_gram1848_run16_eq (box17503_12_gram1848_run24_eq)))

def box17503_12_gram1848 : Tree 11 := .close 25 0x504242a04296928582a0648095a8a9439543605254a1938143814081a251215053a851a850a886a787a184a1a381a0818031
private theorem box17503_12_gram1848_checked : box17503_12_gram1848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1846_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1848_run (by decide +kernel)

def box17503_12_gram1846 : Tree 11 := .split 6 0x903191a4a981938191a882a5 1 8 (115346340908974) box17503_12_gram1847 box17503_12_gram1848
private theorem box17503_12_gram1846_checked : box17503_12_gram1846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1845_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1846_run box17503_12_gram1846_left_eq box17503_12_gram1846_right_eq box17503_12_gram1847_checked box17503_12_gram1848_checked

private def box17503_12_gram1849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1845_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_12_gram1849_run0 : Option (Grid 11) := box17503_12_gram1849_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1849_run0_eq : (box17503_12_gram1845_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a381a081)) = box17503_12_gram1849_run0 := by decide +kernel

private def box17503_12_gram1849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1849_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285904182a0))).map Grid.toRows)
private def box17503_12_gram1849_run8 : Option (Grid 11) := box17503_12_gram1849_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1849_run8_eq : (box17503_12_gram1849_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285904182a0)) = box17503_12_gram1849_run8 := by decide +kernel

private theorem box17503_12_gram1849_run : box17503_12_gram1845_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a381a081) = box17503_12_gram1849_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a381a081 box17503_12_gram1849_run0_eq (box17503_12_gram1849_run8_eq)

private def box17503_12_gram1849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1849_run8 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1849_left : Option (Grid 11) := box17503_12_gram1849_leftRows.map Grid.ofRows
private theorem box17503_12_gram1849_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1849_run8 0 0 1 8 (115346340908974) false = box17503_12_gram1849_left := by decide +kernel

private def box17503_12_gram1849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1849_run8 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1849_right : Option (Grid 11) := box17503_12_gram1849_rightRows.map Grid.ofRows
private theorem box17503_12_gram1849_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1849_run8 0 0 1 8 (115346340908974) true = box17503_12_gram1849_right := by decide +kernel

private def box17503_12_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1849_left.bind (run row17503Orientation.signs 8 0x90a29052a2859285a943954393814381908182a050a89184908484a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1850_run0 : Option (Grid 11) := box17503_12_gram1850_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1850_run0_eq : (box17503_12_gram1849_left.bind (run row17503Orientation.signs 8 0x90a29052a2859285a943954393814381908182a050a89184908484a1a981a381a0818031)) = box17503_12_gram1850_run0 := by decide +kernel

private def box17503_12_gram1850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1850_run0.bind (run row17503Orientation.signs 8 0x90a29052a2859285a943954393814381908182a0))).map Grid.toRows)
private def box17503_12_gram1850_run8 : Option (Grid 11) := box17503_12_gram1850_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1850_run8_eq : (box17503_12_gram1850_run0.bind (run row17503Orientation.signs 8 0x90a29052a2859285a943954393814381908182a0)) = box17503_12_gram1850_run8 := by decide +kernel

private def box17503_12_gram1850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1850_run8.bind (run row17503Orientation.signs 2 0x90a29052))).map Grid.toRows)
private def box17503_12_gram1850_run16 : Option (Grid 11) := box17503_12_gram1850_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1850_run16_eq : (box17503_12_gram1850_run8.bind (run row17503Orientation.signs 2 0x90a29052)) = box17503_12_gram1850_run16 := by decide +kernel

private theorem box17503_12_gram1850_run : box17503_12_gram1849_left.bind (run row17503Orientation.signs 18 0x90a29052a2859285a943954393814381908182a050a89184908484a1a981a381a0818031) = box17503_12_gram1850_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90a29052a2859285a943954393814381908182a050a89184908484a1a981a381a0818031 box17503_12_gram1850_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90a29052a2859285a943954393814381908182a0 box17503_12_gram1850_run8_eq (box17503_12_gram1850_run16_eq))

def box17503_12_gram1850 : Tree 11 := .close 18 0x90a29052a2859285a943954393814381908182a050a89184908484a1a981a381a0818031
private theorem box17503_12_gram1850_checked : box17503_12_gram1850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1849_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1850_run (by decide +kernel)

private def box17503_12_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1849_right.bind (run row17503Orientation.signs 8 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543905254a192a1938143819081408182a021a053a891a851a890a850a89184a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1851_run0 : Option (Grid 11) := box17503_12_gram1851_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1851_run0_eq : (box17503_12_gram1849_right.bind (run row17503Orientation.signs 8 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543905254a192a1938143819081408182a021a053a891a851a890a850a89184a943954384a1a981a38193814381a0818031)) = box17503_12_gram1851_run0 := by decide +kernel

private def box17503_12_gram1851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1851_run0.bind (run row17503Orientation.signs 8 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543905254a192a1938143819081408182a021a053a891a851a890a850a89184a943))).map Grid.toRows)
private def box17503_12_gram1851_run8 : Option (Grid 11) := box17503_12_gram1851_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1851_run8_eq : (box17503_12_gram1851_run0.bind (run row17503Orientation.signs 8 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543905254a192a1938143819081408182a021a053a891a851a890a850a89184a943)) = box17503_12_gram1851_run8 := by decide +kernel

private def box17503_12_gram1851_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1851_run8.bind (run row17503Orientation.signs 8 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543905254a192a1938143819081408182a0))).map Grid.toRows)
private def box17503_12_gram1851_run16 : Option (Grid 11) := box17503_12_gram1851_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1851_run16_eq : (box17503_12_gram1851_run8.bind (run row17503Orientation.signs 8 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543905254a192a1938143819081408182a0)) = box17503_12_gram1851_run16 := by decide +kernel

private def box17503_12_gram1851_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1851_run16.bind (run row17503Orientation.signs 8 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543))).map Grid.toRows)
private def box17503_12_gram1851_run24 : Option (Grid 11) := box17503_12_gram1851_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1851_run24_eq : (box17503_12_gram1851_run16.bind (run row17503Orientation.signs 8 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543)) = box17503_12_gram1851_run24 := by decide +kernel

private def box17503_12_gram1851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1851_run24.bind (run row17503Orientation.signs 8 0xa92121a09180a940a92021a991a4a092))).map Grid.toRows)
private def box17503_12_gram1851_run32 : Option (Grid 11) := box17503_12_gram1851_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1851_run32_eq : (box17503_12_gram1851_run24.bind (run row17503Orientation.signs 8 0xa92121a09180a940a92021a991a4a092)) = box17503_12_gram1851_run32 := by decide +kernel

private theorem box17503_12_gram1851_run : box17503_12_gram1849_right.bind (run row17503Orientation.signs 40 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543905254a192a1938143819081408182a021a053a891a851a890a850a89184a943954384a1a981a38193814381a0818031) = box17503_12_gram1851_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543905254a192a1938143819081408182a021a053a891a851a890a850a89184a943954384a1a981a38193814381a0818031 box17503_12_gram1851_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543905254a192a1938143819081408182a021a053a891a851a890a850a89184a943 box17503_12_gram1851_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543905254a192a1938143819081408182a0 box17503_12_gram1851_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543 box17503_12_gram1851_run24_eq (box17503_12_gram1851_run32_eq))))

def box17503_12_gram1851 : Tree 11 := .close 40 0xa92121a09180a940a92021a991a4a09290529081a920a285928591a4a9439543905254a192a1938143819081408182a021a053a891a851a890a850a89184a943954384a1a981a38193814381a0818031
private theorem box17503_12_gram1851_checked : box17503_12_gram1851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1849_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1851_run (by decide +kernel)

def box17503_12_gram1849 : Tree 11 := .split 15 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a381a081 1 8 (115346340908974) box17503_12_gram1850 box17503_12_gram1851
private theorem box17503_12_gram1849_checked : box17503_12_gram1849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1845_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1849_run box17503_12_gram1849_left_eq box17503_12_gram1849_right_eq box17503_12_gram1850_checked box17503_12_gram1851_checked

def box17503_12_gram1845 : Tree 11 := .split 3 0x91a451a4a981 8 10 (-87961694398549) box17503_12_gram1846 box17503_12_gram1849
private theorem box17503_12_gram1845_checked : box17503_12_gram1845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1837_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1845_run box17503_12_gram1845_left_eq box17503_12_gram1845_right_eq box17503_12_gram1846_checked box17503_12_gram1849_checked

def box17503_12_gram1837 : Tree 11 := .split 1 0x8031 1 10 (162524551325042) box17503_12_gram1838 box17503_12_gram1845
private theorem box17503_12_gram1837_checked : box17503_12_gram1837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1836_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1837_run box17503_12_gram1837_left_eq box17503_12_gram1837_right_eq box17503_12_gram1838_checked box17503_12_gram1845_checked

private def box17503_12_gram1852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1836_right.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_12_gram1852_run0 : Option (Grid 11) := box17503_12_gram1852_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1852_run0_eq : (box17503_12_gram1836_right.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_12_gram1852_run0 := by decide +kernel

private theorem box17503_12_gram1852_run : box17503_12_gram1836_right.bind (run row17503Orientation.signs 2 0x93818031) = box17503_12_gram1852_run0 :=
  box17503_12_gram1852_run0_eq

private def box17503_12_gram1852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1852_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1852_left : Option (Grid 11) := box17503_12_gram1852_leftRows.map Grid.ofRows
private theorem box17503_12_gram1852_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1852_run0 0 0 1 10 (162524551325042) false = box17503_12_gram1852_left := by decide +kernel

private def box17503_12_gram1852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1852_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1852_right : Option (Grid 11) := box17503_12_gram1852_rightRows.map Grid.ofRows
private theorem box17503_12_gram1852_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1852_run0 0 0 1 10 (162524551325042) true = box17503_12_gram1852_right := by decide +kernel

private def box17503_12_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1852_left.bind (run row17503Orientation.signs 4 0x938191a451a4a031))).map Grid.toRows)
private def box17503_12_gram1853_run0 : Option (Grid 11) := box17503_12_gram1853_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1853_run0_eq : (box17503_12_gram1852_left.bind (run row17503Orientation.signs 4 0x938191a451a4a031)) = box17503_12_gram1853_run0 := by decide +kernel

private theorem box17503_12_gram1853_run : box17503_12_gram1852_left.bind (run row17503Orientation.signs 4 0x938191a451a4a031) = box17503_12_gram1853_run0 :=
  box17503_12_gram1853_run0_eq

private def box17503_12_gram1853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1853_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1853_left : Option (Grid 11) := box17503_12_gram1853_leftRows.map Grid.ofRows
private theorem box17503_12_gram1853_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1853_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1853_left := by decide +kernel

private def box17503_12_gram1853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1853_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1853_right : Option (Grid 11) := box17503_12_gram1853_rightRows.map Grid.ofRows
private theorem box17503_12_gram1853_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1853_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1853_right := by decide +kernel

private def box17503_12_gram1854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1853_left.bind (run row17503Orientation.signs 4 0x903191a850a1a081))).map Grid.toRows)
private def box17503_12_gram1854_run0 : Option (Grid 11) := box17503_12_gram1854_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1854_run0_eq : (box17503_12_gram1853_left.bind (run row17503Orientation.signs 4 0x903191a850a1a081)) = box17503_12_gram1854_run0 := by decide +kernel

private theorem box17503_12_gram1854_run : box17503_12_gram1853_left.bind (run row17503Orientation.signs 4 0x903191a850a1a081) = box17503_12_gram1854_run0 :=
  box17503_12_gram1854_run0_eq

private def box17503_12_gram1854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1854_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1854_left : Option (Grid 11) := box17503_12_gram1854_leftRows.map Grid.ofRows
private theorem box17503_12_gram1854_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1854_run0 0 0 1 8 (139477666303064) false = box17503_12_gram1854_left := by decide +kernel

private def box17503_12_gram1854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1854_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1854_right : Option (Grid 11) := box17503_12_gram1854_rightRows.map Grid.ofRows
private theorem box17503_12_gram1854_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1854_run0 0 0 1 8 (139477666303064) true = box17503_12_gram1854_right := by decide +kernel

private def box17503_12_gram1855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1854_left.bind (run row17503Orientation.signs 8 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1908182a021a095a8a28591a4a943938182a091a4954354a143814081a251215053a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1855_run0 : Option (Grid 11) := box17503_12_gram1855_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1855_run0_eq : (box17503_12_gram1854_left.bind (run row17503Orientation.signs 8 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1908182a021a095a8a28591a4a943938182a091a4954354a143814081a251215053a851a850a884a1a981a381a0818031)) = box17503_12_gram1855_run0 := by decide +kernel

private def box17503_12_gram1855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1855_run0.bind (run row17503Orientation.signs 8 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1908182a021a095a8a28591a4a943938182a091a4954354a143814081a2512150))).map Grid.toRows)
private def box17503_12_gram1855_run8 : Option (Grid 11) := box17503_12_gram1855_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1855_run8_eq : (box17503_12_gram1855_run0.bind (run row17503Orientation.signs 8 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1908182a021a095a8a28591a4a943938182a091a4954354a143814081a2512150)) = box17503_12_gram1855_run8 := by decide +kernel

private def box17503_12_gram1855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1855_run8.bind (run row17503Orientation.signs 8 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1908182a021a095a8a28591a4a9439381))).map Grid.toRows)
private def box17503_12_gram1855_run16 : Option (Grid 11) := box17503_12_gram1855_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1855_run16_eq : (box17503_12_gram1855_run8.bind (run row17503Orientation.signs 8 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1908182a021a095a8a28591a4a9439381)) = box17503_12_gram1855_run16 := by decide +kernel

private def box17503_12_gram1855_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1855_run16.bind (run row17503Orientation.signs 8 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1))).map Grid.toRows)
private def box17503_12_gram1855_run24 : Option (Grid 11) := box17503_12_gram1855_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1855_run24_eq : (box17503_12_gram1855_run16.bind (run row17503Orientation.signs 8 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1)) = box17503_12_gram1855_run24 := by decide +kernel

private def box17503_12_gram1855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1855_run24.bind (run row17503Orientation.signs 8 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943))).map Grid.toRows)
private def box17503_12_gram1855_run32 : Option (Grid 11) := box17503_12_gram1855_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1855_run32_eq : (box17503_12_gram1855_run24.bind (run row17503Orientation.signs 8 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943)) = box17503_12_gram1855_run32 := by decide +kernel

private def box17503_12_gram1855_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1855_run32.bind (run row17503Orientation.signs 8 0x4098809490a2a092905292a14081a94184909180213032a9))).map Grid.toRows)
private def box17503_12_gram1855_run40 : Option (Grid 11) := box17503_12_gram1855_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1855_run40_eq : (box17503_12_gram1855_run32.bind (run row17503Orientation.signs 8 0x4098809490a2a092905292a14081a94184909180213032a9)) = box17503_12_gram1855_run40 := by decide +kernel

private def box17503_12_gram1855_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1855_run40.bind (run row17503Orientation.signs 4 0x4098809490a2a092))).map Grid.toRows)
private def box17503_12_gram1855_run48 : Option (Grid 11) := box17503_12_gram1855_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1855_run48_eq : (box17503_12_gram1855_run40.bind (run row17503Orientation.signs 4 0x4098809490a2a092)) = box17503_12_gram1855_run48 := by decide +kernel

private theorem box17503_12_gram1855_run : box17503_12_gram1854_left.bind (run row17503Orientation.signs 52 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1908182a021a095a8a28591a4a943938182a091a4954354a143814081a251215053a851a850a884a1a981a381a0818031) = box17503_12_gram1855_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1908182a021a095a8a28591a4a943938182a091a4954354a143814081a251215053a851a850a884a1a981a381a0818031 box17503_12_gram1855_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1908182a021a095a8a28591a4a943938182a091a4954354a143814081a2512150 box17503_12_gram1855_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1908182a021a095a8a28591a4a9439381 box17503_12_gram1855_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1 box17503_12_gram1855_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943 box17503_12_gram1855_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809490a2a092905292a14081a94184909180213032a9 box17503_12_gram1855_run40_eq (box17503_12_gram1855_run48_eq))))))

def box17503_12_gram1855 : Tree 11 := .close 52 0x4098809490a2a092905292a14081a94184909180213032a9905292a1a94191802130321032a9a943905292a1938121a09180a285905292a1908182a021a095a8a28591a4a943938182a091a4954354a143814081a251215053a851a850a884a1a981a381a0818031
private theorem box17503_12_gram1855_checked : box17503_12_gram1855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1854_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1855_run (by decide +kernel)

private def box17503_12_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1854_right.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490215095a853a8a9439543605254a1938143819081a37153a891a851a850a886a791a4718387a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1856_run0 : Option (Grid 11) := box17503_12_gram1856_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1856_run0_eq : (box17503_12_gram1854_right.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490215095a853a8a9439543605254a1938143819081a37153a891a851a850a886a791a4718387a184a1a981a381a0818031)) = box17503_12_gram1856_run0 := by decide +kernel

private def box17503_12_gram1856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1856_run0.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490215095a853a8a9439543605254a1938143819081a37153a891a851a850a886a7))).map Grid.toRows)
private def box17503_12_gram1856_run8 : Option (Grid 11) := box17503_12_gram1856_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1856_run8_eq : (box17503_12_gram1856_run0.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490215095a853a8a9439543605254a1938143819081a37153a891a851a850a886a7)) = box17503_12_gram1856_run8 := by decide +kernel

private def box17503_12_gram1856_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1856_run8.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490215095a853a8a9439543605254a19381))).map Grid.toRows)
private def box17503_12_gram1856_run16 : Option (Grid 11) := box17503_12_gram1856_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1856_run16_eq : (box17503_12_gram1856_run8.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490215095a853a8a9439543605254a19381)) = box17503_12_gram1856_run16 := by decide +kernel

private def box17503_12_gram1856_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1856_run16.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490))).map Grid.toRows)
private def box17503_12_gram1856_run24 : Option (Grid 11) := box17503_12_gram1856_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1856_run24_eq : (box17503_12_gram1856_run16.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490)) = box17503_12_gram1856_run24 := by decide +kernel

private def box17503_12_gram1856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1856_run24.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a4))).map Grid.toRows)
private def box17503_12_gram1856_run32 : Option (Grid 11) := box17503_12_gram1856_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1856_run32_eq : (box17503_12_gram1856_run24.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a4)) = box17503_12_gram1856_run32 := by decide +kernel

private def box17503_12_gram1856_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1856_run32.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a2514251648061203210))).map Grid.toRows)
private def box17503_12_gram1856_run40 : Option (Grid 11) := box17503_12_gram1856_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1856_run40_eq : (box17503_12_gram1856_run32.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a2514251648061203210)) = box17503_12_gram1856_run40 := by decide +kernel

private def box17503_12_gram1856_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1856_run40.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a9439243905250429381648091808240324042966084425392439062867164803240429661946084924386716480429661946084924386716480429661946084))).map Grid.toRows)
private def box17503_12_gram1856_run48 : Option (Grid 11) := box17503_12_gram1856_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1856_run48_eq : (box17503_12_gram1856_run40.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a9439243905250429381648091808240324042966084425392439062867164803240429661946084924386716480429661946084924386716480429661946084)) = box17503_12_gram1856_run48 := by decide +kernel

private def box17503_12_gram1856_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1856_run48.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a94392439052504293816480918082403240429660844253924390628671648032404296619460849243867164804296))).map Grid.toRows)
private def box17503_12_gram1856_run56 : Option (Grid 11) := box17503_12_gram1856_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1856_run56_eq : (box17503_12_gram1856_run48.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a94392439052504293816480918082403240429660844253924390628671648032404296619460849243867164804296)) = box17503_12_gram1856_run56 := by decide +kernel

private def box17503_12_gram1856_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1856_run56.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480))).map Grid.toRows)
private def box17503_12_gram1856_run64 : Option (Grid 11) := box17503_12_gram1856_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1856_run64_eq : (box17503_12_gram1856_run56.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480)) = box17503_12_gram1856_run64 := by decide +kernel

private def box17503_12_gram1856_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1856_run64.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a9439243905250429381648091808240))).map Grid.toRows)
private def box17503_12_gram1856_run72 : Option (Grid 11) := box17503_12_gram1856_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1856_run72_eq : (box17503_12_gram1856_run64.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285a9439243905250429381648091808240)) = box17503_12_gram1856_run72 := by decide +kernel

private def box17503_12_gram1856_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1856_run72.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285))).map Grid.toRows)
private def box17503_12_gram1856_run80 : Option (Grid 11) := box17503_12_gram1856_run80Rows.map Grid.ofRows
private theorem box17503_12_gram1856_run80_eq : (box17503_12_gram1856_run72.bind (run row17503Orientation.signs 8 0x914292a142a19180213032a94296a285)) = box17503_12_gram1856_run80 := by decide +kernel

private theorem box17503_12_gram1856_run : box17503_12_gram1854_right.bind (run row17503Orientation.signs 88 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490215095a853a8a9439543605254a1938143819081a37153a891a851a850a886a791a4718387a184a1a981a381a0818031) = box17503_12_gram1856_run80 :=
  run_from_eq row17503Orientation.signs 8 80 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490215095a853a8a9439543605254a1938143819081a37153a891a851a850a886a791a4718387a184a1a981a381a0818031 box17503_12_gram1856_run0_eq (run_from_eq row17503Orientation.signs 8 72 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490215095a853a8a9439543605254a1938143819081a37153a891a851a850a886a7 box17503_12_gram1856_run8_eq (run_from_eq row17503Orientation.signs 8 64 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490215095a853a8a9439543605254a19381 box17503_12_gram1856_run16_eq (run_from_eq row17503Orientation.signs 8 56 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490 box17503_12_gram1856_run24_eq (run_from_eq row17503Orientation.signs 8 48 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a4 box17503_12_gram1856_run32_eq (run_from_eq row17503Orientation.signs 8 40 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a2514251648061203210 box17503_12_gram1856_run40_eq (run_from_eq row17503Orientation.signs 8 32 0x914292a142a19180213032a94296a285a9439243905250429381648091808240324042966084425392439062867164803240429661946084924386716480429661946084924386716480429661946084 box17503_12_gram1856_run48_eq (run_from_eq row17503Orientation.signs 8 24 0x914292a142a19180213032a94296a285a94392439052504293816480918082403240429660844253924390628671648032404296619460849243867164804296 box17503_12_gram1856_run56_eq (run_from_eq row17503Orientation.signs 8 16 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480 box17503_12_gram1856_run64_eq (run_from_eq row17503Orientation.signs 8 8 0x914292a142a19180213032a94296a285a9439243905250429381648091808240 box17503_12_gram1856_run72_eq (box17503_12_gram1856_run80_eq))))))))))

def box17503_12_gram1856 : Tree 11 := .close 88 0x914292a142a19180213032a94296a285a943924390525042938164809180824032404296608442539243906286716480324042966194608492438671648042966194608492438671648042966194608492a193818671a25142516480612032108671619464802150612064a9519891a454a3a94393814381408191a484a18490215095a853a8a9439543605254a1938143819081a37153a891a851a850a886a791a4718387a184a1a981a381a0818031
private theorem box17503_12_gram1856_checked : box17503_12_gram1856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1854_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1856_run (by decide +kernel)

def box17503_12_gram1854 : Tree 11 := .split 4 0x903191a850a1a081 1 8 (139477666303064) box17503_12_gram1855 box17503_12_gram1856
private theorem box17503_12_gram1854_checked : box17503_12_gram1854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1853_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1854_run box17503_12_gram1854_left_eq box17503_12_gram1854_right_eq box17503_12_gram1855_checked box17503_12_gram1856_checked

private def box17503_12_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1853_right.bind (run row17503Orientation.signs 5 0xa251903191a851a884a1))).map Grid.toRows)
private def box17503_12_gram1857_run0 : Option (Grid 11) := box17503_12_gram1857_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1857_run0_eq : (box17503_12_gram1853_right.bind (run row17503Orientation.signs 5 0xa251903191a851a884a1)) = box17503_12_gram1857_run0 := by decide +kernel

private theorem box17503_12_gram1857_run : box17503_12_gram1853_right.bind (run row17503Orientation.signs 5 0xa251903191a851a884a1) = box17503_12_gram1857_run0 :=
  box17503_12_gram1857_run0_eq

private def box17503_12_gram1857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1857_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1857_left : Option (Grid 11) := box17503_12_gram1857_leftRows.map Grid.ofRows
private theorem box17503_12_gram1857_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1857_run0 0 0 1 8 (139477666303064) false = box17503_12_gram1857_left := by decide +kernel

private def box17503_12_gram1857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1857_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1857_right : Option (Grid 11) := box17503_12_gram1857_rightRows.map Grid.ofRows
private theorem box17503_12_gram1857_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1857_run0 0 0 1 8 (139477666303064) true = box17503_12_gram1857_right := by decide +kernel

private def box17503_12_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1857_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a193814381408182a053a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1858_run0 : Option (Grid 11) := box17503_12_gram1858_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1858_run0_eq : (box17503_12_gram1857_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a193814381408182a053a851a850a884a1a981a381a0818031)) = box17503_12_gram1858_run0 := by decide +kernel

private def box17503_12_gram1858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1858_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0))).map Grid.toRows)
private def box17503_12_gram1858_run8 : Option (Grid 11) := box17503_12_gram1858_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1858_run8_eq : (box17503_12_gram1858_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0)) = box17503_12_gram1858_run8 := by decide +kernel

private def box17503_12_gram1858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1858_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a095a8))).map Grid.toRows)
private def box17503_12_gram1858_run16 : Option (Grid 11) := box17503_12_gram1858_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1858_run16_eq : (box17503_12_gram1858_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a095a8)) = box17503_12_gram1858_run16 := by decide +kernel

private theorem box17503_12_gram1858_run : box17503_12_gram1857_left.bind (run row17503Orientation.signs 23 0x809490a29052a285928582a095a8a285a943954354a193814381408182a053a851a850a884a1a981a381a0818031) = box17503_12_gram1858_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a29052a285928582a095a8a285a943954354a193814381408182a053a851a850a884a1a981a381a0818031 box17503_12_gram1858_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0 box17503_12_gram1858_run8_eq (box17503_12_gram1858_run16_eq))

def box17503_12_gram1858 : Tree 11 := .close 23 0x809490a29052a285928582a095a8a285a943954354a193814381408182a053a851a850a884a1a981a381a0818031
private theorem box17503_12_gram1858_checked : box17503_12_gram1858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1857_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1858_run (by decide +kernel)

private def box17503_12_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1857_right.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a893a8a28591a4a943954354a19381438182a0215053a891a851a890a850a891a4a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1859_run0 : Option (Grid 11) := box17503_12_gram1859_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1859_run0_eq : (box17503_12_gram1857_right.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a893a8a28591a4a943954354a19381438182a0215053a891a851a890a850a891a4a94384a1a981a38193814381a0818031)) = box17503_12_gram1859_run0 := by decide +kernel

private def box17503_12_gram1859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1859_run0.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a893a8a28591a4a943954354a19381438182a0215053a891a851a890a850a891a4))).map Grid.toRows)
private def box17503_12_gram1859_run8 : Option (Grid 11) := box17503_12_gram1859_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1859_run8_eq : (box17503_12_gram1859_run0.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a893a8a28591a4a943954354a19381438182a0215053a891a851a890a850a891a4)) = box17503_12_gram1859_run8 := by decide +kernel

private def box17503_12_gram1859_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1859_run8.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a893a8a28591a4a943954354a193814381))).map Grid.toRows)
private def box17503_12_gram1859_run16 : Option (Grid 11) := box17503_12_gram1859_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1859_run16_eq : (box17503_12_gram1859_run8.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a893a8a28591a4a943954354a193814381)) = box17503_12_gram1859_run16 := by decide +kernel

private def box17503_12_gram1859_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1859_run16.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a8))).map Grid.toRows)
private def box17503_12_gram1859_run24 : Option (Grid 11) := box17503_12_gram1859_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1859_run24_eq : (box17503_12_gram1859_run16.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a8)) = box17503_12_gram1859_run24 := by decide +kernel

private def box17503_12_gram1859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1859_run24.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8))).map Grid.toRows)
private def box17503_12_gram1859_run32 : Option (Grid 11) := box17503_12_gram1859_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1859_run32_eq : (box17503_12_gram1859_run24.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8)) = box17503_12_gram1859_run32 := by decide +kernel

private def box17503_12_gram1859_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1859_run32.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a2859285))).map Grid.toRows)
private def box17503_12_gram1859_run40 : Option (Grid 11) := box17503_12_gram1859_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1859_run40_eq : (box17503_12_gram1859_run32.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a2859285)) = box17503_12_gram1859_run40 := by decide +kernel

private def box17503_12_gram1859_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1859_run40.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a49052))).map Grid.toRows)
private def box17503_12_gram1859_run48 : Option (Grid 11) := box17503_12_gram1859_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1859_run48_eq : (box17503_12_gram1859_run40.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a49052)) = box17503_12_gram1859_run48 := by decide +kernel

private def box17503_12_gram1859_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1859_run48.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381))).map Grid.toRows)
private def box17503_12_gram1859_run56 : Option (Grid 11) := box17503_12_gram1859_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1859_run56_eq : (box17503_12_gram1859_run48.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381)) = box17503_12_gram1859_run56 := by decide +kernel

private def box17503_12_gram1859_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1859_run56.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a9419180))).map Grid.toRows)
private def box17503_12_gram1859_run64 : Option (Grid 11) := box17503_12_gram1859_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1859_run64_eq : (box17503_12_gram1859_run56.bind (run row17503Orientation.signs 8 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a9419180)) = box17503_12_gram1859_run64 := by decide +kernel

private def box17503_12_gram1859_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1859_run64.bind (run row17503Orientation.signs 7 0xa932a2913281a921a321a2802130))).map Grid.toRows)
private def box17503_12_gram1859_run72 : Option (Grid 11) := box17503_12_gram1859_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1859_run72_eq : (box17503_12_gram1859_run64.bind (run row17503Orientation.signs 7 0xa932a2913281a921a321a2802130)) = box17503_12_gram1859_run72 := by decide +kernel

private theorem box17503_12_gram1859_run : box17503_12_gram1857_right.bind (run row17503Orientation.signs 79 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a893a8a28591a4a943954354a19381438182a0215053a891a851a890a850a891a4a94384a1a981a38193814381a0818031) = box17503_12_gram1859_run72 :=
  run_from_eq row17503Orientation.signs 8 71 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a893a8a28591a4a943954354a19381438182a0215053a891a851a890a850a891a4a94384a1a981a38193814381a0818031 box17503_12_gram1859_run0_eq (run_from_eq row17503Orientation.signs 8 63 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a893a8a28591a4a943954354a19381438182a0215053a891a851a890a850a891a4 box17503_12_gram1859_run8_eq (run_from_eq row17503Orientation.signs 8 55 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a893a8a28591a4a943954354a193814381 box17503_12_gram1859_run16_eq (run_from_eq row17503Orientation.signs 8 47 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a8 box17503_12_gram1859_run24_eq (run_from_eq row17503Orientation.signs 8 39 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8 box17503_12_gram1859_run32_eq (run_from_eq row17503Orientation.signs 8 31 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a2859285 box17503_12_gram1859_run40_eq (run_from_eq row17503Orientation.signs 8 23 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a49052 box17503_12_gram1859_run48_eq (run_from_eq row17503Orientation.signs 8 15 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381 box17503_12_gram1859_run56_eq (run_from_eq row17503Orientation.signs 8 7 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a9419180 box17503_12_gram1859_run64_eq (box17503_12_gram1859_run72_eq)))))))))

def box17503_12_gram1859 : Tree 11 := .close 79 0xa932a2913281a921a321a2802130321082a932a993a8829591a4a94191802130321032a9928591a4905292a19381a94191802130321032a995a891a4905293819081a94121a0918095a8a285928591a4a94390529381908182a0918095a8a2859285a943905292a1908182a095a893a8a28591a4a943954354a19381438182a0215053a891a851a890a850a891a4a94384a1a981a38193814381a0818031
private theorem box17503_12_gram1859_checked : box17503_12_gram1859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1857_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1859_run (by decide +kernel)

def box17503_12_gram1857 : Tree 11 := .split 5 0xa251903191a851a884a1 1 8 (139477666303064) box17503_12_gram1858 box17503_12_gram1859
private theorem box17503_12_gram1857_checked : box17503_12_gram1857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1853_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1857_run box17503_12_gram1857_left_eq box17503_12_gram1857_right_eq box17503_12_gram1858_checked box17503_12_gram1859_checked

def box17503_12_gram1853 : Tree 11 := .split 4 0x938191a451a4a031 8 10 (-87961694398549) box17503_12_gram1854 box17503_12_gram1857
private theorem box17503_12_gram1853_checked : box17503_12_gram1853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1852_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1853_run box17503_12_gram1853_left_eq box17503_12_gram1853_right_eq box17503_12_gram1854_checked box17503_12_gram1857_checked

private def box17503_12_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1852_right.bind (run row17503Orientation.signs 8 0x504354a1438153a8a3719031519891a451a4718387a184a140a1a981a081a031))).map Grid.toRows)
private def box17503_12_gram1860_run0 : Option (Grid 11) := box17503_12_gram1860_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1860_run0_eq : (box17503_12_gram1852_right.bind (run row17503Orientation.signs 8 0x504354a1438153a8a3719031519891a451a4718387a184a140a1a981a081a031)) = box17503_12_gram1860_run0 := by decide +kernel

private def box17503_12_gram1860_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1860_run0.bind (run row17503Orientation.signs 8 0x504354a1438153a8a3719031519891a4))).map Grid.toRows)
private def box17503_12_gram1860_run8 : Option (Grid 11) := box17503_12_gram1860_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1860_run8_eq : (box17503_12_gram1860_run0.bind (run row17503Orientation.signs 8 0x504354a1438153a8a3719031519891a4)) = box17503_12_gram1860_run8 := by decide +kernel

private theorem box17503_12_gram1860_run : box17503_12_gram1852_right.bind (run row17503Orientation.signs 16 0x504354a1438153a8a3719031519891a451a4718387a184a140a1a981a081a031) = box17503_12_gram1860_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x504354a1438153a8a3719031519891a451a4718387a184a140a1a981a081a031 box17503_12_gram1860_run0_eq (box17503_12_gram1860_run8_eq)

private def box17503_12_gram1860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1860_run8 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1860_left : Option (Grid 11) := box17503_12_gram1860_leftRows.map Grid.ofRows
private theorem box17503_12_gram1860_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1860_run8 0 0 8 10 (-87961694398549) false = box17503_12_gram1860_left := by decide +kernel

private def box17503_12_gram1860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1860_run8 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1860_right : Option (Grid 11) := box17503_12_gram1860_rightRows.map Grid.ofRows
private theorem box17503_12_gram1860_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1860_run8 0 0 8 10 (-87961694398549) true = box17503_12_gram1860_right := by decide +kernel

private def box17503_12_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1860_left.bind (run row17503Orientation.signs 8 0x61946084648086716194648084918671612095a891a46194a941648093a891a453a895a360529381a371a94191a850a886a791a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_12_gram1861_run0 : Option (Grid 11) := box17503_12_gram1861_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1861_run0_eq : (box17503_12_gram1860_left.bind (run row17503Orientation.signs 8 0x61946084648086716194648084918671612095a891a46194a941648093a891a453a895a360529381a371a94191a850a886a791a4718387a184a140a1a981a081)) = box17503_12_gram1861_run0 := by decide +kernel

private def box17503_12_gram1861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1861_run0.bind (run row17503Orientation.signs 8 0x61946084648086716194648084918671612095a891a46194a941648093a891a453a895a360529381a371a94191a850a8))).map Grid.toRows)
private def box17503_12_gram1861_run8 : Option (Grid 11) := box17503_12_gram1861_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1861_run8_eq : (box17503_12_gram1861_run0.bind (run row17503Orientation.signs 8 0x61946084648086716194648084918671612095a891a46194a941648093a891a453a895a360529381a371a94191a850a8)) = box17503_12_gram1861_run8 := by decide +kernel

private def box17503_12_gram1861_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1861_run8.bind (run row17503Orientation.signs 8 0x61946084648086716194648084918671612095a891a46194a941648093a891a4))).map Grid.toRows)
private def box17503_12_gram1861_run16 : Option (Grid 11) := box17503_12_gram1861_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1861_run16_eq : (box17503_12_gram1861_run8.bind (run row17503Orientation.signs 8 0x61946084648086716194648084918671612095a891a46194a941648093a891a4)) = box17503_12_gram1861_run16 := by decide +kernel

private def box17503_12_gram1861_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1861_run16.bind (run row17503Orientation.signs 8 0x61946084648086716194648084918671))).map Grid.toRows)
private def box17503_12_gram1861_run24 : Option (Grid 11) := box17503_12_gram1861_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1861_run24_eq : (box17503_12_gram1861_run16.bind (run row17503Orientation.signs 8 0x61946084648086716194648084918671)) = box17503_12_gram1861_run24 := by decide +kernel

private theorem box17503_12_gram1861_run : box17503_12_gram1860_left.bind (run row17503Orientation.signs 32 0x61946084648086716194648084918671612095a891a46194a941648093a891a453a895a360529381a371a94191a850a886a791a4718387a184a140a1a981a081) = box17503_12_gram1861_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x61946084648086716194648084918671612095a891a46194a941648093a891a453a895a360529381a371a94191a850a886a791a4718387a184a140a1a981a081 box17503_12_gram1861_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x61946084648086716194648084918671612095a891a46194a941648093a891a453a895a360529381a371a94191a850a8 box17503_12_gram1861_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x61946084648086716194648084918671612095a891a46194a941648093a891a4 box17503_12_gram1861_run16_eq (box17503_12_gram1861_run24_eq)))

private def box17503_12_gram1861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1861_run24 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1861_left : Option (Grid 11) := box17503_12_gram1861_leftRows.map Grid.ofRows
private theorem box17503_12_gram1861_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1861_run24 0 0 1 8 (139477666303064) false = box17503_12_gram1861_left := by decide +kernel

private def box17503_12_gram1861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1861_run24 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1861_right : Option (Grid 11) := box17503_12_gram1861_rightRows.map Grid.ofRows
private theorem box17503_12_gram1861_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1861_run24 0 0 1 8 (139477666303064) true = box17503_12_gram1861_right := by decide +kernel

private def box17503_12_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1861_left.bind (run row17503Orientation.signs 8 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381908140819271a251425192316480215051a890a850a8519891a4608454a3a94384a1978193814381a081867180316120))).map Grid.toRows)
private def box17503_12_gram1862_run0 : Option (Grid 11) := box17503_12_gram1862_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1862_run0_eq : (box17503_12_gram1861_left.bind (run row17503Orientation.signs 8 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381908140819271a251425192316480215051a890a850a8519891a4608454a3a94384a1978193814381a081867180316120)) = box17503_12_gram1862_run0 := by decide +kernel

private def box17503_12_gram1862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1862_run0.bind (run row17503Orientation.signs 8 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381908140819271a251425192316480215051a890a850a8519891a4608454a3a943))).map Grid.toRows)
private def box17503_12_gram1862_run8 : Option (Grid 11) := box17503_12_gram1862_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1862_run8_eq : (box17503_12_gram1862_run0.bind (run row17503Orientation.signs 8 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381908140819271a251425192316480215051a890a850a8519891a4608454a3a943)) = box17503_12_gram1862_run8 := by decide +kernel

private def box17503_12_gram1862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1862_run8.bind (run row17503Orientation.signs 8 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381908140819271a2514251923164802150))).map Grid.toRows)
private def box17503_12_gram1862_run16 : Option (Grid 11) := box17503_12_gram1862_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1862_run16_eq : (box17503_12_gram1862_run8.bind (run row17503Orientation.signs 8 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381908140819271a2514251923164802150)) = box17503_12_gram1862_run16 := by decide +kernel

private def box17503_12_gram1862_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1862_run16.bind (run row17503Orientation.signs 8 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381))).map Grid.toRows)
private def box17503_12_gram1862_run24 : Option (Grid 11) := box17503_12_gram1862_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1862_run24_eq : (box17503_12_gram1862_run16.bind (run row17503Orientation.signs 8 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381)) = box17503_12_gram1862_run24 := by decide +kernel

private def box17503_12_gram1862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1862_run24.bind (run row17503Orientation.signs 8 0x312021a432544293a2539253425392439381938091804250324095a8))).map Grid.toRows)
private def box17503_12_gram1862_run32 : Option (Grid 11) := box17503_12_gram1862_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1862_run32_eq : (box17503_12_gram1862_run24.bind (run row17503Orientation.signs 8 0x312021a432544293a2539253425392439381938091804250324095a8)) = box17503_12_gram1862_run32 := by decide +kernel

private def box17503_12_gram1862_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1862_run32.bind (run row17503Orientation.signs 6 0x312021a432544293a2539253))).map Grid.toRows)
private def box17503_12_gram1862_run40 : Option (Grid 11) := box17503_12_gram1862_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1862_run40_eq : (box17503_12_gram1862_run32.bind (run row17503Orientation.signs 6 0x312021a432544293a2539253)) = box17503_12_gram1862_run40 := by decide +kernel

private theorem box17503_12_gram1862_run : box17503_12_gram1861_left.bind (run row17503Orientation.signs 46 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381908140819271a251425192316480215051a890a850a8519891a4608454a3a94384a1978193814381a081867180316120) = box17503_12_gram1862_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381908140819271a251425192316480215051a890a850a8519891a4608454a3a94384a1978193814381a081867180316120 box17503_12_gram1862_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381908140819271a251425192316480215051a890a850a8519891a4608454a3a943 box17503_12_gram1862_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381908140819271a2514251923164802150 box17503_12_gram1862_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381 box17503_12_gram1862_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a432544293a2539253425392439381938091804250324095a8 box17503_12_gram1862_run32_eq (box17503_12_gram1862_run40_eq)))))

def box17503_12_gram1862 : Tree 11 := .close 46 0x312021a432544293a2539253425392439381938091804250324095a8429691a454a3a9439062605293814381908140819271a251425192316480215051a890a850a8519891a4608454a3a94384a1978193814381a081867180316120
private theorem box17503_12_gram1862_checked : box17503_12_gram1862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1861_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1862_run (by decide +kernel)

private def box17503_12_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1861_right.bind (run row17503Orientation.signs 8 0x90525042908195a8429691a454a34381927172514251a9416480215075a891a851a890a850a8519886a787a184a184919781a681a381a0818031))).map Grid.toRows)
private def box17503_12_gram1863_run0 : Option (Grid 11) := box17503_12_gram1863_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1863_run0_eq : (box17503_12_gram1861_right.bind (run row17503Orientation.signs 8 0x90525042908195a8429691a454a34381927172514251a9416480215075a891a851a890a850a8519886a787a184a184919781a681a381a0818031)) = box17503_12_gram1863_run0 := by decide +kernel

private def box17503_12_gram1863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1863_run0.bind (run row17503Orientation.signs 8 0x90525042908195a8429691a454a34381927172514251a9416480215075a891a851a890a850a8519886a7))).map Grid.toRows)
private def box17503_12_gram1863_run8 : Option (Grid 11) := box17503_12_gram1863_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1863_run8_eq : (box17503_12_gram1863_run0.bind (run row17503Orientation.signs 8 0x90525042908195a8429691a454a34381927172514251a9416480215075a891a851a890a850a8519886a7)) = box17503_12_gram1863_run8 := by decide +kernel

private def box17503_12_gram1863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1863_run8.bind (run row17503Orientation.signs 8 0x90525042908195a8429691a454a34381927172514251a9416480))).map Grid.toRows)
private def box17503_12_gram1863_run16 : Option (Grid 11) := box17503_12_gram1863_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1863_run16_eq : (box17503_12_gram1863_run8.bind (run row17503Orientation.signs 8 0x90525042908195a8429691a454a34381927172514251a9416480)) = box17503_12_gram1863_run16 := by decide +kernel

private def box17503_12_gram1863_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1863_run16.bind (run row17503Orientation.signs 5 0x90525042908195a84296))).map Grid.toRows)
private def box17503_12_gram1863_run24 : Option (Grid 11) := box17503_12_gram1863_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1863_run24_eq : (box17503_12_gram1863_run16.bind (run row17503Orientation.signs 5 0x90525042908195a84296)) = box17503_12_gram1863_run24 := by decide +kernel

private theorem box17503_12_gram1863_run : box17503_12_gram1861_right.bind (run row17503Orientation.signs 29 0x90525042908195a8429691a454a34381927172514251a9416480215075a891a851a890a850a8519886a787a184a184919781a681a381a0818031) = box17503_12_gram1863_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90525042908195a8429691a454a34381927172514251a9416480215075a891a851a890a850a8519886a787a184a184919781a681a381a0818031 box17503_12_gram1863_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90525042908195a8429691a454a34381927172514251a9416480215075a891a851a890a850a8519886a7 box17503_12_gram1863_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90525042908195a8429691a454a34381927172514251a9416480 box17503_12_gram1863_run16_eq (box17503_12_gram1863_run24_eq)))

def box17503_12_gram1863 : Tree 11 := .close 29 0x90525042908195a8429691a454a34381927172514251a9416480215075a891a851a890a850a8519886a787a184a184919781a681a381a0818031
private theorem box17503_12_gram1863_checked : box17503_12_gram1863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1861_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1863_run (by decide +kernel)

def box17503_12_gram1861 : Tree 11 := .split 32 0x61946084648086716194648084918671612095a891a46194a941648093a891a453a895a360529381a371a94191a850a886a791a4718387a184a140a1a981a081 1 8 (139477666303064) box17503_12_gram1862 box17503_12_gram1863
private theorem box17503_12_gram1861_checked : box17503_12_gram1861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1860_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1861_run box17503_12_gram1861_left_eq box17503_12_gram1861_right_eq box17503_12_gram1862_checked box17503_12_gram1863_checked

private def box17503_12_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1860_right.bind (run row17503Orientation.signs 4 0x605291a850a886a7))).map Grid.toRows)
private def box17503_12_gram1864_run0 : Option (Grid 11) := box17503_12_gram1864_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1864_run0_eq : (box17503_12_gram1860_right.bind (run row17503Orientation.signs 4 0x605291a850a886a7)) = box17503_12_gram1864_run0 := by decide +kernel

private theorem box17503_12_gram1864_run : box17503_12_gram1860_right.bind (run row17503Orientation.signs 4 0x605291a850a886a7) = box17503_12_gram1864_run0 :=
  box17503_12_gram1864_run0_eq

private def box17503_12_gram1864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1864_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1864_left : Option (Grid 11) := box17503_12_gram1864_leftRows.map Grid.ofRows
private theorem box17503_12_gram1864_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1864_run0 0 0 1 8 (139477666303064) false = box17503_12_gram1864_left := by decide +kernel

private def box17503_12_gram1864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1864_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1864_right : Option (Grid 11) := box17503_12_gram1864_rightRows.map Grid.ofRows
private theorem box17503_12_gram1864_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1864_run0 0 0 1 8 (139477666303064) true = box17503_12_gram1864_right := by decide +kernel

private def box17503_12_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1864_left.bind (run row17503Orientation.signs 8 0x80949052405250424296928582a0648095a8a9439543605254a1938143814081a2514251215051a850a891a484a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram1865_run0 : Option (Grid 11) := box17503_12_gram1865_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1865_run0_eq : (box17503_12_gram1864_left.bind (run row17503Orientation.signs 8 0x80949052405250424296928582a0648095a8a9439543605254a1938143814081a2514251215051a850a891a484a1a981a0818031)) = box17503_12_gram1865_run0 := by decide +kernel

private def box17503_12_gram1865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1865_run0.bind (run row17503Orientation.signs 8 0x80949052405250424296928582a0648095a8a9439543605254a1938143814081a2514251))).map Grid.toRows)
private def box17503_12_gram1865_run8 : Option (Grid 11) := box17503_12_gram1865_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1865_run8_eq : (box17503_12_gram1865_run0.bind (run row17503Orientation.signs 8 0x80949052405250424296928582a0648095a8a9439543605254a1938143814081a2514251)) = box17503_12_gram1865_run8 := by decide +kernel

private def box17503_12_gram1865_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1865_run8.bind (run row17503Orientation.signs 8 0x80949052405250424296928582a0648095a8a943))).map Grid.toRows)
private def box17503_12_gram1865_run16 : Option (Grid 11) := box17503_12_gram1865_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1865_run16_eq : (box17503_12_gram1865_run8.bind (run row17503Orientation.signs 8 0x80949052405250424296928582a0648095a8a943)) = box17503_12_gram1865_run16 := by decide +kernel

private def box17503_12_gram1865_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1865_run16.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_12_gram1865_run24 : Option (Grid 11) := box17503_12_gram1865_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1865_run24_eq : (box17503_12_gram1865_run16.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_12_gram1865_run24 := by decide +kernel

private theorem box17503_12_gram1865_run : box17503_12_gram1864_left.bind (run row17503Orientation.signs 26 0x80949052405250424296928582a0648095a8a9439543605254a1938143814081a2514251215051a850a891a484a1a981a0818031) = box17503_12_gram1865_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x80949052405250424296928582a0648095a8a9439543605254a1938143814081a2514251215051a850a891a484a1a981a0818031 box17503_12_gram1865_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x80949052405250424296928582a0648095a8a9439543605254a1938143814081a2514251 box17503_12_gram1865_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x80949052405250424296928582a0648095a8a943 box17503_12_gram1865_run16_eq (box17503_12_gram1865_run24_eq)))

def box17503_12_gram1865 : Tree 11 := .close 26 0x80949052405250424296928582a0648095a8a9439543605254a1938143814081a2514251215051a850a891a484a1a981a0818031
private theorem box17503_12_gram1865_checked : box17503_12_gram1865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1864_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1865_run (by decide +kernel)

private def box17503_12_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1864_right.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3a943605293814381a371648053a891a851a850a886a791a495a384a37183a94387a184a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1866_run0 : Option (Grid 11) := box17503_12_gram1866_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1866_run0_eq : (box17503_12_gram1864_right.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3a943605293814381a371648053a891a851a850a886a791a495a384a37183a94387a184a140a1a38193814381a0818031)) = box17503_12_gram1866_run0 := by decide +kernel

private def box17503_12_gram1866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1866_run0.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3a943605293814381a371648053a891a851a850a886a791a495a384a37183a943))).map Grid.toRows)
private def box17503_12_gram1866_run8 : Option (Grid 11) := box17503_12_gram1866_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1866_run8_eq : (box17503_12_gram1866_run0.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3a943605293814381a371648053a891a851a850a886a791a495a384a37183a943)) = box17503_12_gram1866_run8 := by decide +kernel

private def box17503_12_gram1866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1866_run8.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3a943605293814381a371648053a891a8))).map Grid.toRows)
private def box17503_12_gram1866_run16 : Option (Grid 11) := box17503_12_gram1866_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1866_run16_eq : (box17503_12_gram1866_run8.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3a943605293814381a371648053a891a8)) = box17503_12_gram1866_run16 := by decide +kernel

private def box17503_12_gram1866_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1866_run16.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3))).map Grid.toRows)
private def box17503_12_gram1866_run24 : Option (Grid 11) := box17503_12_gram1866_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1866_run24_eq : (box17503_12_gram1866_run16.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3)) = box17503_12_gram1866_run24 := by decide +kernel

private def box17503_12_gram1866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1866_run24.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a2516480))).map Grid.toRows)
private def box17503_12_gram1866_run32 : Option (Grid 11) := box17503_12_gram1866_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1866_run32_eq : (box17503_12_gram1866_run24.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a2516480)) = box17503_12_gram1866_run32 := by decide +kernel

private def box17503_12_gram1866_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1866_run32.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a943))).map Grid.toRows)
private def box17503_12_gram1866_run40 : Option (Grid 11) := box17503_12_gram1866_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1866_run40_eq : (box17503_12_gram1866_run32.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a943)) = box17503_12_gram1866_run40 := by decide +kernel

private def box17503_12_gram1866_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1866_run40.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a943924343819271))).map Grid.toRows)
private def box17503_12_gram1866_run48 : Option (Grid 11) := box17503_12_gram1866_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1866_run48_eq : (box17503_12_gram1866_run40.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a943924343819271)) = box17503_12_gram1866_run48 := by decide +kernel

private def box17503_12_gram1866_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1866_run48.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253))).map Grid.toRows)
private def box17503_12_gram1866_run56 : Option (Grid 11) := box17503_12_gram1866_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1866_run56_eq : (box17503_12_gram1866_run48.bind (run row17503Orientation.signs 8 0x312032a921988295a28591a492a382a3a293a253)) = box17503_12_gram1866_run56 := by decide +kernel

private def box17503_12_gram1866_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1866_run56.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_12_gram1866_run64 : Option (Grid 11) := box17503_12_gram1866_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1866_run64_eq : (box17503_12_gram1866_run56.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_12_gram1866_run64 := by decide +kernel

private theorem box17503_12_gram1866_run : box17503_12_gram1864_right.bind (run row17503Orientation.signs 66 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3a943605293814381a371648053a891a851a850a886a791a495a384a37183a94387a184a140a1a38193814381a0818031) = box17503_12_gram1866_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3a943605293814381a371648053a891a851a850a886a791a495a384a37183a94387a184a140a1a38193814381a0818031 box17503_12_gram1866_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3a943605293814381a371648053a891a851a850a886a791a495a384a37183a943 box17503_12_gram1866_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3a943605293814381a371648053a891a8 box17503_12_gram1866_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3 box17503_12_gram1866_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a2516480 box17503_12_gram1866_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a943 box17503_12_gram1866_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a943924343819271 box17503_12_gram1866_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921988295a28591a492a382a3a293a253 box17503_12_gram1866_run56_eq (box17503_12_gram1866_run64_eq))))))))

def box17503_12_gram1866 : Tree 11 := .close 66 0x312032a921988295a28591a492a382a3a293a253324095a893a84296a94392434381927142516480321093a8429651a454a3a94384a192a19781938143818671a25164802150612053a891a451a4619484a354a3a943605293814381a371648053a891a851a850a886a791a495a384a37183a94387a184a140a1a38193814381a0818031
private theorem box17503_12_gram1866_checked : box17503_12_gram1866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1864_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1866_run (by decide +kernel)

def box17503_12_gram1864 : Tree 11 := .split 4 0x605291a850a886a7 1 8 (139477666303064) box17503_12_gram1865 box17503_12_gram1866
private theorem box17503_12_gram1864_checked : box17503_12_gram1864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1860_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1864_run box17503_12_gram1864_left_eq box17503_12_gram1864_right_eq box17503_12_gram1865_checked box17503_12_gram1866_checked

def box17503_12_gram1860 : Tree 11 := .split 16 0x504354a1438153a8a3719031519891a451a4718387a184a140a1a981a081a031 8 10 (-87961694398549) box17503_12_gram1861 box17503_12_gram1864
private theorem box17503_12_gram1860_checked : box17503_12_gram1860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1852_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1860_run box17503_12_gram1860_left_eq box17503_12_gram1860_right_eq box17503_12_gram1861_checked box17503_12_gram1864_checked

def box17503_12_gram1852 : Tree 11 := .split 2 0x93818031 1 10 (162524551325042) box17503_12_gram1853 box17503_12_gram1860
private theorem box17503_12_gram1852_checked : box17503_12_gram1852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1836_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1852_run box17503_12_gram1852_left_eq box17503_12_gram1852_right_eq box17503_12_gram1853_checked box17503_12_gram1860_checked

def box17503_12_gram1836 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram1837 box17503_12_gram1852
theorem box17503_12_gram1836_checked : box17503_12_gram1836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1835_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1836_run box17503_12_gram1836_left_eq box17503_12_gram1836_right_eq box17503_12_gram1837_checked box17503_12_gram1852_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
