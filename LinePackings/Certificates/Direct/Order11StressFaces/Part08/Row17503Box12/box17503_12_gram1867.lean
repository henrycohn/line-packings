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
private theorem box17503_12_gram1867_run : box17503_12_gram1835_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1835_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1835_right

private def box17503_12_gram1867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1835_right 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1867_left : Option (Grid 11) := box17503_12_gram1867_leftRows.map Grid.ofRows
private theorem box17503_12_gram1867_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1835_right 0 0 1 8 (127412003606019) false = box17503_12_gram1867_left := by decide +kernel

private def box17503_12_gram1867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1835_right 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1867_right : Option (Grid 11) := box17503_12_gram1867_rightRows.map Grid.ofRows
private theorem box17503_12_gram1867_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1835_right 0 0 1 8 (127412003606019) true = box17503_12_gram1867_right := by decide +kernel

private def box17503_12_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1867_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_12_gram1868_run0 : Option (Grid 11) := box17503_12_gram1868_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1868_run0_eq : (box17503_12_gram1867_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_12_gram1868_run0 := by decide +kernel

private theorem box17503_12_gram1868_run : box17503_12_gram1867_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_12_gram1868_run0 :=
  box17503_12_gram1868_run0_eq

private def box17503_12_gram1868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1868_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1868_left : Option (Grid 11) := box17503_12_gram1868_leftRows.map Grid.ofRows
private theorem box17503_12_gram1868_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1868_run0 0 0 1 10 (162524551325042) false = box17503_12_gram1868_left := by decide +kernel

private def box17503_12_gram1868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1868_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1868_right : Option (Grid 11) := box17503_12_gram1868_rightRows.map Grid.ofRows
private theorem box17503_12_gram1868_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1868_run0 0 0 1 10 (162524551325042) true = box17503_12_gram1868_right := by decide +kernel

private def box17503_12_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1868_left.bind (run row17503Orientation.signs 8 0x21a0a285928582a0a28582a0a28582a09580a285908182a091849084a251904184a051a850a851a4918484a140a1a081))).map Grid.toRows)
private def box17503_12_gram1869_run0 : Option (Grid 11) := box17503_12_gram1869_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1869_run0_eq : (box17503_12_gram1868_left.bind (run row17503Orientation.signs 8 0x21a0a285928582a0a28582a0a28582a09580a285908182a091849084a251904184a051a850a851a4918484a140a1a081)) = box17503_12_gram1869_run0 := by decide +kernel

private def box17503_12_gram1869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1869_run0.bind (run row17503Orientation.signs 8 0x21a0a285928582a0a28582a0a28582a09580a285908182a091849084a2519041))).map Grid.toRows)
private def box17503_12_gram1869_run8 : Option (Grid 11) := box17503_12_gram1869_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1869_run8_eq : (box17503_12_gram1869_run0.bind (run row17503Orientation.signs 8 0x21a0a285928582a0a28582a0a28582a09580a285908182a091849084a2519041)) = box17503_12_gram1869_run8 := by decide +kernel

private def box17503_12_gram1869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1869_run8.bind (run row17503Orientation.signs 8 0x21a0a285928582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1869_run16 : Option (Grid 11) := box17503_12_gram1869_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1869_run16_eq : (box17503_12_gram1869_run8.bind (run row17503Orientation.signs 8 0x21a0a285928582a0a28582a0a28582a0)) = box17503_12_gram1869_run16 := by decide +kernel

private theorem box17503_12_gram1869_run : box17503_12_gram1868_left.bind (run row17503Orientation.signs 24 0x21a0a285928582a0a28582a0a28582a09580a285908182a091849084a251904184a051a850a851a4918484a140a1a081) = box17503_12_gram1869_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a0a285928582a0a28582a0a28582a09580a285908182a091849084a251904184a051a850a851a4918484a140a1a081 box17503_12_gram1869_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a0a285928582a0a28582a0a28582a09580a285908182a091849084a2519041 box17503_12_gram1869_run8_eq (box17503_12_gram1869_run16_eq))

private def box17503_12_gram1869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1869_run16 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1869_left : Option (Grid 11) := box17503_12_gram1869_leftRows.map Grid.ofRows
private theorem box17503_12_gram1869_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1869_run16 0 0 8 10 (-63107408756384) false = box17503_12_gram1869_left := by decide +kernel

private def box17503_12_gram1869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1869_run16 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1869_right : Option (Grid 11) := box17503_12_gram1869_rightRows.map Grid.ofRows
private theorem box17503_12_gram1869_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1869_run16 0 0 8 10 (-63107408756384) true = box17503_12_gram1869_right := by decide +kernel

private def box17503_12_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1869_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a92050a8a2859184905292a184a0a980))).map Grid.toRows)
private def box17503_12_gram1870_run0 : Option (Grid 11) := box17503_12_gram1870_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1870_run0_eq : (box17503_12_gram1869_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a92050a8a2859184905292a184a0a980)) = box17503_12_gram1870_run0 := by decide +kernel

private def box17503_12_gram1870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1870_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a98121a0))).map Grid.toRows)
private def box17503_12_gram1870_run8 : Option (Grid 11) := box17503_12_gram1870_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1870_run8_eq : (box17503_12_gram1870_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a98121a0)) = box17503_12_gram1870_run8 := by decide +kernel

private theorem box17503_12_gram1870_run : box17503_12_gram1869_left.bind (run row17503Orientation.signs 14 0x809490a2905292a1a98121a0a92050a8a2859184905292a184a0a980) = box17503_12_gram1870_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a98121a0a92050a8a2859184905292a184a0a980 box17503_12_gram1870_run0_eq (box17503_12_gram1870_run8_eq)

def box17503_12_gram1870 : Tree 11 := .close 14 0x809490a2905292a1a98121a0a92050a8a2859184905292a184a0a980
private theorem box17503_12_gram1870_checked : box17503_12_gram1870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1869_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1870_run (by decide +kernel)

private def box17503_12_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1869_right.bind (run row17503Orientation.signs 8 0x40988094905292a1a98184a021a0958050a8a2859184958240a1a08184a082a0))).map Grid.toRows)
private def box17503_12_gram1871_run0 : Option (Grid 11) := box17503_12_gram1871_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1871_run0_eq : (box17503_12_gram1869_right.bind (run row17503Orientation.signs 8 0x40988094905292a1a98184a021a0958050a8a2859184958240a1a08184a082a0)) = box17503_12_gram1871_run0 := by decide +kernel

private def box17503_12_gram1871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1871_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a98184a021a09580))).map Grid.toRows)
private def box17503_12_gram1871_run8 : Option (Grid 11) := box17503_12_gram1871_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1871_run8_eq : (box17503_12_gram1871_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a98184a021a09580)) = box17503_12_gram1871_run8 := by decide +kernel

private theorem box17503_12_gram1871_run : box17503_12_gram1869_right.bind (run row17503Orientation.signs 16 0x40988094905292a1a98184a021a0958050a8a2859184958240a1a08184a082a0) = box17503_12_gram1871_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x40988094905292a1a98184a021a0958050a8a2859184958240a1a08184a082a0 box17503_12_gram1871_run0_eq (box17503_12_gram1871_run8_eq)

def box17503_12_gram1871 : Tree 11 := .close 16 0x40988094905292a1a98184a021a0958050a8a2859184958240a1a08184a082a0
private theorem box17503_12_gram1871_checked : box17503_12_gram1871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1869_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1871_run (by decide +kernel)

def box17503_12_gram1869 : Tree 11 := .split 24 0x21a0a285928582a0a28582a0a28582a09580a285908182a091849084a251904184a051a850a851a4918484a140a1a081 8 10 (-63107408756384) box17503_12_gram1870 box17503_12_gram1871
private theorem box17503_12_gram1869_checked : box17503_12_gram1869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1868_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1869_run box17503_12_gram1869_left_eq box17503_12_gram1869_right_eq box17503_12_gram1870_checked box17503_12_gram1871_checked

private def box17503_12_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1868_right.bind (run row17503Orientation.signs 3 0x51a440a1a041))).map Grid.toRows)
private def box17503_12_gram1872_run0 : Option (Grid 11) := box17503_12_gram1872_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1872_run0_eq : (box17503_12_gram1868_right.bind (run row17503Orientation.signs 3 0x51a440a1a041)) = box17503_12_gram1872_run0 := by decide +kernel

private theorem box17503_12_gram1872_run : box17503_12_gram1868_right.bind (run row17503Orientation.signs 3 0x51a440a1a041) = box17503_12_gram1872_run0 :=
  box17503_12_gram1872_run0_eq

private def box17503_12_gram1872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1872_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1872_left : Option (Grid 11) := box17503_12_gram1872_leftRows.map Grid.ofRows
private theorem box17503_12_gram1872_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1872_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1872_left := by decide +kernel

private def box17503_12_gram1872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1872_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1872_right : Option (Grid 11) := box17503_12_gram1872_rightRows.map Grid.ofRows
private theorem box17503_12_gram1872_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1872_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1872_right := by decide +kernel

private def box17503_12_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1872_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a8918484a0))).map Grid.toRows)
private def box17503_12_gram1873_run0 : Option (Grid 11) := box17503_12_gram1873_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1873_run0_eq : (box17503_12_gram1872_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a8918484a0)) = box17503_12_gram1873_run0 := by decide +kernel

private def box17503_12_gram1873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1873_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram1873_run8 : Option (Grid 11) := box17503_12_gram1873_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1873_run8_eq : (box17503_12_gram1873_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram1873_run8 := by decide +kernel

private theorem box17503_12_gram1873_run : box17503_12_gram1872_left.bind (run row17503Orientation.signs 9 0xa28582a0a28582a0a251904151a8918484a0) = box17503_12_gram1873_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a251904151a8918484a0 box17503_12_gram1873_run0_eq (box17503_12_gram1873_run8_eq)

private def box17503_12_gram1873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1873_run8 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1873_left : Option (Grid 11) := box17503_12_gram1873_leftRows.map Grid.ofRows
private theorem box17503_12_gram1873_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1873_run8 0 0 1 8 (115346340908974) false = box17503_12_gram1873_left := by decide +kernel

private def box17503_12_gram1873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1873_run8 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1873_right : Option (Grid 11) := box17503_12_gram1873_rightRows.map Grid.ofRows
private theorem box17503_12_gram1873_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1873_run8 0 0 1 8 (115346340908974) true = box17503_12_gram1873_right := by decide +kernel

private def box17503_12_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1873_left.bind (run row17503Orientation.signs 8 0x4098905292a1a981408184a021a0958050a8918484a1a08190818031))).map Grid.toRows)
private def box17503_12_gram1874_run0 : Option (Grid 11) := box17503_12_gram1874_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1874_run0_eq : (box17503_12_gram1873_left.bind (run row17503Orientation.signs 8 0x4098905292a1a981408184a021a0958050a8918484a1a08190818031)) = box17503_12_gram1874_run0 := by decide +kernel

private def box17503_12_gram1874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1874_run0.bind (run row17503Orientation.signs 6 0x4098905292a1a981408184a0))).map Grid.toRows)
private def box17503_12_gram1874_run8 : Option (Grid 11) := box17503_12_gram1874_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1874_run8_eq : (box17503_12_gram1874_run0.bind (run row17503Orientation.signs 6 0x4098905292a1a981408184a0)) = box17503_12_gram1874_run8 := by decide +kernel

private theorem box17503_12_gram1874_run : box17503_12_gram1873_left.bind (run row17503Orientation.signs 14 0x4098905292a1a981408184a021a0958050a8918484a1a08190818031) = box17503_12_gram1874_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x4098905292a1a981408184a021a0958050a8918484a1a08190818031 box17503_12_gram1874_run0_eq (box17503_12_gram1874_run8_eq)

def box17503_12_gram1874 : Tree 11 := .close 14 0x4098905292a1a981408184a021a0958050a8918484a1a08190818031
private theorem box17503_12_gram1874_checked : box17503_12_gram1874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1873_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1874_run (by decide +kernel)

private def box17503_12_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1873_right.bind (run row17503Orientation.signs 8 0x809490a2905292a89285a943954354a1a9819381438153a850a884a1a381))).map Grid.toRows)
private def box17503_12_gram1875_run0 : Option (Grid 11) := box17503_12_gram1875_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1875_run0_eq : (box17503_12_gram1873_right.bind (run row17503Orientation.signs 8 0x809490a2905292a89285a943954354a1a9819381438153a850a884a1a381)) = box17503_12_gram1875_run0 := by decide +kernel

private def box17503_12_gram1875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1875_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a89285a9439543))).map Grid.toRows)
private def box17503_12_gram1875_run8 : Option (Grid 11) := box17503_12_gram1875_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1875_run8_eq : (box17503_12_gram1875_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a89285a9439543)) = box17503_12_gram1875_run8 := by decide +kernel

private theorem box17503_12_gram1875_run : box17503_12_gram1873_right.bind (run row17503Orientation.signs 15 0x809490a2905292a89285a943954354a1a9819381438153a850a884a1a381) = box17503_12_gram1875_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a89285a943954354a1a9819381438153a850a884a1a381 box17503_12_gram1875_run0_eq (box17503_12_gram1875_run8_eq)

def box17503_12_gram1875 : Tree 11 := .close 15 0x809490a2905292a89285a943954354a1a9819381438153a850a884a1a381
private theorem box17503_12_gram1875_checked : box17503_12_gram1875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1873_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1875_run (by decide +kernel)

def box17503_12_gram1873 : Tree 11 := .split 9 0xa28582a0a28582a0a251904151a8918484a0 1 8 (115346340908974) box17503_12_gram1874 box17503_12_gram1875
private theorem box17503_12_gram1873_checked : box17503_12_gram1873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1872_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1873_run box17503_12_gram1873_left_eq box17503_12_gram1873_right_eq box17503_12_gram1874_checked box17503_12_gram1875_checked

private def box17503_12_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1872_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a285905292859543938182a053a8a2859184908454a14381904184a082a0a250a310431051a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_12_gram1876_run0 : Option (Grid 11) := box17503_12_gram1876_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1876_run0_eq : (box17503_12_gram1872_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a285905292859543938182a053a8a2859184908454a14381904184a082a0a250a310431051a850a8918484a140a1a081)) = box17503_12_gram1876_run0 := by decide +kernel

private def box17503_12_gram1876_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1876_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a285905292859543938182a053a8a2859184908454a14381904184a082a0a250))).map Grid.toRows)
private def box17503_12_gram1876_run8 : Option (Grid 11) := box17503_12_gram1876_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1876_run8_eq : (box17503_12_gram1876_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a285905292859543938182a053a8a2859184908454a14381904184a082a0a250)) = box17503_12_gram1876_run8 := by decide +kernel

private def box17503_12_gram1876_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1876_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a285905292859543938182a053a8a285))).map Grid.toRows)
private def box17503_12_gram1876_run16 : Option (Grid 11) := box17503_12_gram1876_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1876_run16_eq : (box17503_12_gram1876_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a285905292859543938182a053a8a285)) = box17503_12_gram1876_run16 := by decide +kernel

private def box17503_12_gram1876_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1876_run16.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920))).map Grid.toRows)
private def box17503_12_gram1876_run24 : Option (Grid 11) := box17503_12_gram1876_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1876_run24_eq : (box17503_12_gram1876_run16.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920)) = box17503_12_gram1876_run24 := by decide +kernel

private theorem box17503_12_gram1876_run : box17503_12_gram1872_right.bind (run row17503Orientation.signs 32 0xa092905292a19081a94121a09180a920a285905292859543938182a053a8a2859184908454a14381904184a082a0a250a310431051a850a8918484a140a1a081) = box17503_12_gram1876_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa092905292a19081a94121a09180a920a285905292859543938182a053a8a2859184908454a14381904184a082a0a250a310431051a850a8918484a140a1a081 box17503_12_gram1876_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa092905292a19081a94121a09180a920a285905292859543938182a053a8a2859184908454a14381904184a082a0a250 box17503_12_gram1876_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa092905292a19081a94121a09180a920a285905292859543938182a053a8a285 box17503_12_gram1876_run16_eq (box17503_12_gram1876_run24_eq)))

def box17503_12_gram1876 : Tree 11 := .close 32 0xa092905292a19081a94121a09180a920a285905292859543938182a053a8a2859184908454a14381904184a082a0a250a310431051a850a8918484a140a1a081
private theorem box17503_12_gram1876_checked : box17503_12_gram1876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1872_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1876_run (by decide +kernel)

def box17503_12_gram1872 : Tree 11 := .split 3 0x51a440a1a041 8 10 (-63107408756384) box17503_12_gram1873 box17503_12_gram1876
private theorem box17503_12_gram1872_checked : box17503_12_gram1872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1868_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1872_run box17503_12_gram1872_left_eq box17503_12_gram1872_right_eq box17503_12_gram1873_checked box17503_12_gram1876_checked

def box17503_12_gram1868 : Tree 11 := .split 2 0xa0818031 1 10 (162524551325042) box17503_12_gram1869 box17503_12_gram1872
private theorem box17503_12_gram1868_checked : box17503_12_gram1868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1867_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1868_run box17503_12_gram1868_left_eq box17503_12_gram1868_right_eq box17503_12_gram1869_checked box17503_12_gram1872_checked

private def box17503_12_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1867_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram1877_run0 : Option (Grid 11) := box17503_12_gram1877_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1877_run0_eq : (box17503_12_gram1867_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1877_run0 := by decide +kernel

private theorem box17503_12_gram1877_run : box17503_12_gram1867_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1877_run0 :=
  box17503_12_gram1877_run0_eq

private def box17503_12_gram1877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1877_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1877_left : Option (Grid 11) := box17503_12_gram1877_leftRows.map Grid.ofRows
private theorem box17503_12_gram1877_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1877_run0 0 0 1 10 (162524551325042) false = box17503_12_gram1877_left := by decide +kernel

private def box17503_12_gram1877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1877_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1877_right : Option (Grid 11) := box17503_12_gram1877_rightRows.map Grid.ofRows
private theorem box17503_12_gram1877_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1877_run0 0 0 1 10 (162524551325042) true = box17503_12_gram1877_right := by decide +kernel

private def box17503_12_gram1878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1877_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_12_gram1878_run0 : Option (Grid 11) := box17503_12_gram1878_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1878_run0_eq : (box17503_12_gram1877_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_12_gram1878_run0 := by decide +kernel

private theorem box17503_12_gram1878_run : box17503_12_gram1877_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_12_gram1878_run0 :=
  box17503_12_gram1878_run0_eq

private def box17503_12_gram1878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1878_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1878_left : Option (Grid 11) := box17503_12_gram1878_leftRows.map Grid.ofRows
private theorem box17503_12_gram1878_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1878_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1878_left := by decide +kernel

private def box17503_12_gram1878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1878_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1878_right : Option (Grid 11) := box17503_12_gram1878_rightRows.map Grid.ofRows
private theorem box17503_12_gram1878_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1878_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1878_right := by decide +kernel

private def box17503_12_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1878_left.bind (run row17503Orientation.signs 3 0xa25151a891a4))).map Grid.toRows)
private def box17503_12_gram1879_run0 : Option (Grid 11) := box17503_12_gram1879_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1879_run0_eq : (box17503_12_gram1878_left.bind (run row17503Orientation.signs 3 0xa25151a891a4)) = box17503_12_gram1879_run0 := by decide +kernel

private theorem box17503_12_gram1879_run : box17503_12_gram1878_left.bind (run row17503Orientation.signs 3 0xa25151a891a4) = box17503_12_gram1879_run0 :=
  box17503_12_gram1879_run0_eq

private def box17503_12_gram1879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1879_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1879_left : Option (Grid 11) := box17503_12_gram1879_leftRows.map Grid.ofRows
private theorem box17503_12_gram1879_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1879_run0 0 0 1 8 (139477666303064) false = box17503_12_gram1879_left := by decide +kernel

private def box17503_12_gram1879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1879_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1879_right : Option (Grid 11) := box17503_12_gram1879_rightRows.map Grid.ofRows
private theorem box17503_12_gram1879_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1879_run0 0 0 1 8 (139477666303064) true = box17503_12_gram1879_right := by decide +kernel

private def box17503_12_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1879_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1880_run0 : Option (Grid 11) := box17503_12_gram1880_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1880_run0_eq : (box17503_12_gram1879_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_12_gram1880_run0 := by decide +kernel

private def box17503_12_gram1880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1880_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a093a8a285a94354a1a981938143814081))).map Grid.toRows)
private def box17503_12_gram1880_run8 : Option (Grid 11) := box17503_12_gram1880_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1880_run8_eq : (box17503_12_gram1880_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a093a8a285a94354a1a981938143814081)) = box17503_12_gram1880_run8 := by decide +kernel

private def box17503_12_gram1880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1880_run8.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a0))).map Grid.toRows)
private def box17503_12_gram1880_run16 : Option (Grid 11) := box17503_12_gram1880_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1880_run16_eq : (box17503_12_gram1880_run8.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a0)) = box17503_12_gram1880_run16 := by decide +kernel

private theorem box17503_12_gram1880_run : box17503_12_gram1879_left.bind (run row17503Orientation.signs 24 0x809490a29052a2859285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_12_gram1880_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a29052a2859285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_12_gram1880_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a29052a2859285a943954382a093a8a285a94354a1a981938143814081 box17503_12_gram1880_run8_eq (box17503_12_gram1880_run16_eq))

def box17503_12_gram1880 : Tree 11 := .close 24 0x809490a29052a2859285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_12_gram1880_checked : box17503_12_gram1880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1879_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1880_run (by decide +kernel)

private def box17503_12_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1879_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a884a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1881_run0 : Option (Grid 11) := box17503_12_gram1881_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1881_run0_eq : (box17503_12_gram1879_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a884a140a1a981a381a0818031)) = box17503_12_gram1881_run0 := by decide +kernel

private def box17503_12_gram1881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1881_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a285a943954354a19381438182a053a891a8))).map Grid.toRows)
private def box17503_12_gram1881_run8 : Option (Grid 11) := box17503_12_gram1881_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1881_run8_eq : (box17503_12_gram1881_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a285a943954354a19381438182a053a891a8)) = box17503_12_gram1881_run8 := by decide +kernel

private def box17503_12_gram1881_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1881_run8.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a285))).map Grid.toRows)
private def box17503_12_gram1881_run16 : Option (Grid 11) := box17503_12_gram1881_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1881_run16_eq : (box17503_12_gram1881_run8.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a285)) = box17503_12_gram1881_run16 := by decide +kernel

private def box17503_12_gram1881_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1881_run16.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_12_gram1881_run24 : Option (Grid 11) := box17503_12_gram1881_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1881_run24_eq : (box17503_12_gram1881_run16.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_12_gram1881_run24 := by decide +kernel

private theorem box17503_12_gram1881_run : box17503_12_gram1879_right.bind (run row17503Orientation.signs 26 0x809490a29052a2859285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a884a140a1a981a381a0818031) = box17503_12_gram1881_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490a29052a2859285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a884a140a1a981a381a0818031 box17503_12_gram1881_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a29052a2859285a94382a095a893a8a285a943954354a19381438182a053a891a8 box17503_12_gram1881_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a29052a2859285a94382a095a893a8a285 box17503_12_gram1881_run16_eq (box17503_12_gram1881_run24_eq)))

def box17503_12_gram1881 : Tree 11 := .close 26 0x809490a29052a2859285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a884a140a1a981a381a0818031
private theorem box17503_12_gram1881_checked : box17503_12_gram1881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1879_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1881_run (by decide +kernel)

def box17503_12_gram1879 : Tree 11 := .split 3 0xa25151a891a4 1 8 (139477666303064) box17503_12_gram1880 box17503_12_gram1881
private theorem box17503_12_gram1879_checked : box17503_12_gram1879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1878_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1879_run box17503_12_gram1879_left_eq box17503_12_gram1879_right_eq box17503_12_gram1880_checked box17503_12_gram1881_checked

private def box17503_12_gram1882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1878_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_12_gram1882_run0 : Option (Grid 11) := box17503_12_gram1882_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1882_run0_eq : (box17503_12_gram1878_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081)) = box17503_12_gram1882_run0 := by decide +kernel

private theorem box17503_12_gram1882_run : box17503_12_gram1878_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081) = box17503_12_gram1882_run0 :=
  box17503_12_gram1882_run0_eq

private def box17503_12_gram1882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1882_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1882_left : Option (Grid 11) := box17503_12_gram1882_leftRows.map Grid.ofRows
private theorem box17503_12_gram1882_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1882_run0 0 0 1 8 (139477666303064) false = box17503_12_gram1882_left := by decide +kernel

private def box17503_12_gram1882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1882_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1882_right : Option (Grid 11) := box17503_12_gram1882_rightRows.map Grid.ofRows
private theorem box17503_12_gram1882_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1882_run0 0 0 1 8 (139477666303064) true = box17503_12_gram1882_right := by decide +kernel

private def box17503_12_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1882_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1883_run0 : Option (Grid 11) := box17503_12_gram1883_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1883_run0_eq : (box17503_12_gram1882_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_12_gram1883_run0 := by decide +kernel

private def box17503_12_gram1883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1883_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_12_gram1883_run8 : Option (Grid 11) := box17503_12_gram1883_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1883_run8_eq : (box17503_12_gram1883_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0)) = box17503_12_gram1883_run8 := by decide +kernel

private def box17503_12_gram1883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1883_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_12_gram1883_run16 : Option (Grid 11) := box17503_12_gram1883_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1883_run16_eq : (box17503_12_gram1883_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_12_gram1883_run16 := by decide +kernel

private theorem box17503_12_gram1883_run : box17503_12_gram1882_left.bind (run row17503Orientation.signs 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_12_gram1883_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_12_gram1883_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a193814381408182a0 box17503_12_gram1883_run8_eq (box17503_12_gram1883_run16_eq))

def box17503_12_gram1883 : Tree 11 := .close 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_12_gram1883_checked : box17503_12_gram1883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1882_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1883_run (by decide +kernel)

private def box17503_12_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1882_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1884_run0 : Option (Grid 11) := box17503_12_gram1884_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1884_run0_eq : (box17503_12_gram1882_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_12_gram1884_run0 := by decide +kernel

private def box17503_12_gram1884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1884_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_12_gram1884_run8 : Option (Grid 11) := box17503_12_gram1884_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1884_run8_eq : (box17503_12_gram1884_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081)) = box17503_12_gram1884_run8 := by decide +kernel

private def box17503_12_gram1884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1884_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_12_gram1884_run16 : Option (Grid 11) := box17503_12_gram1884_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1884_run16_eq : (box17503_12_gram1884_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_12_gram1884_run16 := by decide +kernel

private theorem box17503_12_gram1884_run : box17503_12_gram1882_right.bind (run row17503Orientation.signs 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_12_gram1884_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_12_gram1884_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a2859285a943954354a1a981938143814081 box17503_12_gram1884_run8_eq (box17503_12_gram1884_run16_eq))

def box17503_12_gram1884 : Tree 11 := .close 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_12_gram1884_checked : box17503_12_gram1884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1882_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1884_run (by decide +kernel)

def box17503_12_gram1882 : Tree 11 := .split 7 0xa28582a0a28582a0a25151a8a081 1 8 (139477666303064) box17503_12_gram1883 box17503_12_gram1884
private theorem box17503_12_gram1882_checked : box17503_12_gram1882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1878_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1882_run box17503_12_gram1882_left_eq box17503_12_gram1882_right_eq box17503_12_gram1883_checked box17503_12_gram1884_checked

def box17503_12_gram1878 : Tree 11 := .split 1 0x51a4 8 10 (-63107408756384) box17503_12_gram1879 box17503_12_gram1882
private theorem box17503_12_gram1878_checked : box17503_12_gram1878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1877_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1878_run box17503_12_gram1878_left_eq box17503_12_gram1878_right_eq box17503_12_gram1879_checked box17503_12_gram1882_checked

private def box17503_12_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1877_right.bind (run row17503Orientation.signs 6 0x91a4a98191a4a98191a451a4))).map Grid.toRows)
private def box17503_12_gram1885_run0 : Option (Grid 11) := box17503_12_gram1885_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1885_run0_eq : (box17503_12_gram1877_right.bind (run row17503Orientation.signs 6 0x91a4a98191a4a98191a451a4)) = box17503_12_gram1885_run0 := by decide +kernel

private theorem box17503_12_gram1885_run : box17503_12_gram1877_right.bind (run row17503Orientation.signs 6 0x91a4a98191a4a98191a451a4) = box17503_12_gram1885_run0 :=
  box17503_12_gram1885_run0_eq

private def box17503_12_gram1885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1885_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1885_left : Option (Grid 11) := box17503_12_gram1885_leftRows.map Grid.ofRows
private theorem box17503_12_gram1885_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1885_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1885_left := by decide +kernel

private def box17503_12_gram1885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1885_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1885_right : Option (Grid 11) := box17503_12_gram1885_rightRows.map Grid.ofRows
private theorem box17503_12_gram1885_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1885_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1885_right := by decide +kernel

private def box17503_12_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1885_left.bind (run row17503Orientation.signs 6 0x90319381a25191a851a884a1))).map Grid.toRows)
private def box17503_12_gram1886_run0 : Option (Grid 11) := box17503_12_gram1886_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1886_run0_eq : (box17503_12_gram1885_left.bind (run row17503Orientation.signs 6 0x90319381a25191a851a884a1)) = box17503_12_gram1886_run0 := by decide +kernel

private theorem box17503_12_gram1886_run : box17503_12_gram1885_left.bind (run row17503Orientation.signs 6 0x90319381a25191a851a884a1) = box17503_12_gram1886_run0 :=
  box17503_12_gram1886_run0_eq

private def box17503_12_gram1886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1886_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1886_left : Option (Grid 11) := box17503_12_gram1886_leftRows.map Grid.ofRows
private theorem box17503_12_gram1886_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1886_run0 0 0 1 8 (139477666303064) false = box17503_12_gram1886_left := by decide +kernel

private def box17503_12_gram1886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1886_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1886_right : Option (Grid 11) := box17503_12_gram1886_rightRows.map Grid.ofRows
private theorem box17503_12_gram1886_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1886_run0 0 0 1 8 (139477666303064) true = box17503_12_gram1886_right := by decide +kernel

private def box17503_12_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1886_left.bind (run row17503Orientation.signs 8 0x90a29081a941a041a98091804098a2859052908182a0a285928582a095a8a28591a4a943954354a1438182a093a853a851a890a850a8a94384a1a981a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram1887_run0 : Option (Grid 11) := box17503_12_gram1887_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1887_run0_eq : (box17503_12_gram1886_left.bind (run row17503Orientation.signs 8 0x90a29081a941a041a98091804098a2859052908182a0a285928582a095a8a28591a4a943954354a1438182a093a853a851a890a850a8a94384a1a981a3814381a0818031)) = box17503_12_gram1887_run0 := by decide +kernel

private def box17503_12_gram1887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1887_run0.bind (run row17503Orientation.signs 8 0x90a29081a941a041a98091804098a2859052908182a0a285928582a095a8a28591a4a943954354a1438182a093a853a851a890a8))).map Grid.toRows)
private def box17503_12_gram1887_run8 : Option (Grid 11) := box17503_12_gram1887_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1887_run8_eq : (box17503_12_gram1887_run0.bind (run row17503Orientation.signs 8 0x90a29081a941a041a98091804098a2859052908182a0a285928582a095a8a28591a4a943954354a1438182a093a853a851a890a8)) = box17503_12_gram1887_run8 := by decide +kernel

private def box17503_12_gram1887_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1887_run8.bind (run row17503Orientation.signs 8 0x90a29081a941a041a98091804098a2859052908182a0a285928582a095a8a28591a4a943))).map Grid.toRows)
private def box17503_12_gram1887_run16 : Option (Grid 11) := box17503_12_gram1887_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1887_run16_eq : (box17503_12_gram1887_run8.bind (run row17503Orientation.signs 8 0x90a29081a941a041a98091804098a2859052908182a0a285928582a095a8a28591a4a943)) = box17503_12_gram1887_run16 := by decide +kernel

private def box17503_12_gram1887_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1887_run16.bind (run row17503Orientation.signs 8 0x90a29081a941a041a98091804098a28590529081))).map Grid.toRows)
private def box17503_12_gram1887_run24 : Option (Grid 11) := box17503_12_gram1887_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1887_run24_eq : (box17503_12_gram1887_run16.bind (run row17503Orientation.signs 8 0x90a29081a941a041a98091804098a28590529081)) = box17503_12_gram1887_run24 := by decide +kernel

private def box17503_12_gram1887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1887_run24.bind (run row17503Orientation.signs 2 0x90a29081))).map Grid.toRows)
private def box17503_12_gram1887_run32 : Option (Grid 11) := box17503_12_gram1887_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1887_run32_eq : (box17503_12_gram1887_run24.bind (run row17503Orientation.signs 2 0x90a29081)) = box17503_12_gram1887_run32 := by decide +kernel

private theorem box17503_12_gram1887_run : box17503_12_gram1886_left.bind (run row17503Orientation.signs 34 0x90a29081a941a041a98091804098a2859052908182a0a285928582a095a8a28591a4a943954354a1438182a093a853a851a890a850a8a94384a1a981a3814381a0818031) = box17503_12_gram1887_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x90a29081a941a041a98091804098a2859052908182a0a285928582a095a8a28591a4a943954354a1438182a093a853a851a890a850a8a94384a1a981a3814381a0818031 box17503_12_gram1887_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x90a29081a941a041a98091804098a2859052908182a0a285928582a095a8a28591a4a943954354a1438182a093a853a851a890a8 box17503_12_gram1887_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x90a29081a941a041a98091804098a2859052908182a0a285928582a095a8a28591a4a943 box17503_12_gram1887_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x90a29081a941a041a98091804098a28590529081 box17503_12_gram1887_run24_eq (box17503_12_gram1887_run32_eq))))

def box17503_12_gram1887 : Tree 11 := .close 34 0x90a29081a941a041a98091804098a2859052908182a0a285928582a095a8a28591a4a943954354a1438182a093a853a851a890a850a8a94384a1a981a3814381a0818031
private theorem box17503_12_gram1887_checked : box17503_12_gram1887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1886_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1887_run (by decide +kernel)

private def box17503_12_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1886_right.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285a94382a095a893a8a943954354a143814081a251215093a853a891a851a890a850a8a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1888_run0 : Option (Grid 11) := box17503_12_gram1888_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1888_run0_eq : (box17503_12_gram1886_right.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285a94382a095a893a8a943954354a143814081a251215093a853a891a851a890a850a8a94384a1a38193814381a0818031)) = box17503_12_gram1888_run0 := by decide +kernel

private def box17503_12_gram1888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1888_run0.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285a94382a095a893a8a943954354a143814081a251215093a853a891a851a890a8))).map Grid.toRows)
private def box17503_12_gram1888_run8 : Option (Grid 11) := box17503_12_gram1888_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1888_run8_eq : (box17503_12_gram1888_run0.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285a94382a095a893a8a943954354a143814081a251215093a853a891a851a890a8)) = box17503_12_gram1888_run8 := by decide +kernel

private def box17503_12_gram1888_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1888_run8.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285a94382a095a893a8a943954354a14381))).map Grid.toRows)
private def box17503_12_gram1888_run16 : Option (Grid 11) := box17503_12_gram1888_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1888_run16_eq : (box17503_12_gram1888_run8.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285a94382a095a893a8a943954354a14381)) = box17503_12_gram1888_run16 := by decide +kernel

private def box17503_12_gram1888_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1888_run16.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285))).map Grid.toRows)
private def box17503_12_gram1888_run24 : Option (Grid 11) := box17503_12_gram1888_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1888_run24_eq : (box17503_12_gram1888_run16.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285)) = box17503_12_gram1888_run24 := by decide +kernel

private def box17503_12_gram1888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1888_run24.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285))).map Grid.toRows)
private def box17503_12_gram1888_run32 : Option (Grid 11) := box17503_12_gram1888_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1888_run32_eq : (box17503_12_gram1888_run24.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285)) = box17503_12_gram1888_run32 := by decide +kernel

private def box17503_12_gram1888_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1888_run32.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a285))).map Grid.toRows)
private def box17503_12_gram1888_run40 : Option (Grid 11) := box17503_12_gram1888_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1888_run40_eq : (box17503_12_gram1888_run32.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a285)) = box17503_12_gram1888_run40 := by decide +kernel

private def box17503_12_gram1888_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1888_run40.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0))).map Grid.toRows)
private def box17503_12_gram1888_run48 : Option (Grid 11) := box17503_12_gram1888_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1888_run48_eq : (box17503_12_gram1888_run40.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a32182a0)) = box17503_12_gram1888_run48 := by decide +kernel

private def box17503_12_gram1888_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1888_run48.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_12_gram1888_run56 : Option (Grid 11) := box17503_12_gram1888_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1888_run56_eq : (box17503_12_gram1888_run48.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_12_gram1888_run56 := by decide +kernel

private theorem box17503_12_gram1888_run : box17503_12_gram1886_right.bind (run row17503Orientation.signs 58 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285a94382a095a893a8a943954354a143814081a251215093a853a891a851a890a850a8a94384a1a38193814381a0818031) = box17503_12_gram1888_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285a94382a095a893a8a943954354a143814081a251215093a853a891a851a890a850a8a94384a1a38193814381a0818031 box17503_12_gram1888_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285a94382a095a893a8a943954354a143814081a251215093a853a891a851a890a8 box17503_12_gram1888_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285a94382a095a893a8a943954354a14381 box17503_12_gram1888_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285 box17503_12_gram1888_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285 box17503_12_gram1888_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a285 box17503_12_gram1888_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a993a82198829591a4a9434381a32182a0 box17503_12_gram1888_run48_eq (box17503_12_gram1888_run56_eq)))))))

def box17503_12_gram1888 : Tree 11 := .close 58 0x321032a993a82198829591a4a9434381a32182a0849091802130321032a995a893a8a28590524081a9418490a28091808295a285928591a49052908182a095a8a2859285a94382a095a893a8a943954354a143814081a251215093a853a891a851a890a850a8a94384a1a38193814381a0818031
private theorem box17503_12_gram1888_checked : box17503_12_gram1888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1886_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1888_run (by decide +kernel)

def box17503_12_gram1886 : Tree 11 := .split 6 0x90319381a25191a851a884a1 1 8 (139477666303064) box17503_12_gram1887 box17503_12_gram1888
private theorem box17503_12_gram1886_checked : box17503_12_gram1886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1885_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1886_run box17503_12_gram1886_left_eq box17503_12_gram1886_right_eq box17503_12_gram1887_checked box17503_12_gram1888_checked

private def box17503_12_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1885_right.bind (run row17503Orientation.signs 3 0xa25151a884a1))).map Grid.toRows)
private def box17503_12_gram1889_run0 : Option (Grid 11) := box17503_12_gram1889_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1889_run0_eq : (box17503_12_gram1885_right.bind (run row17503Orientation.signs 3 0xa25151a884a1)) = box17503_12_gram1889_run0 := by decide +kernel

private theorem box17503_12_gram1889_run : box17503_12_gram1885_right.bind (run row17503Orientation.signs 3 0xa25151a884a1) = box17503_12_gram1889_run0 :=
  box17503_12_gram1889_run0_eq

private def box17503_12_gram1889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1889_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1889_left : Option (Grid 11) := box17503_12_gram1889_leftRows.map Grid.ofRows
private theorem box17503_12_gram1889_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1889_run0 0 0 1 8 (139477666303064) false = box17503_12_gram1889_left := by decide +kernel

private def box17503_12_gram1889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1889_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1889_right : Option (Grid 11) := box17503_12_gram1889_rightRows.map Grid.ofRows
private theorem box17503_12_gram1889_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1889_run0 0 0 1 8 (139477666303064) true = box17503_12_gram1889_right := by decide +kernel

private def box17503_12_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1889_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1890_run0 : Option (Grid 11) := box17503_12_gram1890_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1890_run0_eq : (box17503_12_gram1889_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_12_gram1890_run0 := by decide +kernel

private def box17503_12_gram1890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1890_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a285a94354a1a981938143814081))).map Grid.toRows)
private def box17503_12_gram1890_run8 : Option (Grid 11) := box17503_12_gram1890_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1890_run8_eq : (box17503_12_gram1890_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a285a94354a1a981938143814081)) = box17503_12_gram1890_run8 := by decide +kernel

private def box17503_12_gram1890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1890_run8.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a0))).map Grid.toRows)
private def box17503_12_gram1890_run16 : Option (Grid 11) := box17503_12_gram1890_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1890_run16_eq : (box17503_12_gram1890_run8.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a0)) = box17503_12_gram1890_run16 := by decide +kernel

private theorem box17503_12_gram1890_run : box17503_12_gram1889_left.bind (run row17503Orientation.signs 24 0x8094905292a8a2859285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_12_gram1890_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905292a8a2859285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_12_gram1890_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292a8a2859285a943954382a093a8a285a94354a1a981938143814081 box17503_12_gram1890_run8_eq (box17503_12_gram1890_run16_eq))

def box17503_12_gram1890 : Tree 11 := .close 24 0x8094905292a8a2859285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_12_gram1890_checked : box17503_12_gram1890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1889_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1890_run (by decide +kernel)

private def box17503_12_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1889_right.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1891_run0 : Option (Grid 11) := box17503_12_gram1891_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1891_run0_eq : (box17503_12_gram1889_right.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031)) = box17503_12_gram1891_run0 := by decide +kernel

private def box17503_12_gram1891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1891_run0.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a943))).map Grid.toRows)
private def box17503_12_gram1891_run8 : Option (Grid 11) := box17503_12_gram1891_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1891_run8_eq : (box17503_12_gram1891_run0.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a943)) = box17503_12_gram1891_run8 := by decide +kernel

private def box17503_12_gram1891_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1891_run8.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943))).map Grid.toRows)
private def box17503_12_gram1891_run16 : Option (Grid 11) := box17503_12_gram1891_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1891_run16_eq : (box17503_12_gram1891_run8.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943)) = box17503_12_gram1891_run16 := by decide +kernel

private theorem box17503_12_gram1891_run : box17503_12_gram1889_right.bind (run row17503Orientation.signs 24 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031) = box17503_12_gram1891_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031 box17503_12_gram1891_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a943 box17503_12_gram1891_run8_eq (box17503_12_gram1891_run16_eq))

def box17503_12_gram1891 : Tree 11 := .close 24 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031
private theorem box17503_12_gram1891_checked : box17503_12_gram1891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1889_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1891_run (by decide +kernel)

def box17503_12_gram1889 : Tree 11 := .split 3 0xa25151a884a1 1 8 (139477666303064) box17503_12_gram1890 box17503_12_gram1891
private theorem box17503_12_gram1889_checked : box17503_12_gram1889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1885_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1889_run box17503_12_gram1889_left_eq box17503_12_gram1889_right_eq box17503_12_gram1890_checked box17503_12_gram1891_checked

def box17503_12_gram1885 : Tree 11 := .split 6 0x91a4a98191a4a98191a451a4 8 10 (-63107408756384) box17503_12_gram1886 box17503_12_gram1889
private theorem box17503_12_gram1885_checked : box17503_12_gram1885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1877_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1885_run box17503_12_gram1885_left_eq box17503_12_gram1885_right_eq box17503_12_gram1886_checked box17503_12_gram1889_checked

def box17503_12_gram1877 : Tree 11 := .split 1 0x8031 1 10 (162524551325042) box17503_12_gram1878 box17503_12_gram1885
private theorem box17503_12_gram1877_checked : box17503_12_gram1877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1867_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1877_run box17503_12_gram1877_left_eq box17503_12_gram1877_right_eq box17503_12_gram1878_checked box17503_12_gram1885_checked

def box17503_12_gram1867 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram1868 box17503_12_gram1877
theorem box17503_12_gram1867_checked : box17503_12_gram1867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1835_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1867_run box17503_12_gram1867_left_eq box17503_12_gram1867_right_eq box17503_12_gram1868_checked box17503_12_gram1877_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
