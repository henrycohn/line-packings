module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram201_run : box17503_8_gram200_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram200_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram200_left

private def box17503_8_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram200_left 0 0 1 10 (71858036567557) false).map Grid.toRows)
private def box17503_8_gram201_left : Option (Grid 11) := box17503_8_gram201_leftRows.map Grid.ofRows
private theorem box17503_8_gram201_left_eq : splitChild? row17503Orientation.signs box17503_8_gram200_left 0 0 1 10 (71858036567557) false = box17503_8_gram201_left := by decide +kernel

private def box17503_8_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram200_left 0 0 1 10 (71858036567557) true).map Grid.toRows)
private def box17503_8_gram201_right : Option (Grid 11) := box17503_8_gram201_rightRows.map Grid.ofRows
private theorem box17503_8_gram201_right_eq : splitChild? row17503Orientation.signs box17503_8_gram200_left 0 0 1 10 (71858036567557) true = box17503_8_gram201_right := by decide +kernel

private def box17503_8_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram201_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_8_gram202_run0 : Option (Grid 11) := box17503_8_gram202_run0Rows.map Grid.ofRows
private theorem box17503_8_gram202_run0_eq : (box17503_8_gram201_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_8_gram202_run0 := by decide +kernel

private theorem box17503_8_gram202_run : box17503_8_gram201_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_8_gram202_run0 :=
  box17503_8_gram202_run0_eq

private def box17503_8_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram202_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram202_left : Option (Grid 11) := box17503_8_gram202_leftRows.map Grid.ofRows
private theorem box17503_8_gram202_left_eq : splitChild? row17503Orientation.signs box17503_8_gram202_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram202_left := by decide +kernel

private def box17503_8_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram202_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram202_right : Option (Grid 11) := box17503_8_gram202_rightRows.map Grid.ofRows
private theorem box17503_8_gram202_right_eq : splitChild? row17503Orientation.signs box17503_8_gram202_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram202_right := by decide +kernel

private def box17503_8_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram202_left.bind (run row17503Orientation.signs 2 0x53a882a5))).map Grid.toRows)
private def box17503_8_gram203_run0 : Option (Grid 11) := box17503_8_gram203_run0Rows.map Grid.ofRows
private theorem box17503_8_gram203_run0_eq : (box17503_8_gram202_left.bind (run row17503Orientation.signs 2 0x53a882a5)) = box17503_8_gram203_run0 := by decide +kernel

private theorem box17503_8_gram203_run : box17503_8_gram202_left.bind (run row17503Orientation.signs 2 0x53a882a5) = box17503_8_gram203_run0 :=
  box17503_8_gram203_run0_eq

private def box17503_8_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram203_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram203_left : Option (Grid 11) := box17503_8_gram203_leftRows.map Grid.ofRows
private theorem box17503_8_gram203_left_eq : splitChild? row17503Orientation.signs box17503_8_gram203_run0 0 0 1 8 (124662301298082) false = box17503_8_gram203_left := by decide +kernel

private def box17503_8_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram203_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram203_right : Option (Grid 11) := box17503_8_gram203_rightRows.map Grid.ofRows
private theorem box17503_8_gram203_right_eq : splitChild? row17503Orientation.signs box17503_8_gram203_run0 0 0 1 8 (124662301298082) true = box17503_8_gram203_right := by decide +kernel

private def box17503_8_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram203_left.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a281a251a9802180215051a850a85187a087758371835183708350a287a1a08187318031))).map Grid.toRows)
private def box17503_8_gram204_run0 : Option (Grid 11) := box17503_8_gram204_run0Rows.map Grid.ofRows
private theorem box17503_8_gram204_run0_eq : (box17503_8_gram203_left.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a281a251a9802180215051a850a85187a087758371835183708350a287a1a08187318031)) = box17503_8_gram204_run0 := by decide +kernel

private def box17503_8_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram204_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a281a251a9802180215051a850a85187a0877583))).map Grid.toRows)
private def box17503_8_gram204_run8 : Option (Grid 11) := box17503_8_gram204_run8Rows.map Grid.ofRows
private theorem box17503_8_gram204_run8_eq : (box17503_8_gram204_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a281a251a9802180215051a850a85187a0877583)) = box17503_8_gram204_run8 := by decide +kernel

private def box17503_8_gram204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram204_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a281a251))).map Grid.toRows)
private def box17503_8_gram204_run16 : Option (Grid 11) := box17503_8_gram204_run16Rows.map Grid.ofRows
private theorem box17503_8_gram204_run16_eq : (box17503_8_gram204_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a281a251)) = box17503_8_gram204_run16 := by decide +kernel

private theorem box17503_8_gram204_run : box17503_8_gram203_left.bind (run row17503Orientation.signs 24 0x7296728575a192a182a19781a281a251a9802180215051a850a85187a087758371835183708350a287a1a08187318031) = box17503_8_gram204_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x7296728575a192a182a19781a281a251a9802180215051a850a85187a087758371835183708350a287a1a08187318031 box17503_8_gram204_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x7296728575a192a182a19781a281a251a9802180215051a850a85187a0877583 box17503_8_gram204_run8_eq (box17503_8_gram204_run16_eq))

def box17503_8_gram204 : Tree 11 := .close 24 0x7296728575a192a182a19781a281a251a9802180215051a850a85187a087758371835183708350a287a1a08187318031
private theorem box17503_8_gram204_checked : box17503_8_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram203_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram204_run (by decide +kernel)

private def box17503_8_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram203_right.bind (run row17503Orientation.signs 2 0x51838031))).map Grid.toRows)
private def box17503_8_gram205_run0 : Option (Grid 11) := box17503_8_gram205_run0Rows.map Grid.ofRows
private theorem box17503_8_gram205_run0_eq : (box17503_8_gram203_right.bind (run row17503Orientation.signs 2 0x51838031)) = box17503_8_gram205_run0 := by decide +kernel

private theorem box17503_8_gram205_run : box17503_8_gram203_right.bind (run row17503Orientation.signs 2 0x51838031) = box17503_8_gram205_run0 :=
  box17503_8_gram205_run0_eq

private def box17503_8_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram205_run0 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram205_left : Option (Grid 11) := box17503_8_gram205_leftRows.map Grid.ofRows
private theorem box17503_8_gram205_left_eq : splitChild? row17503Orientation.signs box17503_8_gram205_run0 0 0 1 10 (59235188271882) false = box17503_8_gram205_left := by decide +kernel

private def box17503_8_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram205_run0 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram205_right : Option (Grid 11) := box17503_8_gram205_rightRows.map Grid.ofRows
private theorem box17503_8_gram205_right_eq : splitChild? row17503Orientation.signs box17503_8_gram205_run0 0 0 1 10 (59235188271882) true = box17503_8_gram205_right := by decide +kernel

private def box17503_8_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram205_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a2857183708387a175a182a1a251904151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram206_run0 : Option (Grid 11) := box17503_8_gram206_run0Rows.map Grid.ofRows
private theorem box17503_8_gram206_run0_eq : (box17503_8_gram205_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a2857183708387a175a182a1a251904151a8918487a384a1a381a081)) = box17503_8_gram206_run0 := by decide +kernel

private def box17503_8_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram206_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a2857183708387a175a182a1))).map Grid.toRows)
private def box17503_8_gram206_run8 : Option (Grid 11) := box17503_8_gram206_run8Rows.map Grid.ofRows
private theorem box17503_8_gram206_run8_eq : (box17503_8_gram206_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a2857183708387a175a182a1)) = box17503_8_gram206_run8 := by decide +kernel

private def box17503_8_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram206_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a980))).map Grid.toRows)
private def box17503_8_gram206_run16 : Option (Grid 11) := box17503_8_gram206_run16Rows.map Grid.ofRows
private theorem box17503_8_gram206_run16_eq : (box17503_8_gram206_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a980)) = box17503_8_gram206_run16 := by decide +kernel

private def box17503_8_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram206_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_8_gram206_run24 : Option (Grid 11) := box17503_8_gram206_run24Rows.map Grid.ofRows
private theorem box17503_8_gram206_run24_eq : (box17503_8_gram206_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_8_gram206_run24 := by decide +kernel

private theorem box17503_8_gram206_run : box17503_8_gram205_left.bind (run row17503Orientation.signs 25 0x21a77296a28592a19781a25182a021a0a9805187a087a2857183708387a175a182a1a251904151a8918487a384a1a381a081) = box17503_8_gram206_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a77296a28592a19781a25182a021a0a9805187a087a2857183708387a175a182a1a251904151a8918487a384a1a381a081 box17503_8_gram206_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a19781a25182a021a0a9805187a087a2857183708387a175a182a1 box17503_8_gram206_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a19781a25182a021a0a980 box17503_8_gram206_run16_eq (box17503_8_gram206_run24_eq)))

def box17503_8_gram206 : Tree 11 := .close 25 0x21a77296a28592a19781a25182a021a0a9805187a087a2857183708387a175a182a1a251904151a8918487a384a1a381a081
private theorem box17503_8_gram206_checked : box17503_8_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram205_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram206_run (by decide +kernel)

private def box17503_8_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram205_right.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a042989276a285728575a154a182a0a251518775a1978175a851a887a151a050a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram207_run0 : Option (Grid 11) := box17503_8_gram207_run0Rows.map Grid.ofRows
private theorem box17503_8_gram207_run0_eq : (box17503_8_gram205_right.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a042989276a285728575a154a182a0a251518775a1978175a851a887a151a050a8918487a384a1a381a081)) = box17503_8_gram207_run0 := by decide +kernel

private def box17503_8_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram207_run0.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a042989276a285728575a154a182a0a251518775a1978175a851a8))).map Grid.toRows)
private def box17503_8_gram207_run8 : Option (Grid 11) := box17503_8_gram207_run8Rows.map Grid.ofRows
private theorem box17503_8_gram207_run8_eq : (box17503_8_gram207_run0.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a042989276a285728575a154a182a0a251518775a1978175a851a8)) = box17503_8_gram207_run8 := by decide +kernel

private def box17503_8_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram207_run8.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a042989276a285728575a1))).map Grid.toRows)
private def box17503_8_gram207_run16 : Option (Grid 11) := box17503_8_gram207_run16Rows.map Grid.ofRows
private theorem box17503_8_gram207_run16_eq : (box17503_8_gram207_run8.bind (run row17503Orientation.signs 8 0xa94242a14251a92121a042989276a285728575a1)) = box17503_8_gram207_run16 := by decide +kernel

private def box17503_8_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram207_run16.bind (run row17503Orientation.signs 2 0xa94242a1))).map Grid.toRows)
private def box17503_8_gram207_run24 : Option (Grid 11) := box17503_8_gram207_run24Rows.map Grid.ofRows
private theorem box17503_8_gram207_run24_eq : (box17503_8_gram207_run16.bind (run row17503Orientation.signs 2 0xa94242a1)) = box17503_8_gram207_run24 := by decide +kernel

private theorem box17503_8_gram207_run : box17503_8_gram205_right.bind (run row17503Orientation.signs 26 0xa94242a14251a92121a042989276a285728575a154a182a0a251518775a1978175a851a887a151a050a8918487a384a1a381a081) = box17503_8_gram207_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa94242a14251a92121a042989276a285728575a154a182a0a251518775a1978175a851a887a151a050a8918487a384a1a381a081 box17503_8_gram207_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa94242a14251a92121a042989276a285728575a154a182a0a251518775a1978175a851a8 box17503_8_gram207_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa94242a14251a92121a042989276a285728575a1 box17503_8_gram207_run16_eq (box17503_8_gram207_run24_eq)))

def box17503_8_gram207 : Tree 11 := .close 26 0xa94242a14251a92121a042989276a285728575a154a182a0a251518775a1978175a851a887a151a050a8918487a384a1a381a081
private theorem box17503_8_gram207_checked : box17503_8_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram205_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram207_run (by decide +kernel)

def box17503_8_gram205 : Tree 11 := .split 2 0x51838031 1 10 (59235188271882) box17503_8_gram206 box17503_8_gram207
private theorem box17503_8_gram205_checked : box17503_8_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram203_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram205_run box17503_8_gram205_left_eq box17503_8_gram205_right_eq box17503_8_gram206_checked box17503_8_gram207_checked

def box17503_8_gram203 : Tree 11 := .split 2 0x53a882a5 1 8 (124662301298082) box17503_8_gram204 box17503_8_gram205
private theorem box17503_8_gram203_checked : box17503_8_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram202_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram203_run box17503_8_gram203_left_eq box17503_8_gram203_right_eq box17503_8_gram204_checked box17503_8_gram205_checked

private def box17503_8_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram202_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_8_gram208_run0 : Option (Grid 11) := box17503_8_gram208_run0Rows.map Grid.ofRows
private theorem box17503_8_gram208_run0_eq : (box17503_8_gram202_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_8_gram208_run0 := by decide +kernel

private theorem box17503_8_gram208_run : box17503_8_gram202_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_8_gram208_run0 :=
  box17503_8_gram208_run0_eq

private def box17503_8_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram208_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram208_left : Option (Grid 11) := box17503_8_gram208_leftRows.map Grid.ofRows
private theorem box17503_8_gram208_left_eq : splitChild? row17503Orientation.signs box17503_8_gram208_run0 0 0 1 8 (124662301298082) false = box17503_8_gram208_left := by decide +kernel

private def box17503_8_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram208_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram208_right : Option (Grid 11) := box17503_8_gram208_rightRows.map Grid.ofRows
private theorem box17503_8_gram208_right_eq : splitChild? row17503Orientation.signs box17503_8_gram208_run0 0 0 1 8 (124662301298082) true = box17503_8_gram208_right := by decide +kernel

private def box17503_8_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram208_left.bind (run row17503Orientation.signs 7 0xa871873171a881a787a3a3818731))).map Grid.toRows)
private def box17503_8_gram209_run0 : Option (Grid 11) := box17503_8_gram209_run0Rows.map Grid.ofRows
private theorem box17503_8_gram209_run0_eq : (box17503_8_gram208_left.bind (run row17503Orientation.signs 7 0xa871873171a881a787a3a3818731)) = box17503_8_gram209_run0 := by decide +kernel

private theorem box17503_8_gram209_run : box17503_8_gram208_left.bind (run row17503Orientation.signs 7 0xa871873171a881a787a3a3818731) = box17503_8_gram209_run0 :=
  box17503_8_gram209_run0_eq

def box17503_8_gram209 : Tree 11 := .close 7 0xa871873171a881a787a3a3818731
private theorem box17503_8_gram209_checked : box17503_8_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram208_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram209_run (by decide +kernel)

private def box17503_8_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram208_right.bind (run row17503Orientation.signs 8 0x429882a772969276a285728575a192a142a19781a25184a082a042a021a0a9805187a087a2857183708387a175a182a14081a25175a851a887a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram210_run0 : Option (Grid 11) := box17503_8_gram210_run0Rows.map Grid.ofRows
private theorem box17503_8_gram210_run0_eq : (box17503_8_gram208_right.bind (run row17503Orientation.signs 8 0x429882a772969276a285728575a192a142a19781a25184a082a042a021a0a9805187a087a2857183708387a175a182a14081a25175a851a887a3518384a1a381a0818031)) = box17503_8_gram210_run0 := by decide +kernel

private def box17503_8_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram210_run0.bind (run row17503Orientation.signs 8 0x429882a772969276a285728575a192a142a19781a25184a082a042a021a0a9805187a087a2857183708387a175a182a14081a251))).map Grid.toRows)
private def box17503_8_gram210_run8 : Option (Grid 11) := box17503_8_gram210_run8Rows.map Grid.ofRows
private theorem box17503_8_gram210_run8_eq : (box17503_8_gram210_run0.bind (run row17503Orientation.signs 8 0x429882a772969276a285728575a192a142a19781a25184a082a042a021a0a9805187a087a2857183708387a175a182a14081a251)) = box17503_8_gram210_run8 := by decide +kernel

private def box17503_8_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram210_run8.bind (run row17503Orientation.signs 8 0x429882a772969276a285728575a192a142a19781a25184a082a042a021a0a9805187a087))).map Grid.toRows)
private def box17503_8_gram210_run16 : Option (Grid 11) := box17503_8_gram210_run16Rows.map Grid.ofRows
private theorem box17503_8_gram210_run16_eq : (box17503_8_gram210_run8.bind (run row17503Orientation.signs 8 0x429882a772969276a285728575a192a142a19781a25184a082a042a021a0a9805187a087)) = box17503_8_gram210_run16 := by decide +kernel

private def box17503_8_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram210_run16.bind (run row17503Orientation.signs 8 0x429882a772969276a285728575a192a142a19781))).map Grid.toRows)
private def box17503_8_gram210_run24 : Option (Grid 11) := box17503_8_gram210_run24Rows.map Grid.ofRows
private theorem box17503_8_gram210_run24_eq : (box17503_8_gram210_run16.bind (run row17503Orientation.signs 8 0x429882a772969276a285728575a192a142a19781)) = box17503_8_gram210_run24 := by decide +kernel

private def box17503_8_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram210_run24.bind (run row17503Orientation.signs 2 0x429882a7))).map Grid.toRows)
private def box17503_8_gram210_run32 : Option (Grid 11) := box17503_8_gram210_run32Rows.map Grid.ofRows
private theorem box17503_8_gram210_run32_eq : (box17503_8_gram210_run24.bind (run row17503Orientation.signs 2 0x429882a7)) = box17503_8_gram210_run32 := by decide +kernel

private theorem box17503_8_gram210_run : box17503_8_gram208_right.bind (run row17503Orientation.signs 34 0x429882a772969276a285728575a192a142a19781a25184a082a042a021a0a9805187a087a2857183708387a175a182a14081a25175a851a887a3518384a1a381a0818031) = box17503_8_gram210_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x429882a772969276a285728575a192a142a19781a25184a082a042a021a0a9805187a087a2857183708387a175a182a14081a25175a851a887a3518384a1a381a0818031 box17503_8_gram210_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x429882a772969276a285728575a192a142a19781a25184a082a042a021a0a9805187a087a2857183708387a175a182a14081a251 box17503_8_gram210_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x429882a772969276a285728575a192a142a19781a25184a082a042a021a0a9805187a087 box17503_8_gram210_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x429882a772969276a285728575a192a142a19781 box17503_8_gram210_run24_eq (box17503_8_gram210_run32_eq))))

def box17503_8_gram210 : Tree 11 := .close 34 0x429882a772969276a285728575a192a142a19781a25184a082a042a021a0a9805187a087a2857183708387a175a182a14081a25175a851a887a3518384a1a381a0818031
private theorem box17503_8_gram210_checked : box17503_8_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram208_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram210_run (by decide +kernel)

def box17503_8_gram208 : Tree 11 := .split 2 0x53a8a381 1 8 (124662301298082) box17503_8_gram209 box17503_8_gram210
private theorem box17503_8_gram208_checked : box17503_8_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram202_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram208_run box17503_8_gram208_left_eq box17503_8_gram208_right_eq box17503_8_gram209_checked box17503_8_gram210_checked

def box17503_8_gram202 : Tree 11 := .split 3 0xa041408184a1 8 10 (-122349429750259) box17503_8_gram203 box17503_8_gram208
private theorem box17503_8_gram202_checked : box17503_8_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram201_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram202_run box17503_8_gram202_left_eq box17503_8_gram202_right_eq box17503_8_gram203_checked box17503_8_gram208_checked

private def box17503_8_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram201_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_8_gram211_run0 : Option (Grid 11) := box17503_8_gram211_run0Rows.map Grid.ofRows
private theorem box17503_8_gram211_run0_eq : (box17503_8_gram201_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_8_gram211_run0 := by decide +kernel

private theorem box17503_8_gram211_run : box17503_8_gram201_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_8_gram211_run0 :=
  box17503_8_gram211_run0_eq

private def box17503_8_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram211_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram211_left : Option (Grid 11) := box17503_8_gram211_leftRows.map Grid.ofRows
private theorem box17503_8_gram211_left_eq : splitChild? row17503Orientation.signs box17503_8_gram211_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram211_left := by decide +kernel

private def box17503_8_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram211_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram211_right : Option (Grid 11) := box17503_8_gram211_rightRows.map Grid.ofRows
private theorem box17503_8_gram211_right_eq : splitChild? row17503Orientation.signs box17503_8_gram211_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram211_right := by decide +kernel

private def box17503_8_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram211_left.bind (run row17503Orientation.signs 2 0x53a882a5))).map Grid.toRows)
private def box17503_8_gram212_run0 : Option (Grid 11) := box17503_8_gram212_run0Rows.map Grid.ofRows
private theorem box17503_8_gram212_run0_eq : (box17503_8_gram211_left.bind (run row17503Orientation.signs 2 0x53a882a5)) = box17503_8_gram212_run0 := by decide +kernel

private theorem box17503_8_gram212_run : box17503_8_gram211_left.bind (run row17503Orientation.signs 2 0x53a882a5) = box17503_8_gram212_run0 :=
  box17503_8_gram212_run0_eq

private def box17503_8_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram212_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram212_left : Option (Grid 11) := box17503_8_gram212_leftRows.map Grid.ofRows
private theorem box17503_8_gram212_left_eq : splitChild? row17503Orientation.signs box17503_8_gram212_run0 0 0 1 8 (124662301298082) false = box17503_8_gram212_left := by decide +kernel

private def box17503_8_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram212_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram212_right : Option (Grid 11) := box17503_8_gram212_rightRows.map Grid.ofRows
private theorem box17503_8_gram212_right_eq : splitChild? row17503Orientation.signs box17503_8_gram212_run0 0 0 1 8 (124662301298082) true = box17503_8_gram212_right := by decide +kernel

private def box17503_8_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram212_left.bind (run row17503Orientation.signs 8 0x4081a04175a851a8518384a1408187318031))).map Grid.toRows)
private def box17503_8_gram213_run0 : Option (Grid 11) := box17503_8_gram213_run0Rows.map Grid.ofRows
private theorem box17503_8_gram213_run0_eq : (box17503_8_gram212_left.bind (run row17503Orientation.signs 8 0x4081a04175a851a8518384a1408187318031)) = box17503_8_gram213_run0 := by decide +kernel

private def box17503_8_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram213_run0.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_8_gram213_run8 : Option (Grid 11) := box17503_8_gram213_run8Rows.map Grid.ofRows
private theorem box17503_8_gram213_run8_eq : (box17503_8_gram213_run0.bind (run row17503Orientation.signs 1 0x4081)) = box17503_8_gram213_run8 := by decide +kernel

private theorem box17503_8_gram213_run : box17503_8_gram212_left.bind (run row17503Orientation.signs 9 0x4081a04175a851a8518384a1408187318031) = box17503_8_gram213_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4081a04175a851a8518384a1408187318031 box17503_8_gram213_run0_eq (box17503_8_gram213_run8_eq)

private def box17503_8_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram213_run8 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram213_left : Option (Grid 11) := box17503_8_gram213_leftRows.map Grid.ofRows
private theorem box17503_8_gram213_left_eq : splitChild? row17503Orientation.signs box17503_8_gram213_run8 0 0 1 10 (84480884863232) false = box17503_8_gram213_left := by decide +kernel

private def box17503_8_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram213_run8 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram213_right : Option (Grid 11) := box17503_8_gram213_rightRows.map Grid.ofRows
private theorem box17503_8_gram213_right_eq : splitChild? row17503Orientation.signs box17503_8_gram213_run8 0 0 1 10 (84480884863232) true = box17503_8_gram213_right := by decide +kernel

private def box17503_8_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram213_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a174a182a197817481a251873184a05187a08791847183708387a175a184a1a081))).map Grid.toRows)
private def box17503_8_gram214_run0 : Option (Grid 11) := box17503_8_gram214_run0Rows.map Grid.ofRows
private theorem box17503_8_gram214_run0_eq : (box17503_8_gram213_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a174a182a197817481a251873184a05187a08791847183708387a175a184a1a081)) = box17503_8_gram214_run0 := by decide +kernel

private def box17503_8_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram214_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a174a182a197817481a251873184a05187))).map Grid.toRows)
private def box17503_8_gram214_run8 : Option (Grid 11) := box17503_8_gram214_run8Rows.map Grid.ofRows
private theorem box17503_8_gram214_run8_eq : (box17503_8_gram214_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a174a182a197817481a251873184a05187)) = box17503_8_gram214_run8 := by decide +kernel

private def box17503_8_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram214_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a1))).map Grid.toRows)
private def box17503_8_gram214_run16 : Option (Grid 11) := box17503_8_gram214_run16Rows.map Grid.ofRows
private theorem box17503_8_gram214_run16_eq : (box17503_8_gram214_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a1)) = box17503_8_gram214_run16 := by decide +kernel

private def box17503_8_gram214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram214_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_8_gram214_run24 : Option (Grid 11) := box17503_8_gram214_run24Rows.map Grid.ofRows
private theorem box17503_8_gram214_run24_eq : (box17503_8_gram214_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_8_gram214_run24 := by decide +kernel

private theorem box17503_8_gram214_run : box17503_8_gram213_left.bind (run row17503Orientation.signs 25 0xa21021a9a0879276a28572859184a97475a174a182a197817481a251873184a05187a08791847183708387a175a184a1a081) = box17503_8_gram214_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a9a0879276a28572859184a97475a174a182a197817481a251873184a05187a08791847183708387a175a184a1a081 box17503_8_gram214_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a9a0879276a28572859184a97475a174a182a197817481a251873184a05187 box17503_8_gram214_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9a0879276a28572859184a97475a1 box17503_8_gram214_run16_eq (box17503_8_gram214_run24_eq)))

def box17503_8_gram214 : Tree 11 := .close 25 0xa21021a9a0879276a28572859184a97475a174a182a197817481a251873184a05187a08791847183708387a175a184a1a081
private theorem box17503_8_gram214_checked : box17503_8_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram213_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram214_run (by decide +kernel)

private def box17503_8_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram213_right.bind (run row17503Orientation.signs 8 0x92767251518750a275a19781a25151879184718387a175a1408184a051a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_8_gram215_run0 : Option (Grid 11) := box17503_8_gram215_run0Rows.map Grid.ofRows
private theorem box17503_8_gram215_run0_eq : (box17503_8_gram213_right.bind (run row17503Orientation.signs 8 0x92767251518750a275a19781a25151879184718387a175a1408184a051a887a384a1a381a081a371)) = box17503_8_gram215_run0 := by decide +kernel

private def box17503_8_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram215_run0.bind (run row17503Orientation.signs 8 0x92767251518750a275a19781a25151879184718387a175a1))).map Grid.toRows)
private def box17503_8_gram215_run8 : Option (Grid 11) := box17503_8_gram215_run8Rows.map Grid.ofRows
private theorem box17503_8_gram215_run8_eq : (box17503_8_gram215_run0.bind (run row17503Orientation.signs 8 0x92767251518750a275a19781a25151879184718387a175a1)) = box17503_8_gram215_run8 := by decide +kernel

private def box17503_8_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram215_run8.bind (run row17503Orientation.signs 4 0x92767251518750a2))).map Grid.toRows)
private def box17503_8_gram215_run16 : Option (Grid 11) := box17503_8_gram215_run16Rows.map Grid.ofRows
private theorem box17503_8_gram215_run16_eq : (box17503_8_gram215_run8.bind (run row17503Orientation.signs 4 0x92767251518750a2)) = box17503_8_gram215_run16 := by decide +kernel

private theorem box17503_8_gram215_run : box17503_8_gram213_right.bind (run row17503Orientation.signs 20 0x92767251518750a275a19781a25151879184718387a175a1408184a051a887a384a1a381a081a371) = box17503_8_gram215_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x92767251518750a275a19781a25151879184718387a175a1408184a051a887a384a1a381a081a371 box17503_8_gram215_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x92767251518750a275a19781a25151879184718387a175a1 box17503_8_gram215_run8_eq (box17503_8_gram215_run16_eq))

private def box17503_8_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram215_run16 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram215_left : Option (Grid 11) := box17503_8_gram215_leftRows.map Grid.ofRows
private theorem box17503_8_gram215_left_eq : splitChild? row17503Orientation.signs box17503_8_gram215_run16 0 0 8 10 (-134972278045934) false = box17503_8_gram215_left := by decide +kernel

private def box17503_8_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram215_run16 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram215_right : Option (Grid 11) := box17503_8_gram215_rightRows.map Grid.ofRows
private theorem box17503_8_gram215_right_eq : splitChild? row17503Orientation.signs box17503_8_gram215_run16 0 0 8 10 (-134972278045934) true = box17503_8_gram215_right := by decide +kernel

private def box17503_8_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram215_left.bind (run row17503Orientation.signs 8 0x90849082905292a182a190a1a2818271a2519031a9802180215051a850a882a5938491844381a08184a0))).map Grid.toRows)
private def box17503_8_gram216_run0 : Option (Grid 11) := box17503_8_gram216_run0Rows.map Grid.ofRows
private theorem box17503_8_gram216_run0_eq : (box17503_8_gram215_left.bind (run row17503Orientation.signs 8 0x90849082905292a182a190a1a2818271a2519031a9802180215051a850a882a5938491844381a08184a0)) = box17503_8_gram216_run0 := by decide +kernel

private def box17503_8_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram216_run0.bind (run row17503Orientation.signs 8 0x90849082905292a182a190a1a2818271a2519031a98021802150))).map Grid.toRows)
private def box17503_8_gram216_run8 : Option (Grid 11) := box17503_8_gram216_run8Rows.map Grid.ofRows
private theorem box17503_8_gram216_run8_eq : (box17503_8_gram216_run0.bind (run row17503Orientation.signs 8 0x90849082905292a182a190a1a2818271a2519031a98021802150)) = box17503_8_gram216_run8 := by decide +kernel

private def box17503_8_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram216_run8.bind (run row17503Orientation.signs 5 0x90849082905292a182a1))).map Grid.toRows)
private def box17503_8_gram216_run16 : Option (Grid 11) := box17503_8_gram216_run16Rows.map Grid.ofRows
private theorem box17503_8_gram216_run16_eq : (box17503_8_gram216_run8.bind (run row17503Orientation.signs 5 0x90849082905292a182a1)) = box17503_8_gram216_run16 := by decide +kernel

private theorem box17503_8_gram216_run : box17503_8_gram215_left.bind (run row17503Orientation.signs 21 0x90849082905292a182a190a1a2818271a2519031a9802180215051a850a882a5938491844381a08184a0) = box17503_8_gram216_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x90849082905292a182a190a1a2818271a2519031a9802180215051a850a882a5938491844381a08184a0 box17503_8_gram216_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x90849082905292a182a190a1a2818271a2519031a98021802150 box17503_8_gram216_run8_eq (box17503_8_gram216_run16_eq))

def box17503_8_gram216 : Tree 11 := .close 21 0x90849082905292a182a190a1a2818271a2519031a9802180215051a850a882a5938491844381a08184a0
private theorem box17503_8_gram216_checked : box17503_8_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram215_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram216_run (by decide +kernel)

private def box17503_8_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram215_right.bind (run row17503Orientation.signs 8 0x905292a1a981a2819081a251903121808270215050a85187a08793849184708350a287a184a14381a081))).map Grid.toRows)
private def box17503_8_gram217_run0 : Option (Grid 11) := box17503_8_gram217_run0Rows.map Grid.ofRows
private theorem box17503_8_gram217_run0_eq : (box17503_8_gram215_right.bind (run row17503Orientation.signs 8 0x905292a1a981a2819081a251903121808270215050a85187a08793849184708350a287a184a14381a081)) = box17503_8_gram217_run0 := by decide +kernel

private def box17503_8_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram217_run0.bind (run row17503Orientation.signs 8 0x905292a1a981a2819081a251903121808270215050a85187a087))).map Grid.toRows)
private def box17503_8_gram217_run8 : Option (Grid 11) := box17503_8_gram217_run8Rows.map Grid.ofRows
private theorem box17503_8_gram217_run8_eq : (box17503_8_gram217_run0.bind (run row17503Orientation.signs 8 0x905292a1a981a2819081a251903121808270215050a85187a087)) = box17503_8_gram217_run8 := by decide +kernel

private def box17503_8_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram217_run8.bind (run row17503Orientation.signs 5 0x905292a1a981a2819081))).map Grid.toRows)
private def box17503_8_gram217_run16 : Option (Grid 11) := box17503_8_gram217_run16Rows.map Grid.ofRows
private theorem box17503_8_gram217_run16_eq : (box17503_8_gram217_run8.bind (run row17503Orientation.signs 5 0x905292a1a981a2819081)) = box17503_8_gram217_run16 := by decide +kernel

private theorem box17503_8_gram217_run : box17503_8_gram215_right.bind (run row17503Orientation.signs 21 0x905292a1a981a2819081a251903121808270215050a85187a08793849184708350a287a184a14381a081) = box17503_8_gram217_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905292a1a981a2819081a251903121808270215050a85187a08793849184708350a287a184a14381a081 box17503_8_gram217_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a1a981a2819081a251903121808270215050a85187a087 box17503_8_gram217_run8_eq (box17503_8_gram217_run16_eq))

def box17503_8_gram217 : Tree 11 := .close 21 0x905292a1a981a2819081a251903121808270215050a85187a08793849184708350a287a184a14381a081
private theorem box17503_8_gram217_checked : box17503_8_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram215_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram217_run (by decide +kernel)

def box17503_8_gram215 : Tree 11 := .split 20 0x92767251518750a275a19781a25151879184718387a175a1408184a051a887a384a1a381a081a371 8 10 (-134972278045934) box17503_8_gram216 box17503_8_gram217
private theorem box17503_8_gram215_checked : box17503_8_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram213_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram215_run box17503_8_gram215_left_eq box17503_8_gram215_right_eq box17503_8_gram216_checked box17503_8_gram217_checked

def box17503_8_gram213 : Tree 11 := .split 9 0x4081a04175a851a8518384a1408187318031 1 10 (84480884863232) box17503_8_gram214 box17503_8_gram215
private theorem box17503_8_gram213_checked : box17503_8_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram212_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram213_run box17503_8_gram213_left_eq box17503_8_gram213_right_eq box17503_8_gram214_checked box17503_8_gram215_checked

private def box17503_8_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram212_right.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_8_gram218_run0 : Option (Grid 11) := box17503_8_gram218_run0Rows.map Grid.ofRows
private theorem box17503_8_gram218_run0_eq : (box17503_8_gram212_right.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_8_gram218_run0 := by decide +kernel

private theorem box17503_8_gram218_run : box17503_8_gram212_right.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_8_gram218_run0 :=
  box17503_8_gram218_run0_eq

private def box17503_8_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram218_run0 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram218_left : Option (Grid 11) := box17503_8_gram218_leftRows.map Grid.ofRows
private theorem box17503_8_gram218_left_eq : splitChild? row17503Orientation.signs box17503_8_gram218_run0 0 0 1 10 (84480884863232) false = box17503_8_gram218_left := by decide +kernel

private def box17503_8_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram218_run0 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram218_right : Option (Grid 11) := box17503_8_gram218_rightRows.map Grid.ofRows
private theorem box17503_8_gram218_right_eq : splitChild? row17503Orientation.signs box17503_8_gram218_run0 0 0 1 10 (84480884863232) true = box17503_8_gram218_right := by decide +kernel

private def box17503_8_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram218_left.bind (run row17503Orientation.signs 6 0x512050a887a3a381a081a371))).map Grid.toRows)
private def box17503_8_gram219_run0 : Option (Grid 11) := box17503_8_gram219_run0Rows.map Grid.ofRows
private theorem box17503_8_gram219_run0_eq : (box17503_8_gram218_left.bind (run row17503Orientation.signs 6 0x512050a887a3a381a081a371)) = box17503_8_gram219_run0 := by decide +kernel

private theorem box17503_8_gram219_run : box17503_8_gram218_left.bind (run row17503Orientation.signs 6 0x512050a887a3a381a081a371) = box17503_8_gram219_run0 :=
  box17503_8_gram219_run0_eq

private def box17503_8_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram219_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram219_left : Option (Grid 11) := box17503_8_gram219_leftRows.map Grid.ofRows
private theorem box17503_8_gram219_left_eq : splitChild? row17503Orientation.signs box17503_8_gram219_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram219_left := by decide +kernel

private def box17503_8_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram219_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram219_right : Option (Grid 11) := box17503_8_gram219_rightRows.map Grid.ofRows
private theorem box17503_8_gram219_right_eq : splitChild? row17503Orientation.signs box17503_8_gram219_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram219_right := by decide +kernel

private def box17503_8_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram219_left.bind (run row17503Orientation.signs 8 0x804242a140a182318421a0212130321021a932a84298927672a5a28597a182a042a021a0a980908375a1a25151a8518797a4938487a174a17481438175a882a5918487a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram220_run0 : Option (Grid 11) := box17503_8_gram220_run0Rows.map Grid.ofRows
private theorem box17503_8_gram220_run0_eq : (box17503_8_gram219_left.bind (run row17503Orientation.signs 8 0x804242a140a182318421a0212130321021a932a84298927672a5a28597a182a042a021a0a980908375a1a25151a8518797a4938487a174a17481438175a882a5918487a384a1a381a081)) = box17503_8_gram220_run0 := by decide +kernel

private def box17503_8_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram220_run0.bind (run row17503Orientation.signs 8 0x804242a140a182318421a0212130321021a932a84298927672a5a28597a182a042a021a0a980908375a1a25151a8518797a4938487a174a17481))).map Grid.toRows)
private def box17503_8_gram220_run8 : Option (Grid 11) := box17503_8_gram220_run8Rows.map Grid.ofRows
private theorem box17503_8_gram220_run8_eq : (box17503_8_gram220_run0.bind (run row17503Orientation.signs 8 0x804242a140a182318421a0212130321021a932a84298927672a5a28597a182a042a021a0a980908375a1a25151a8518797a4938487a174a17481)) = box17503_8_gram220_run8 := by decide +kernel

private def box17503_8_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram220_run8.bind (run row17503Orientation.signs 8 0x804242a140a182318421a0212130321021a932a84298927672a5a28597a182a042a021a0a980908375a1))).map Grid.toRows)
private def box17503_8_gram220_run16 : Option (Grid 11) := box17503_8_gram220_run16Rows.map Grid.ofRows
private theorem box17503_8_gram220_run16_eq : (box17503_8_gram220_run8.bind (run row17503Orientation.signs 8 0x804242a140a182318421a0212130321021a932a84298927672a5a28597a182a042a021a0a980908375a1)) = box17503_8_gram220_run16 := by decide +kernel

private def box17503_8_gram220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram220_run16.bind (run row17503Orientation.signs 8 0x804242a140a182318421a0212130321021a932a84298927672a5))).map Grid.toRows)
private def box17503_8_gram220_run24 : Option (Grid 11) := box17503_8_gram220_run24Rows.map Grid.ofRows
private theorem box17503_8_gram220_run24_eq : (box17503_8_gram220_run16.bind (run row17503Orientation.signs 8 0x804242a140a182318421a0212130321021a932a84298927672a5)) = box17503_8_gram220_run24 := by decide +kernel

private def box17503_8_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram220_run24.bind (run row17503Orientation.signs 5 0x804242a140a182318421))).map Grid.toRows)
private def box17503_8_gram220_run32 : Option (Grid 11) := box17503_8_gram220_run32Rows.map Grid.ofRows
private theorem box17503_8_gram220_run32_eq : (box17503_8_gram220_run24.bind (run row17503Orientation.signs 5 0x804242a140a182318421)) = box17503_8_gram220_run32 := by decide +kernel

private theorem box17503_8_gram220_run : box17503_8_gram219_left.bind (run row17503Orientation.signs 37 0x804242a140a182318421a0212130321021a932a84298927672a5a28597a182a042a021a0a980908375a1a25151a8518797a4938487a174a17481438175a882a5918487a384a1a381a081) = box17503_8_gram220_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x804242a140a182318421a0212130321021a932a84298927672a5a28597a182a042a021a0a980908375a1a25151a8518797a4938487a174a17481438175a882a5918487a384a1a381a081 box17503_8_gram220_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x804242a140a182318421a0212130321021a932a84298927672a5a28597a182a042a021a0a980908375a1a25151a8518797a4938487a174a17481 box17503_8_gram220_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x804242a140a182318421a0212130321021a932a84298927672a5a28597a182a042a021a0a980908375a1 box17503_8_gram220_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x804242a140a182318421a0212130321021a932a84298927672a5 box17503_8_gram220_run24_eq (box17503_8_gram220_run32_eq))))

def box17503_8_gram220 : Tree 11 := .close 37 0x804242a140a182318421a0212130321021a932a84298927672a5a28597a182a042a021a0a980908375a1a25151a8518797a4938487a174a17481438175a882a5918487a384a1a381a081
private theorem box17503_8_gram220_checked : box17503_8_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram219_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram220_run (by decide +kernel)

private def box17503_8_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram219_right.bind (run row17503Orientation.signs 8 0x2194918484934293918342534392934292a142a193814381a25142512130321021a94298518792769184a97475a174a154a182a197817481a251725184a075a853a851a8918487a184a140a1a081))).map Grid.toRows)
private def box17503_8_gram221_run0 : Option (Grid 11) := box17503_8_gram221_run0Rows.map Grid.ofRows
private theorem box17503_8_gram221_run0_eq : (box17503_8_gram219_right.bind (run row17503Orientation.signs 8 0x2194918484934293918342534392934292a142a193814381a25142512130321021a94298518792769184a97475a174a154a182a197817481a251725184a075a853a851a8918487a184a140a1a081)) = box17503_8_gram221_run0 := by decide +kernel

private def box17503_8_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram221_run0.bind (run row17503Orientation.signs 8 0x2194918484934293918342534392934292a142a193814381a25142512130321021a94298518792769184a97475a174a154a182a197817481a251725184a0))).map Grid.toRows)
private def box17503_8_gram221_run8 : Option (Grid 11) := box17503_8_gram221_run8Rows.map Grid.ofRows
private theorem box17503_8_gram221_run8_eq : (box17503_8_gram221_run0.bind (run row17503Orientation.signs 8 0x2194918484934293918342534392934292a142a193814381a25142512130321021a94298518792769184a97475a174a154a182a197817481a251725184a0)) = box17503_8_gram221_run8 := by decide +kernel

private def box17503_8_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram221_run8.bind (run row17503Orientation.signs 8 0x2194918484934293918342534392934292a142a193814381a25142512130321021a94298518792769184a97475a1))).map Grid.toRows)
private def box17503_8_gram221_run16 : Option (Grid 11) := box17503_8_gram221_run16Rows.map Grid.ofRows
private theorem box17503_8_gram221_run16_eq : (box17503_8_gram221_run8.bind (run row17503Orientation.signs 8 0x2194918484934293918342534392934292a142a193814381a25142512130321021a94298518792769184a97475a1)) = box17503_8_gram221_run16 := by decide +kernel

private def box17503_8_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram221_run16.bind (run row17503Orientation.signs 8 0x2194918484934293918342534392934292a142a193814381a25142512130))).map Grid.toRows)
private def box17503_8_gram221_run24 : Option (Grid 11) := box17503_8_gram221_run24Rows.map Grid.ofRows
private theorem box17503_8_gram221_run24_eq : (box17503_8_gram221_run16.bind (run row17503Orientation.signs 8 0x2194918484934293918342534392934292a142a193814381a25142512130)) = box17503_8_gram221_run24 := by decide +kernel

private def box17503_8_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram221_run24.bind (run row17503Orientation.signs 7 0x2194918484934293918342534392))).map Grid.toRows)
private def box17503_8_gram221_run32 : Option (Grid 11) := box17503_8_gram221_run32Rows.map Grid.ofRows
private theorem box17503_8_gram221_run32_eq : (box17503_8_gram221_run24.bind (run row17503Orientation.signs 7 0x2194918484934293918342534392)) = box17503_8_gram221_run32 := by decide +kernel

private theorem box17503_8_gram221_run : box17503_8_gram219_right.bind (run row17503Orientation.signs 39 0x2194918484934293918342534392934292a142a193814381a25142512130321021a94298518792769184a97475a174a154a182a197817481a251725184a075a853a851a8918487a184a140a1a081) = box17503_8_gram221_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x2194918484934293918342534392934292a142a193814381a25142512130321021a94298518792769184a97475a174a154a182a197817481a251725184a075a853a851a8918487a184a140a1a081 box17503_8_gram221_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x2194918484934293918342534392934292a142a193814381a25142512130321021a94298518792769184a97475a174a154a182a197817481a251725184a0 box17503_8_gram221_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x2194918484934293918342534392934292a142a193814381a25142512130321021a94298518792769184a97475a1 box17503_8_gram221_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x2194918484934293918342534392934292a142a193814381a25142512130 box17503_8_gram221_run24_eq (box17503_8_gram221_run32_eq))))

def box17503_8_gram221 : Tree 11 := .close 39 0x2194918484934293918342534392934292a142a193814381a25142512130321021a94298518792769184a97475a174a154a182a197817481a251725184a075a853a851a8918487a184a140a1a081
private theorem box17503_8_gram221_checked : box17503_8_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram219_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram221_run (by decide +kernel)

def box17503_8_gram219 : Tree 11 := .split 6 0x512050a887a3a381a081a371 8 10 (-134972278045934) box17503_8_gram220 box17503_8_gram221
private theorem box17503_8_gram219_checked : box17503_8_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram218_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram219_run box17503_8_gram219_left_eq box17503_8_gram219_right_eq box17503_8_gram220_checked box17503_8_gram221_checked

private def box17503_8_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram218_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_8_gram222_run0 : Option (Grid 11) := box17503_8_gram222_run0Rows.map Grid.ofRows
private theorem box17503_8_gram222_run0_eq : (box17503_8_gram218_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_8_gram222_run0 := by decide +kernel

private theorem box17503_8_gram222_run : box17503_8_gram218_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_8_gram222_run0 :=
  box17503_8_gram222_run0_eq

private def box17503_8_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram222_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram222_left : Option (Grid 11) := box17503_8_gram222_leftRows.map Grid.ofRows
private theorem box17503_8_gram222_left_eq : splitChild? row17503Orientation.signs box17503_8_gram222_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram222_left := by decide +kernel

private def box17503_8_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram222_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram222_right : Option (Grid 11) := box17503_8_gram222_rightRows.map Grid.ofRows
private theorem box17503_8_gram222_right_eq : splitChild? row17503Orientation.signs box17503_8_gram222_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram222_right := by decide +kernel

private def box17503_8_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram222_left.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a121a0a980a28590a4a08282a0a28597a474a1425182a0a25121a0745375a154a1a25151a84381512053a850a882a584a1a081))).map Grid.toRows)
private def box17503_8_gram223_run0 : Option (Grid 11) := box17503_8_gram223_run0Rows.map Grid.ofRows
private theorem box17503_8_gram223_run0_eq : (box17503_8_gram222_left.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a121a0a980a28590a4a08282a0a28597a474a1425182a0a25121a0745375a154a1a25151a84381512053a850a882a584a1a081)) = box17503_8_gram223_run0 := by decide +kernel

private def box17503_8_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram223_run0.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a121a0a980a28590a4a08282a0a28597a474a1425182a0a25121a0745375a154a1a251))).map Grid.toRows)
private def box17503_8_gram223_run8 : Option (Grid 11) := box17503_8_gram223_run8Rows.map Grid.ofRows
private theorem box17503_8_gram223_run8_eq : (box17503_8_gram223_run0.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a121a0a980a28590a4a08282a0a28597a474a1425182a0a25121a0745375a154a1a251)) = box17503_8_gram223_run8 := by decide +kernel

private def box17503_8_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram223_run8.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a121a0a980a28590a4a08282a0a28597a474a1))).map Grid.toRows)
private def box17503_8_gram223_run16 : Option (Grid 11) := box17503_8_gram223_run16Rows.map Grid.ofRows
private theorem box17503_8_gram223_run16_eq : (box17503_8_gram223_run8.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a121a0a980a28590a4a08282a0a28597a474a1)) = box17503_8_gram223_run16 := by decide +kernel

private def box17503_8_gram223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram223_run16.bind (run row17503Orientation.signs 7 0x42989276976292a172a142a121a0))).map Grid.toRows)
private def box17503_8_gram223_run24 : Option (Grid 11) := box17503_8_gram223_run24Rows.map Grid.ofRows
private theorem box17503_8_gram223_run24_eq : (box17503_8_gram223_run16.bind (run row17503Orientation.signs 7 0x42989276976292a172a142a121a0)) = box17503_8_gram223_run24 := by decide +kernel

private theorem box17503_8_gram223_run : box17503_8_gram222_left.bind (run row17503Orientation.signs 31 0x42989276976292a172a142a121a0a980a28590a4a08282a0a28597a474a1425182a0a25121a0745375a154a1a25151a84381512053a850a882a584a1a081) = box17503_8_gram223_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x42989276976292a172a142a121a0a980a28590a4a08282a0a28597a474a1425182a0a25121a0745375a154a1a25151a84381512053a850a882a584a1a081 box17503_8_gram223_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x42989276976292a172a142a121a0a980a28590a4a08282a0a28597a474a1425182a0a25121a0745375a154a1a251 box17503_8_gram223_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x42989276976292a172a142a121a0a980a28590a4a08282a0a28597a474a1 box17503_8_gram223_run16_eq (box17503_8_gram223_run24_eq)))

def box17503_8_gram223 : Tree 11 := .close 31 0x42989276976292a172a142a121a0a980a28590a4a08282a0a28597a474a1425182a0a25121a0745375a154a1a25151a84381512053a850a882a584a1a081
private theorem box17503_8_gram223_checked : box17503_8_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram222_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram223_run (by decide +kernel)

private def box17503_8_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram222_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a182a021a0927672a5a28582a0a98075a19781a251904151a85187518387a175a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram224_run0 : Option (Grid 11) := box17503_8_gram224_run0Rows.map Grid.ofRows
private theorem box17503_8_gram224_run0_eq : (box17503_8_gram222_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a182a021a0927672a5a28582a0a98075a19781a251904151a85187518387a175a8918487a384a140a1a381a081)) = box17503_8_gram224_run0 := by decide +kernel

private def box17503_8_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram224_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a182a021a0927672a5a28582a0a98075a19781a251904151a851875183))).map Grid.toRows)
private def box17503_8_gram224_run8 : Option (Grid 11) := box17503_8_gram224_run8Rows.map Grid.ofRows
private theorem box17503_8_gram224_run8_eq : (box17503_8_gram224_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a182a021a0927672a5a28582a0a98075a19781a251904151a851875183)) = box17503_8_gram224_run8 := by decide +kernel

private def box17503_8_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram224_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a182a021a0927672a5a28582a0))).map Grid.toRows)
private def box17503_8_gram224_run16 : Option (Grid 11) := box17503_8_gram224_run16Rows.map Grid.ofRows
private theorem box17503_8_gram224_run16_eq : (box17503_8_gram224_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a182a021a0927672a5a28582a0)) = box17503_8_gram224_run16 := by decide +kernel

private def box17503_8_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram224_run16.bind (run row17503Orientation.signs 6 0x21a7219772969276a2859762))).map Grid.toRows)
private def box17503_8_gram224_run24 : Option (Grid 11) := box17503_8_gram224_run24Rows.map Grid.ofRows
private theorem box17503_8_gram224_run24_eq : (box17503_8_gram224_run16.bind (run row17503Orientation.signs 6 0x21a7219772969276a2859762)) = box17503_8_gram224_run24 := by decide +kernel

private theorem box17503_8_gram224_run : box17503_8_gram222_right.bind (run row17503Orientation.signs 30 0x21a7219772969276a285976292a172a182a021a0927672a5a28582a0a98075a19781a251904151a85187518387a175a8918487a384a140a1a381a081) = box17503_8_gram224_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a7219772969276a285976292a172a182a021a0927672a5a28582a0a98075a19781a251904151a85187518387a175a8918487a384a140a1a381a081 box17503_8_gram224_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a7219772969276a285976292a172a182a021a0927672a5a28582a0a98075a19781a251904151a851875183 box17503_8_gram224_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7219772969276a285976292a172a182a021a0927672a5a28582a0 box17503_8_gram224_run16_eq (box17503_8_gram224_run24_eq)))

def box17503_8_gram224 : Tree 11 := .close 30 0x21a7219772969276a285976292a172a182a021a0927672a5a28582a0a98075a19781a251904151a85187518387a175a8918487a384a140a1a381a081
private theorem box17503_8_gram224_checked : box17503_8_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram222_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram224_run (by decide +kernel)

def box17503_8_gram222 : Tree 11 := .split 1 0xa371 8 10 (-134972278045934) box17503_8_gram223 box17503_8_gram224
private theorem box17503_8_gram222_checked : box17503_8_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram218_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram222_run box17503_8_gram222_left_eq box17503_8_gram222_right_eq box17503_8_gram223_checked box17503_8_gram224_checked

def box17503_8_gram218 : Tree 11 := .split 4 0xa041408184a18031 1 10 (84480884863232) box17503_8_gram219 box17503_8_gram222
private theorem box17503_8_gram218_checked : box17503_8_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram212_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram218_run box17503_8_gram218_left_eq box17503_8_gram218_right_eq box17503_8_gram219_checked box17503_8_gram222_checked

def box17503_8_gram212 : Tree 11 := .split 2 0x53a882a5 1 8 (124662301298082) box17503_8_gram213 box17503_8_gram218
private theorem box17503_8_gram212_checked : box17503_8_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram211_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram212_run box17503_8_gram212_left_eq box17503_8_gram212_right_eq box17503_8_gram213_checked box17503_8_gram218_checked

private def box17503_8_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram211_right.bind (run row17503Orientation.signs 4 0xa041408175a884a1))).map Grid.toRows)
private def box17503_8_gram225_run0 : Option (Grid 11) := box17503_8_gram225_run0Rows.map Grid.ofRows
private theorem box17503_8_gram225_run0_eq : (box17503_8_gram211_right.bind (run row17503Orientation.signs 4 0xa041408175a884a1)) = box17503_8_gram225_run0 := by decide +kernel

private theorem box17503_8_gram225_run : box17503_8_gram211_right.bind (run row17503Orientation.signs 4 0xa041408175a884a1) = box17503_8_gram225_run0 :=
  box17503_8_gram225_run0_eq

private def box17503_8_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram225_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram225_left : Option (Grid 11) := box17503_8_gram225_leftRows.map Grid.ofRows
private theorem box17503_8_gram225_left_eq : splitChild? row17503Orientation.signs box17503_8_gram225_run0 0 0 1 8 (124662301298082) false = box17503_8_gram225_left := by decide +kernel

private def box17503_8_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram225_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram225_right : Option (Grid 11) := box17503_8_gram225_rightRows.map Grid.ofRows
private theorem box17503_8_gram225_right_eq : splitChild? row17503Orientation.signs box17503_8_gram225_run0 0 0 1 8 (124662301298082) true = box17503_8_gram225_right := by decide +kernel

private def box17503_8_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram225_left.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285918450a275a182a19781a2518731703184a0a980215051a850a85187a08791847183708387a151a087a350a284a1a381a081408187318031))).map Grid.toRows)
private def box17503_8_gram226_run0 : Option (Grid 11) := box17503_8_gram226_run0Rows.map Grid.ofRows
private theorem box17503_8_gram226_run0_eq : (box17503_8_gram225_left.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285918450a275a182a19781a2518731703184a0a980215051a850a85187a08791847183708387a151a087a350a284a1a381a081408187318031)) = box17503_8_gram226_run0 := by decide +kernel

private def box17503_8_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram226_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285918450a275a182a19781a2518731703184a0a980215051a850a85187a08791847183708387a151a0))).map Grid.toRows)
private def box17503_8_gram226_run8 : Option (Grid 11) := box17503_8_gram226_run8Rows.map Grid.ofRows
private theorem box17503_8_gram226_run8_eq : (box17503_8_gram226_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285918450a275a182a19781a2518731703184a0a980215051a850a85187a08791847183708387a151a0)) = box17503_8_gram226_run8 := by decide +kernel

private def box17503_8_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram226_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285918450a275a182a19781a2518731703184a0a980215051a8))).map Grid.toRows)
private def box17503_8_gram226_run16 : Option (Grid 11) := box17503_8_gram226_run16Rows.map Grid.ofRows
private theorem box17503_8_gram226_run16_eq : (box17503_8_gram226_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285918450a275a182a19781a2518731703184a0a980215051a8)) = box17503_8_gram226_run16 := by decide +kernel

private def box17503_8_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram226_run16.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285918450a275a182a1))).map Grid.toRows)
private def box17503_8_gram226_run24 : Option (Grid 11) := box17503_8_gram226_run24Rows.map Grid.ofRows
private theorem box17503_8_gram226_run24_eq : (box17503_8_gram226_run16.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285918450a275a182a1)) = box17503_8_gram226_run24 := by decide +kernel

private def box17503_8_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram226_run24.bind (run row17503Orientation.signs 4 0x521021a950a85187))).map Grid.toRows)
private def box17503_8_gram226_run32 : Option (Grid 11) := box17503_8_gram226_run32Rows.map Grid.ofRows
private theorem box17503_8_gram226_run32_eq : (box17503_8_gram226_run24.bind (run row17503Orientation.signs 4 0x521021a950a85187)) = box17503_8_gram226_run32 := by decide +kernel

private theorem box17503_8_gram226_run : box17503_8_gram225_left.bind (run row17503Orientation.signs 36 0x521021a950a85187a0879276a2857285918450a275a182a19781a2518731703184a0a980215051a850a85187a08791847183708387a151a087a350a284a1a381a081408187318031) = box17503_8_gram226_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x521021a950a85187a0879276a2857285918450a275a182a19781a2518731703184a0a980215051a850a85187a08791847183708387a151a087a350a284a1a381a081408187318031 box17503_8_gram226_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x521021a950a85187a0879276a2857285918450a275a182a19781a2518731703184a0a980215051a850a85187a08791847183708387a151a0 box17503_8_gram226_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x521021a950a85187a0879276a2857285918450a275a182a19781a2518731703184a0a980215051a8 box17503_8_gram226_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x521021a950a85187a0879276a2857285918450a275a182a1 box17503_8_gram226_run24_eq (box17503_8_gram226_run32_eq))))

def box17503_8_gram226 : Tree 11 := .close 36 0x521021a950a85187a0879276a2857285918450a275a182a19781a2518731703184a0a980215051a850a85187a08791847183708387a151a087a350a284a1a381a081408187318031
private theorem box17503_8_gram226_checked : box17503_8_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram225_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram226_run (by decide +kernel)

private def box17503_8_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram225_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031))).map Grid.toRows)
private def box17503_8_gram227_run0 : Option (Grid 11) := box17503_8_gram227_run0Rows.map Grid.ofRows
private theorem box17503_8_gram227_run0_eq : (box17503_8_gram225_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031)) = box17503_8_gram227_run0 := by decide +kernel

private theorem box17503_8_gram227_run : box17503_8_gram225_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031) = box17503_8_gram227_run0 :=
  box17503_8_gram227_run0_eq

private def box17503_8_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram227_run0 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram227_left : Option (Grid 11) := box17503_8_gram227_leftRows.map Grid.ofRows
private theorem box17503_8_gram227_left_eq : splitChild? row17503Orientation.signs box17503_8_gram227_run0 0 0 1 10 (84480884863232) false = box17503_8_gram227_left := by decide +kernel

private def box17503_8_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram227_run0 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram227_right : Option (Grid 11) := box17503_8_gram227_rightRows.map Grid.ofRows
private theorem box17503_8_gram227_right_eq : splitChild? row17503Orientation.signs box17503_8_gram227_run0 0 0 1 10 (84480884863232) true = box17503_8_gram227_right := by decide +kernel

private def box17503_8_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram227_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184978184a082a0a980a08787a175a14081a25151a870a887a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram228_run0 : Option (Grid 11) := box17503_8_gram228_run0Rows.map Grid.ofRows
private theorem box17503_8_gram228_run0_eq : (box17503_8_gram227_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184978184a082a0a980a08787a175a14081a25151a870a887a384a1a381a081)) = box17503_8_gram228_run0 := by decide +kernel

private def box17503_8_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram228_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184978184a082a0a980a08787a175a1))).map Grid.toRows)
private def box17503_8_gram228_run8 : Option (Grid 11) := box17503_8_gram228_run8Rows.map Grid.ofRows
private theorem box17503_8_gram228_run8_eq : (box17503_8_gram228_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184978184a082a0a980a08787a175a1)) = box17503_8_gram228_run8 := by decide +kernel

private def box17503_8_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram228_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285))).map Grid.toRows)
private def box17503_8_gram228_run16 : Option (Grid 11) := box17503_8_gram228_run16Rows.map Grid.ofRows
private theorem box17503_8_gram228_run16_eq : (box17503_8_gram228_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285)) = box17503_8_gram228_run16 := by decide +kernel

private theorem box17503_8_gram228_run : box17503_8_gram227_left.bind (run row17503Orientation.signs 21 0xa21021a99276a28572859184978184a082a0a980a08787a175a14081a25151a870a887a384a1a381a081) = box17503_8_gram228_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a28572859184978184a082a0a980a08787a175a14081a25151a870a887a384a1a381a081 box17503_8_gram228_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a28572859184978184a082a0a980a08787a175a1 box17503_8_gram228_run8_eq (box17503_8_gram228_run16_eq))

def box17503_8_gram228 : Tree 11 := .close 21 0xa21021a99276a28572859184978184a082a0a980a08787a175a14081a25151a870a887a384a1a381a081
private theorem box17503_8_gram228_checked : box17503_8_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram227_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram228_run (by decide +kernel)

private def box17503_8_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram227_right.bind (run row17503Orientation.signs 8 0xa42142a021a021a942989276a285728575a192a1978182a021a05187a285918475a184a082a04081a25184a05187a087708387a175a1a981408151a8918487a384a1a081a371))).map Grid.toRows)
private def box17503_8_gram229_run0 : Option (Grid 11) := box17503_8_gram229_run0Rows.map Grid.ofRows
private theorem box17503_8_gram229_run0_eq : (box17503_8_gram227_right.bind (run row17503Orientation.signs 8 0xa42142a021a021a942989276a285728575a192a1978182a021a05187a285918475a184a082a04081a25184a05187a087708387a175a1a981408151a8918487a384a1a081a371)) = box17503_8_gram229_run0 := by decide +kernel

private def box17503_8_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram229_run0.bind (run row17503Orientation.signs 8 0xa42142a021a021a942989276a285728575a192a1978182a021a05187a285918475a184a082a04081a25184a05187a087708387a175a1))).map Grid.toRows)
private def box17503_8_gram229_run8 : Option (Grid 11) := box17503_8_gram229_run8Rows.map Grid.ofRows
private theorem box17503_8_gram229_run8_eq : (box17503_8_gram229_run0.bind (run row17503Orientation.signs 8 0xa42142a021a021a942989276a285728575a192a1978182a021a05187a285918475a184a082a04081a25184a05187a087708387a175a1)) = box17503_8_gram229_run8 := by decide +kernel

private def box17503_8_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram229_run8.bind (run row17503Orientation.signs 8 0xa42142a021a021a942989276a285728575a192a1978182a021a05187a285918475a184a082a0))).map Grid.toRows)
private def box17503_8_gram229_run16 : Option (Grid 11) := box17503_8_gram229_run16Rows.map Grid.ofRows
private theorem box17503_8_gram229_run16_eq : (box17503_8_gram229_run8.bind (run row17503Orientation.signs 8 0xa42142a021a021a942989276a285728575a192a1978182a021a05187a285918475a184a082a0)) = box17503_8_gram229_run16 := by decide +kernel

private def box17503_8_gram229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram229_run16.bind (run row17503Orientation.signs 8 0xa42142a021a021a942989276a285728575a192a19781))).map Grid.toRows)
private def box17503_8_gram229_run24 : Option (Grid 11) := box17503_8_gram229_run24Rows.map Grid.ofRows
private theorem box17503_8_gram229_run24_eq : (box17503_8_gram229_run16.bind (run row17503Orientation.signs 8 0xa42142a021a021a942989276a285728575a192a19781)) = box17503_8_gram229_run24 := by decide +kernel

private def box17503_8_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram229_run24.bind (run row17503Orientation.signs 3 0xa42142a021a0))).map Grid.toRows)
private def box17503_8_gram229_run32 : Option (Grid 11) := box17503_8_gram229_run32Rows.map Grid.ofRows
private theorem box17503_8_gram229_run32_eq : (box17503_8_gram229_run24.bind (run row17503Orientation.signs 3 0xa42142a021a0)) = box17503_8_gram229_run32 := by decide +kernel

private theorem box17503_8_gram229_run : box17503_8_gram227_right.bind (run row17503Orientation.signs 35 0xa42142a021a021a942989276a285728575a192a1978182a021a05187a285918475a184a082a04081a25184a05187a087708387a175a1a981408151a8918487a384a1a081a371) = box17503_8_gram229_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa42142a021a021a942989276a285728575a192a1978182a021a05187a285918475a184a082a04081a25184a05187a087708387a175a1a981408151a8918487a384a1a081a371 box17503_8_gram229_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa42142a021a021a942989276a285728575a192a1978182a021a05187a285918475a184a082a04081a25184a05187a087708387a175a1 box17503_8_gram229_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa42142a021a021a942989276a285728575a192a1978182a021a05187a285918475a184a082a0 box17503_8_gram229_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa42142a021a021a942989276a285728575a192a19781 box17503_8_gram229_run24_eq (box17503_8_gram229_run32_eq))))

def box17503_8_gram229 : Tree 11 := .close 35 0xa42142a021a021a942989276a285728575a192a1978182a021a05187a285918475a184a082a04081a25184a05187a087708387a175a1a981408151a8918487a384a1a081a371
private theorem box17503_8_gram229_checked : box17503_8_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram227_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram229_run (by decide +kernel)

def box17503_8_gram227 : Tree 11 := .split 4 0x518353a8a3818031 1 10 (84480884863232) box17503_8_gram228 box17503_8_gram229
private theorem box17503_8_gram227_checked : box17503_8_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram225_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram227_run box17503_8_gram227_left_eq box17503_8_gram227_right_eq box17503_8_gram228_checked box17503_8_gram229_checked

def box17503_8_gram225 : Tree 11 := .split 4 0xa041408175a884a1 1 8 (124662301298082) box17503_8_gram226 box17503_8_gram227
private theorem box17503_8_gram225_checked : box17503_8_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram211_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram225_run box17503_8_gram225_left_eq box17503_8_gram225_right_eq box17503_8_gram226_checked box17503_8_gram227_checked

def box17503_8_gram211 : Tree 11 := .split 1 0xa371 8 10 (-122349429750259) box17503_8_gram212 box17503_8_gram225
private theorem box17503_8_gram211_checked : box17503_8_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram201_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram211_run box17503_8_gram211_left_eq box17503_8_gram211_right_eq box17503_8_gram212_checked box17503_8_gram225_checked

def box17503_8_gram201 : Tree 11 := .split 0 0x0 1 10 (71858036567557) box17503_8_gram202 box17503_8_gram211
theorem box17503_8_gram201_checked : box17503_8_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram200_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram201_run box17503_8_gram201_left_eq box17503_8_gram201_right_eq box17503_8_gram202_checked box17503_8_gram211_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
