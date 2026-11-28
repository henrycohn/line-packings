module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram2_right.bind (run row30328Orientation.signs 4 0x876565b775a665a7))).map Grid.toRows)
private def box30328_27_gram124_run0 : Option (Grid 12) := box30328_27_gram124_run0Rows.map Grid.ofRows
private theorem box30328_27_gram124_run0_eq : (box30328_27_gram2_right.bind (run row30328Orientation.signs 4 0x876565b775a665a7)) = box30328_27_gram124_run0 := by decide +kernel

private theorem box30328_27_gram124_run : box30328_27_gram2_right.bind (run row30328Orientation.signs 4 0x876565b775a665a7) = box30328_27_gram124_run0 :=
  box30328_27_gram124_run0_eq

private def box30328_27_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram124_run0 0 0 0 5 (73412560012546) false).map Grid.toRows)
private def box30328_27_gram124_left : Option (Grid 12) := box30328_27_gram124_leftRows.map Grid.ofRows
private theorem box30328_27_gram124_left_eq : splitChild? row30328Orientation.signs box30328_27_gram124_run0 0 0 0 5 (73412560012546) false = box30328_27_gram124_left := by decide +kernel

private def box30328_27_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram124_run0 0 0 0 5 (73412560012546) true).map Grid.toRows)
private def box30328_27_gram124_right : Option (Grid 12) := box30328_27_gram124_rightRows.map Grid.ofRows
private theorem box30328_27_gram124_right_eq : splitChild? row30328Orientation.signs box30328_27_gram124_run0 0 0 0 5 (73412560012546) true = box30328_27_gram124_right := by decide +kernel

private def box30328_27_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram124_left.bind (run row30328Orientation.signs 13 0x65b0657065206075605250212150652060756052b05150212150))).map Grid.toRows)
private def box30328_27_gram125_run0 : Option (Grid 12) := box30328_27_gram125_run0Rows.map Grid.ofRows
private theorem box30328_27_gram125_run0_eq : (box30328_27_gram124_left.bind (run row30328Orientation.signs 13 0x65b0657065206075605250212150652060756052b05150212150)) = box30328_27_gram125_run0 := by decide +kernel

private theorem box30328_27_gram125_run : box30328_27_gram124_left.bind (run row30328Orientation.signs 13 0x65b0657065206075605250212150652060756052b05150212150) = box30328_27_gram125_run0 :=
  box30328_27_gram125_run0_eq

def box30328_27_gram125 : Tree 12 := .close 13 0x65b0657065206075605250212150652060756052b05150212150
private theorem box30328_27_gram125_checked : box30328_27_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram124_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram125_run (by decide +kernel)

private def box30328_27_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram124_right.bind (run row30328Orientation.signs 2 0x60756052))).map Grid.toRows)
private def box30328_27_gram126_run0 : Option (Grid 12) := box30328_27_gram126_run0Rows.map Grid.ofRows
private theorem box30328_27_gram126_run0_eq : (box30328_27_gram124_right.bind (run row30328Orientation.signs 2 0x60756052)) = box30328_27_gram126_run0 := by decide +kernel

private theorem box30328_27_gram126_run : box30328_27_gram124_right.bind (run row30328Orientation.signs 2 0x60756052) = box30328_27_gram126_run0 :=
  box30328_27_gram126_run0_eq

private def box30328_27_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram126_run0 0 0 0 7 (73412560012546) false).map Grid.toRows)
private def box30328_27_gram126_left : Option (Grid 12) := box30328_27_gram126_leftRows.map Grid.ofRows
private theorem box30328_27_gram126_left_eq : splitChild? row30328Orientation.signs box30328_27_gram126_run0 0 0 0 7 (73412560012546) false = box30328_27_gram126_left := by decide +kernel

private def box30328_27_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram126_run0 0 0 0 7 (73412560012546) true).map Grid.toRows)
private def box30328_27_gram126_right : Option (Grid 12) := box30328_27_gram126_rightRows.map Grid.ofRows
private theorem box30328_27_gram126_right_eq : splitChild? row30328Orientation.signs box30328_27_gram126_run0 0 0 0 7 (73412560012546) true = box30328_27_gram126_right := by decide +kernel

private def box30328_27_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram126_left.bind (run row30328Orientation.signs 2 0x60526570))).map Grid.toRows)
private def box30328_27_gram127_run0 : Option (Grid 12) := box30328_27_gram127_run0Rows.map Grid.ofRows
private theorem box30328_27_gram127_run0_eq : (box30328_27_gram126_left.bind (run row30328Orientation.signs 2 0x60526570)) = box30328_27_gram127_run0 := by decide +kernel

private theorem box30328_27_gram127_run : box30328_27_gram126_left.bind (run row30328Orientation.signs 2 0x60526570) = box30328_27_gram127_run0 :=
  box30328_27_gram127_run0_eq

def box30328_27_gram127 : Tree 12 := .close 2 0x60526570
private theorem box30328_27_gram127_checked : box30328_27_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram126_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram127_run (by decide +kernel)

private def box30328_27_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram126_right.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_27_gram128_run0 : Option (Grid 12) := box30328_27_gram128_run0Rows.map Grid.ofRows
private theorem box30328_27_gram128_run0_eq : (box30328_27_gram126_right.bind (run row30328Orientation.signs 1 0x8073)) = box30328_27_gram128_run0 := by decide +kernel

private theorem box30328_27_gram128_run : box30328_27_gram126_right.bind (run row30328Orientation.signs 1 0x8073) = box30328_27_gram128_run0 :=
  box30328_27_gram128_run0_eq

private def box30328_27_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram128_run0 0 0 5 7 (-90521301504966) false).map Grid.toRows)
private def box30328_27_gram128_left : Option (Grid 12) := box30328_27_gram128_leftRows.map Grid.ofRows
private theorem box30328_27_gram128_left_eq : splitChild? row30328Orientation.signs box30328_27_gram128_run0 0 0 5 7 (-90521301504966) false = box30328_27_gram128_left := by decide +kernel

private def box30328_27_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram128_run0 0 0 5 7 (-90521301504966) true).map Grid.toRows)
private def box30328_27_gram128_right : Option (Grid 12) := box30328_27_gram128_rightRows.map Grid.ofRows
private theorem box30328_27_gram128_right_eq : splitChild? row30328Orientation.signs box30328_27_gram128_run0 0 0 5 7 (-90521301504966) true = box30328_27_gram128_right := by decide +kernel

private def box30328_27_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram128_left.bind (run row30328Orientation.signs 11 0x6570765065206075607272b565b7b2a672a6a6b5ba75))).map Grid.toRows)
private def box30328_27_gram129_run0 : Option (Grid 12) := box30328_27_gram129_run0Rows.map Grid.ofRows
private theorem box30328_27_gram129_run0_eq : (box30328_27_gram128_left.bind (run row30328Orientation.signs 11 0x6570765065206075607272b565b7b2a672a6a6b5ba75)) = box30328_27_gram129_run0 := by decide +kernel

private theorem box30328_27_gram129_run : box30328_27_gram128_left.bind (run row30328Orientation.signs 11 0x6570765065206075607272b565b7b2a672a6a6b5ba75) = box30328_27_gram129_run0 :=
  box30328_27_gram129_run0_eq

def box30328_27_gram129 : Tree 12 := .close 11 0x6570765065206075607272b565b7b2a672a6a6b5ba75
private theorem box30328_27_gram129_checked : box30328_27_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram128_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram129_run (by decide +kernel)

private def box30328_27_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram128_right.bind (run row30328Orientation.signs 3 0x807580738750))).map Grid.toRows)
private def box30328_27_gram130_run0 : Option (Grid 12) := box30328_27_gram130_run0Rows.map Grid.ofRows
private theorem box30328_27_gram130_run0_eq : (box30328_27_gram128_right.bind (run row30328Orientation.signs 3 0x807580738750)) = box30328_27_gram130_run0 := by decide +kernel

private theorem box30328_27_gram130_run : box30328_27_gram128_right.bind (run row30328Orientation.signs 3 0x807580738750) = box30328_27_gram130_run0 :=
  box30328_27_gram130_run0_eq

def box30328_27_gram130 : Tree 12 := .close 3 0x807580738750
private theorem box30328_27_gram130_checked : box30328_27_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram128_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram130_run (by decide +kernel)

def box30328_27_gram128 : Tree 12 := .split 1 0x8073 5 7 (-90521301504966) box30328_27_gram129 box30328_27_gram130
private theorem box30328_27_gram128_checked : box30328_27_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram126_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram128_run box30328_27_gram128_left_eq box30328_27_gram128_right_eq box30328_27_gram129_checked box30328_27_gram130_checked

def box30328_27_gram126 : Tree 12 := .split 2 0x60756052 0 7 (73412560012546) box30328_27_gram127 box30328_27_gram128
private theorem box30328_27_gram126_checked : box30328_27_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram124_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram126_run box30328_27_gram126_left_eq box30328_27_gram126_right_eq box30328_27_gram127_checked box30328_27_gram128_checked

def box30328_27_gram124 : Tree 12 := .split 4 0x876565b775a665a7 0 5 (73412560012546) box30328_27_gram125 box30328_27_gram126
theorem box30328_27_gram124_checked : box30328_27_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram124_run box30328_27_gram124_left_eq box30328_27_gram124_right_eq box30328_27_gram125_checked box30328_27_gram126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
