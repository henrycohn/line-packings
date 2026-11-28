module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box09.Bounds

/-! # Gram checks for row 27516 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_9_gram20_run : box27516_9_gram0_right.bind (run row27516Orientation.signs 0 0x0) = box27516_9_gram0_right :=
  run_from_zero row27516Orientation.signs 0 box27516_9_gram0_right

private def box27516_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram0_right 0 0 1 9 (129475738619135) false).map Grid.toRows)
private def box27516_9_gram20_left : Option (Grid 12) := box27516_9_gram20_leftRows.map Grid.ofRows
private theorem box27516_9_gram20_left_eq : splitChild? row27516Orientation.signs box27516_9_gram0_right 0 0 1 9 (129475738619135) false = box27516_9_gram20_left := by decide +kernel

private def box27516_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram0_right 0 0 1 9 (129475738619135) true).map Grid.toRows)
private def box27516_9_gram20_right : Option (Grid 12) := box27516_9_gram20_rightRows.map Grid.ofRows
private theorem box27516_9_gram20_right_eq : splitChild? row27516Orientation.signs box27516_9_gram0_right 0 0 1 9 (129475738619135) true = box27516_9_gram20_right := by decide +kernel

private def box27516_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram20_left.bind (run row27516Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27516_9_gram21_run0 : Option (Grid 12) := box27516_9_gram21_run0Rows.map Grid.ofRows
private theorem box27516_9_gram21_run0_eq : (box27516_9_gram20_left.bind (run row27516Orientation.signs 1 0x7194)) = box27516_9_gram21_run0 := by decide +kernel

private theorem box27516_9_gram21_run : box27516_9_gram20_left.bind (run row27516Orientation.signs 1 0x7194) = box27516_9_gram21_run0 :=
  box27516_9_gram21_run0_eq

private def box27516_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram21_run0 0 0 5 9 (-63878512931875) false).map Grid.toRows)
private def box27516_9_gram21_left : Option (Grid 12) := box27516_9_gram21_leftRows.map Grid.ofRows
private theorem box27516_9_gram21_left_eq : splitChild? row27516Orientation.signs box27516_9_gram21_run0 0 0 5 9 (-63878512931875) false = box27516_9_gram21_left := by decide +kernel

private def box27516_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram21_run0 0 0 5 9 (-63878512931875) true).map Grid.toRows)
private def box27516_9_gram21_right : Option (Grid 12) := box27516_9_gram21_rightRows.map Grid.ofRows
private theorem box27516_9_gram21_right_eq : splitChild? row27516Orientation.signs box27516_9_gram21_run0 0 0 5 9 (-63878512931875) true = box27516_9_gram21_right := by decide +kernel

private theorem box27516_9_gram22_run : box27516_9_gram21_left.bind (run row27516Orientation.signs 0 0x0) = box27516_9_gram21_left :=
  run_from_zero row27516Orientation.signs 0 box27516_9_gram21_left

private def box27516_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram21_left 0 0 1 9 (90999953987706) false).map Grid.toRows)
private def box27516_9_gram22_left : Option (Grid 12) := box27516_9_gram22_leftRows.map Grid.ofRows
private theorem box27516_9_gram22_left_eq : splitChild? row27516Orientation.signs box27516_9_gram21_left 0 0 1 9 (90999953987706) false = box27516_9_gram22_left := by decide +kernel

private def box27516_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram21_left 0 0 1 9 (90999953987706) true).map Grid.toRows)
private def box27516_9_gram22_right : Option (Grid 12) := box27516_9_gram22_rightRows.map Grid.ofRows
private theorem box27516_9_gram22_right_eq : splitChild? row27516Orientation.signs box27516_9_gram21_left 0 0 1 9 (90999953987706) true = box27516_9_gram22_right := by decide +kernel

private def box27516_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram22_left.bind (run row27516Orientation.signs 12 0x70628193769165b963947194609491848493439196419041))).map Grid.toRows)
private def box27516_9_gram23_run0 : Option (Grid 12) := box27516_9_gram23_run0Rows.map Grid.ofRows
private theorem box27516_9_gram23_run0_eq : (box27516_9_gram22_left.bind (run row27516Orientation.signs 12 0x70628193769165b963947194609491848493439196419041)) = box27516_9_gram23_run0 := by decide +kernel

private theorem box27516_9_gram23_run : box27516_9_gram22_left.bind (run row27516Orientation.signs 12 0x70628193769165b963947194609491848493439196419041) = box27516_9_gram23_run0 :=
  box27516_9_gram23_run0_eq

private def box27516_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram23_run0 0 0 5 9 (-84159065966855) false).map Grid.toRows)
private def box27516_9_gram23_left : Option (Grid 12) := box27516_9_gram23_leftRows.map Grid.ofRows
private theorem box27516_9_gram23_left_eq : splitChild? row27516Orientation.signs box27516_9_gram23_run0 0 0 5 9 (-84159065966855) false = box27516_9_gram23_left := by decide +kernel

private def box27516_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram23_run0 0 0 5 9 (-84159065966855) true).map Grid.toRows)
private def box27516_9_gram23_right : Option (Grid 12) := box27516_9_gram23_rightRows.map Grid.ofRows
private theorem box27516_9_gram23_right_eq : splitChild? row27516Orientation.signs box27516_9_gram23_run0 0 0 5 9 (-84159065966855) true = box27516_9_gram23_right := by decide +kernel

private def box27516_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram23_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_9_gram24_run0 : Option (Grid 12) := box27516_9_gram24_run0Rows.map Grid.ofRows
private theorem box27516_9_gram24_run0_eq : (box27516_9_gram23_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_9_gram24_run0 := by decide +kernel

private theorem box27516_9_gram24_run : box27516_9_gram23_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_9_gram24_run0 :=
  box27516_9_gram24_run0_eq

private def box27516_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram24_run0 0 0 1 9 (72340381252772) false).map Grid.toRows)
private def box27516_9_gram24_left : Option (Grid 12) := box27516_9_gram24_leftRows.map Grid.ofRows
private theorem box27516_9_gram24_left_eq : splitChild? row27516Orientation.signs box27516_9_gram24_run0 0 0 1 9 (72340381252772) false = box27516_9_gram24_left := by decide +kernel

private def box27516_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram24_run0 0 0 1 9 (72340381252772) true).map Grid.toRows)
private def box27516_9_gram24_right : Option (Grid 12) := box27516_9_gram24_rightRows.map Grid.ofRows
private theorem box27516_9_gram24_right_eq : splitChild? row27516Orientation.signs box27516_9_gram24_run0 0 0 1 9 (72340381252772) true = box27516_9_gram24_right := by decide +kernel

private def box27516_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram24_left.bind (run row27516Orientation.signs 29 0x9064607276917190965097407620612070a8a095a98571946094918465b385938093a083859184915391a0918091509140918741964190417190))).map Grid.toRows)
private def box27516_9_gram25_run0 : Option (Grid 12) := box27516_9_gram25_run0Rows.map Grid.ofRows
private theorem box27516_9_gram25_run0_eq : (box27516_9_gram24_left.bind (run row27516Orientation.signs 29 0x9064607276917190965097407620612070a8a095a98571946094918465b385938093a083859184915391a0918091509140918741964190417190)) = box27516_9_gram25_run0 := by decide +kernel

private theorem box27516_9_gram25_run : box27516_9_gram24_left.bind (run row27516Orientation.signs 29 0x9064607276917190965097407620612070a8a095a98571946094918465b385938093a083859184915391a0918091509140918741964190417190) = box27516_9_gram25_run0 :=
  box27516_9_gram25_run0_eq

def box27516_9_gram25 : Tree 12 := .close 29 0x9064607276917190965097407620612070a8a095a98571946094918465b385938093a083859184915391a0918091509140918741964190417190
private theorem box27516_9_gram25_checked : box27516_9_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram25_run (by decide +kernel)

private def box27516_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram24_right.bind (run row27516Orientation.signs 10 0x60949641617476918491809171908193a0839031))).map Grid.toRows)
private def box27516_9_gram26_run0 : Option (Grid 12) := box27516_9_gram26_run0Rows.map Grid.ofRows
private theorem box27516_9_gram26_run0_eq : (box27516_9_gram24_right.bind (run row27516Orientation.signs 10 0x60949641617476918491809171908193a0839031)) = box27516_9_gram26_run0 := by decide +kernel

private theorem box27516_9_gram26_run : box27516_9_gram24_right.bind (run row27516Orientation.signs 10 0x60949641617476918491809171908193a0839031) = box27516_9_gram26_run0 :=
  box27516_9_gram26_run0_eq

private def box27516_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram26_run0 0 0 5 9 (-94299342484345) false).map Grid.toRows)
private def box27516_9_gram26_left : Option (Grid 12) := box27516_9_gram26_leftRows.map Grid.ofRows
private theorem box27516_9_gram26_left_eq : splitChild? row27516Orientation.signs box27516_9_gram26_run0 0 0 5 9 (-94299342484345) false = box27516_9_gram26_left := by decide +kernel

private def box27516_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram26_run0 0 0 5 9 (-94299342484345) true).map Grid.toRows)
private def box27516_9_gram26_right : Option (Grid 12) := box27516_9_gram26_rightRows.map Grid.ofRows
private theorem box27516_9_gram26_right_eq : splitChild? row27516Orientation.signs box27516_9_gram26_run0 0 0 5 9 (-94299342484345) true = box27516_9_gram26_right := by decide +kernel

private def box27516_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram26_left.bind (run row27516Orientation.signs 12 0x706276916094617496417190617470627691719085937062))).map Grid.toRows)
private def box27516_9_gram27_run0 : Option (Grid 12) := box27516_9_gram27_run0Rows.map Grid.ofRows
private theorem box27516_9_gram27_run0_eq : (box27516_9_gram26_left.bind (run row27516Orientation.signs 12 0x706276916094617496417190617470627691719085937062)) = box27516_9_gram27_run0 := by decide +kernel

private theorem box27516_9_gram27_run : box27516_9_gram26_left.bind (run row27516Orientation.signs 12 0x706276916094617496417190617470627691719085937062) = box27516_9_gram27_run0 :=
  box27516_9_gram27_run0_eq

private def box27516_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram27_run0 0 0 1 9 (81670167620239) false).map Grid.toRows)
private def box27516_9_gram27_left : Option (Grid 12) := box27516_9_gram27_leftRows.map Grid.ofRows
private theorem box27516_9_gram27_left_eq : splitChild? row27516Orientation.signs box27516_9_gram27_run0 0 0 1 9 (81670167620239) false = box27516_9_gram27_left := by decide +kernel

private def box27516_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram27_run0 0 0 1 9 (81670167620239) true).map Grid.toRows)
private def box27516_9_gram27_right : Option (Grid 12) := box27516_9_gram27_rightRows.map Grid.ofRows
private theorem box27516_9_gram27_right_eq : splitChild? row27516Orientation.signs box27516_9_gram27_run0 0 0 1 9 (81670167620239) true = box27516_9_gram27_right := by decide +kernel

private def box27516_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram27_left.bind (run row27516Orientation.signs 7 0x80a7a097a095a985859150918741))).map Grid.toRows)
private def box27516_9_gram28_run0 : Option (Grid 12) := box27516_9_gram28_run0Rows.map Grid.ofRows
private theorem box27516_9_gram28_run0_eq : (box27516_9_gram27_left.bind (run row27516Orientation.signs 7 0x80a7a097a095a985859150918741)) = box27516_9_gram28_run0 := by decide +kernel

private theorem box27516_9_gram28_run : box27516_9_gram27_left.bind (run row27516Orientation.signs 7 0x80a7a097a095a985859150918741) = box27516_9_gram28_run0 :=
  box27516_9_gram28_run0_eq

def box27516_9_gram28 : Tree 12 := .close 7 0x80a7a097a095a985859150918741
private theorem box27516_9_gram28_checked : box27516_9_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram28_run (by decide +kernel)

private def box27516_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram27_right.bind (run row27516Orientation.signs 32 0x507475b3b763b7537653706276915491509173415031403175907190b7a875a8ba95b895b3956394609465b3859354937062769185915391439140918741964190317190))).map Grid.toRows)
private def box27516_9_gram29_run0 : Option (Grid 12) := box27516_9_gram29_run0Rows.map Grid.ofRows
private theorem box27516_9_gram29_run0_eq : (box27516_9_gram27_right.bind (run row27516Orientation.signs 32 0x507475b3b763b7537653706276915491509173415031403175907190b7a875a8ba95b895b3956394609465b3859354937062769185915391439140918741964190317190)) = box27516_9_gram29_run0 := by decide +kernel

private def box27516_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram29_run0.bind (run row27516Orientation.signs 2 0x507475b3))).map Grid.toRows)
private def box27516_9_gram29_run32 : Option (Grid 12) := box27516_9_gram29_run32Rows.map Grid.ofRows
private theorem box27516_9_gram29_run32_eq : (box27516_9_gram29_run0.bind (run row27516Orientation.signs 2 0x507475b3)) = box27516_9_gram29_run32 := by decide +kernel

private theorem box27516_9_gram29_run : box27516_9_gram27_right.bind (run row27516Orientation.signs 34 0x507475b3b763b7537653706276915491509173415031403175907190b7a875a8ba95b895b3956394609465b3859354937062769185915391439140918741964190317190) = box27516_9_gram29_run32 :=
  run_from_eq row27516Orientation.signs 32 2 0x507475b3b763b7537653706276915491509173415031403175907190b7a875a8ba95b895b3956394609465b3859354937062769185915391439140918741964190317190 box27516_9_gram29_run0_eq (box27516_9_gram29_run32_eq)

def box27516_9_gram29 : Tree 12 := .close 34 0x507475b3b763b7537653706276915491509173415031403175907190b7a875a8ba95b895b3956394609465b3859354937062769185915391439140918741964190317190
private theorem box27516_9_gram29_checked : box27516_9_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram29_run (by decide +kernel)

def box27516_9_gram27 : Tree 12 := .split 12 0x706276916094617496417190617470627691719085937062 1 9 (81670167620239) box27516_9_gram28 box27516_9_gram29
private theorem box27516_9_gram27_checked : box27516_9_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram27_run box27516_9_gram27_left_eq box27516_9_gram27_right_eq box27516_9_gram28_checked box27516_9_gram29_checked

private def box27516_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram26_right.bind (run row27516Orientation.signs 10 0x70a8a097a095a985859370628591539150918741))).map Grid.toRows)
private def box27516_9_gram30_run0 : Option (Grid 12) := box27516_9_gram30_run0Rows.map Grid.ofRows
private theorem box27516_9_gram30_run0_eq : (box27516_9_gram26_right.bind (run row27516Orientation.signs 10 0x70a8a097a095a985859370628591539150918741)) = box27516_9_gram30_run0 := by decide +kernel

private theorem box27516_9_gram30_run : box27516_9_gram26_right.bind (run row27516Orientation.signs 10 0x70a8a097a095a985859370628591539150918741) = box27516_9_gram30_run0 :=
  box27516_9_gram30_run0_eq

def box27516_9_gram30 : Tree 12 := .close 10 0x70a8a097a095a985859370628591539150918741
private theorem box27516_9_gram30_checked : box27516_9_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram30_run (by decide +kernel)

def box27516_9_gram26 : Tree 12 := .split 10 0x60949641617476918491809171908193a0839031 5 9 (-94299342484345) box27516_9_gram27 box27516_9_gram30
private theorem box27516_9_gram26_checked : box27516_9_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram26_run box27516_9_gram26_left_eq box27516_9_gram26_right_eq box27516_9_gram27_checked box27516_9_gram30_checked

def box27516_9_gram24 : Tree 12 := .split 1 0x8593 1 9 (72340381252772) box27516_9_gram25 box27516_9_gram26
private theorem box27516_9_gram24_checked : box27516_9_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram24_run box27516_9_gram24_left_eq box27516_9_gram24_right_eq box27516_9_gram25_checked box27516_9_gram26_checked

private theorem box27516_9_gram31_run : box27516_9_gram23_right.bind (run row27516Orientation.signs 0 0x0) = box27516_9_gram23_right :=
  run_from_zero row27516Orientation.signs 0 box27516_9_gram23_right

private def box27516_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram23_right 0 0 1 9 (72340381252772) false).map Grid.toRows)
private def box27516_9_gram31_left : Option (Grid 12) := box27516_9_gram31_leftRows.map Grid.ofRows
private theorem box27516_9_gram31_left_eq : splitChild? row27516Orientation.signs box27516_9_gram23_right 0 0 1 9 (72340381252772) false = box27516_9_gram31_left := by decide +kernel

private def box27516_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram23_right 0 0 1 9 (72340381252772) true).map Grid.toRows)
private def box27516_9_gram31_right : Option (Grid 12) := box27516_9_gram31_rightRows.map Grid.ofRows
private theorem box27516_9_gram31_right_eq : splitChild? row27516Orientation.signs box27516_9_gram23_right 0 0 1 9 (72340381252772) true = box27516_9_gram31_right := by decide +kernel

private def box27516_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram31_left.bind (run row27516Orientation.signs 10 0x10b5b195b095b16565b3b0936591509196419041))).map Grid.toRows)
private def box27516_9_gram32_run0 : Option (Grid 12) := box27516_9_gram32_run0Rows.map Grid.ofRows
private theorem box27516_9_gram32_run0_eq : (box27516_9_gram31_left.bind (run row27516Orientation.signs 10 0x10b5b195b095b16565b3b0936591509196419041)) = box27516_9_gram32_run0 := by decide +kernel

private theorem box27516_9_gram32_run : box27516_9_gram31_left.bind (run row27516Orientation.signs 10 0x10b5b195b095b16565b3b0936591509196419041) = box27516_9_gram32_run0 :=
  box27516_9_gram32_run0_eq

def box27516_9_gram32 : Tree 12 := .close 10 0x10b5b195b095b16565b3b0936591509196419041
private theorem box27516_9_gram32_checked : box27516_9_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram32_run (by decide +kernel)

private def box27516_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram31_right.bind (run row27516Orientation.signs 11 0x85a787a587417590719075a885935391509187419031))).map Grid.toRows)
private def box27516_9_gram33_run0 : Option (Grid 12) := box27516_9_gram33_run0Rows.map Grid.ofRows
private theorem box27516_9_gram33_run0_eq : (box27516_9_gram31_right.bind (run row27516Orientation.signs 11 0x85a787a587417590719075a885935391509187419031)) = box27516_9_gram33_run0 := by decide +kernel

private theorem box27516_9_gram33_run : box27516_9_gram31_right.bind (run row27516Orientation.signs 11 0x85a787a587417590719075a885935391509187419031) = box27516_9_gram33_run0 :=
  box27516_9_gram33_run0_eq

def box27516_9_gram33 : Tree 12 := .close 11 0x85a787a587417590719075a885935391509187419031
private theorem box27516_9_gram33_checked : box27516_9_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram33_run (by decide +kernel)

def box27516_9_gram31 : Tree 12 := .split 0 0x0 1 9 (72340381252772) box27516_9_gram32 box27516_9_gram33
private theorem box27516_9_gram31_checked : box27516_9_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram31_run box27516_9_gram31_left_eq box27516_9_gram31_right_eq box27516_9_gram32_checked box27516_9_gram33_checked

def box27516_9_gram23 : Tree 12 := .split 12 0x70628193769165b963947194609491848493439196419041 5 9 (-84159065966855) box27516_9_gram24 box27516_9_gram31
private theorem box27516_9_gram23_checked : box27516_9_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram23_run box27516_9_gram23_left_eq box27516_9_gram23_right_eq box27516_9_gram24_checked box27516_9_gram31_checked

private def box27516_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram22_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_9_gram34_run0 : Option (Grid 12) := box27516_9_gram34_run0Rows.map Grid.ofRows
private theorem box27516_9_gram34_run0_eq : (box27516_9_gram22_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_9_gram34_run0 := by decide +kernel

private theorem box27516_9_gram34_run : box27516_9_gram22_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_9_gram34_run0 :=
  box27516_9_gram34_run0_eq

private def box27516_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram34_run0 0 0 5 9 (-84159065966855) false).map Grid.toRows)
private def box27516_9_gram34_left : Option (Grid 12) := box27516_9_gram34_leftRows.map Grid.ofRows
private theorem box27516_9_gram34_left_eq : splitChild? row27516Orientation.signs box27516_9_gram34_run0 0 0 5 9 (-84159065966855) false = box27516_9_gram34_left := by decide +kernel

private def box27516_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram34_run0 0 0 5 9 (-84159065966855) true).map Grid.toRows)
private def box27516_9_gram34_right : Option (Grid 12) := box27516_9_gram34_rightRows.map Grid.ofRows
private theorem box27516_9_gram34_right_eq : splitChild? row27516Orientation.signs box27516_9_gram34_run0 0 0 5 9 (-84159065966855) true = box27516_9_gram34_right := by decide +kernel

private theorem box27516_9_gram35_run : box27516_9_gram34_left.bind (run row27516Orientation.signs 0 0x0) = box27516_9_gram34_left :=
  run_from_zero row27516Orientation.signs 0 box27516_9_gram34_left

private def box27516_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram34_left 0 0 1 9 (110237846303420) false).map Grid.toRows)
private def box27516_9_gram35_left : Option (Grid 12) := box27516_9_gram35_leftRows.map Grid.ofRows
private theorem box27516_9_gram35_left_eq : splitChild? row27516Orientation.signs box27516_9_gram34_left 0 0 1 9 (110237846303420) false = box27516_9_gram35_left := by decide +kernel

private def box27516_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram34_left 0 0 1 9 (110237846303420) true).map Grid.toRows)
private def box27516_9_gram35_right : Option (Grid 12) := box27516_9_gram35_rightRows.map Grid.ofRows
private theorem box27516_9_gram35_right_eq : splitChild? row27516Orientation.signs box27516_9_gram34_left 0 0 1 9 (110237846303420) true = box27516_9_gram35_right := by decide +kernel

private def box27516_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram35_left.bind (run row27516Orientation.signs 7 0x6094874140317194819343919031))).map Grid.toRows)
private def box27516_9_gram36_run0 : Option (Grid 12) := box27516_9_gram36_run0Rows.map Grid.ofRows
private theorem box27516_9_gram36_run0_eq : (box27516_9_gram35_left.bind (run row27516Orientation.signs 7 0x6094874140317194819343919031)) = box27516_9_gram36_run0 := by decide +kernel

private theorem box27516_9_gram36_run : box27516_9_gram35_left.bind (run row27516Orientation.signs 7 0x6094874140317194819343919031) = box27516_9_gram36_run0 :=
  box27516_9_gram36_run0_eq

private def box27516_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram36_run0 0 0 5 9 (-94299342484345) false).map Grid.toRows)
private def box27516_9_gram36_left : Option (Grid 12) := box27516_9_gram36_leftRows.map Grid.ofRows
private theorem box27516_9_gram36_left_eq : splitChild? row27516Orientation.signs box27516_9_gram36_run0 0 0 5 9 (-94299342484345) false = box27516_9_gram36_left := by decide +kernel

private def box27516_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram36_run0 0 0 5 9 (-94299342484345) true).map Grid.toRows)
private def box27516_9_gram36_right : Option (Grid 12) := box27516_9_gram36_rightRows.map Grid.ofRows
private theorem box27516_9_gram36_right_eq : splitChild? row27516Orientation.signs box27516_9_gram36_run0 0 0 5 9 (-94299342484345) true = box27516_9_gram36_right := by decide +kernel

private def box27516_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram36_left.bind (run row27516Orientation.signs 1 0xb195))).map Grid.toRows)
private def box27516_9_gram37_run0 : Option (Grid 12) := box27516_9_gram37_run0Rows.map Grid.ofRows
private theorem box27516_9_gram37_run0_eq : (box27516_9_gram36_left.bind (run row27516Orientation.signs 1 0xb195)) = box27516_9_gram37_run0 := by decide +kernel

private theorem box27516_9_gram37_run : box27516_9_gram36_left.bind (run row27516Orientation.signs 1 0xb195) = box27516_9_gram37_run0 :=
  box27516_9_gram37_run0_eq

private def box27516_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram37_run0 0 0 1 9 (100618900145563) false).map Grid.toRows)
private def box27516_9_gram37_left : Option (Grid 12) := box27516_9_gram37_leftRows.map Grid.ofRows
private theorem box27516_9_gram37_left_eq : splitChild? row27516Orientation.signs box27516_9_gram37_run0 0 0 1 9 (100618900145563) false = box27516_9_gram37_left := by decide +kernel

private def box27516_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram37_run0 0 0 1 9 (100618900145563) true).map Grid.toRows)
private def box27516_9_gram37_right : Option (Grid 12) := box27516_9_gram37_rightRows.map Grid.ofRows
private theorem box27516_9_gram37_right_eq : splitChild? row27516Orientation.signs box27516_9_gram37_run0 0 0 1 9 (100618900145563) true = box27516_9_gram37_right := by decide +kernel

private def box27516_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram37_left.bind (run row27516Orientation.signs 32 0x93a8a3b7b397ba95b7957395b7a375a3a983b763b762b2617341634175907190a970216097406120a398a098ba9563946094a9837062769196417190a97097406120a3986094a054706276919641a4907190a970974061206094a054706276914031a49071906094a054a083706276915491439180915091964190317190))).map Grid.toRows)
private def box27516_9_gram38_run0 : Option (Grid 12) := box27516_9_gram38_run0Rows.map Grid.ofRows
private theorem box27516_9_gram38_run0_eq : (box27516_9_gram37_left.bind (run row27516Orientation.signs 32 0x93a8a3b7b397ba95b7957395b7a375a3a983b763b762b2617341634175907190a970216097406120a398a098ba9563946094a9837062769196417190a97097406120a3986094a054706276919641a4907190a970974061206094a054706276914031a49071906094a054a083706276915491439180915091964190317190)) = box27516_9_gram38_run0 := by decide +kernel

private def box27516_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram38_run0.bind (run row27516Orientation.signs 31 0x93a8a3b7b397ba95b7957395b7a375a3a983b763b762b2617341634175907190a970216097406120a398a098ba9563946094a9837062769196417190a970))).map Grid.toRows)
private def box27516_9_gram38_run32 : Option (Grid 12) := box27516_9_gram38_run32Rows.map Grid.ofRows
private theorem box27516_9_gram38_run32_eq : (box27516_9_gram38_run0.bind (run row27516Orientation.signs 31 0x93a8a3b7b397ba95b7957395b7a375a3a983b763b762b2617341634175907190a970216097406120a398a098ba9563946094a9837062769196417190a970)) = box27516_9_gram38_run32 := by decide +kernel

private theorem box27516_9_gram38_run : box27516_9_gram37_left.bind (run row27516Orientation.signs 63 0x93a8a3b7b397ba95b7957395b7a375a3a983b763b762b2617341634175907190a970216097406120a398a098ba9563946094a9837062769196417190a97097406120a3986094a054706276919641a4907190a970974061206094a054706276914031a49071906094a054a083706276915491439180915091964190317190) = box27516_9_gram38_run32 :=
  run_from_eq row27516Orientation.signs 32 31 0x93a8a3b7b397ba95b7957395b7a375a3a983b763b762b2617341634175907190a970216097406120a398a098ba9563946094a9837062769196417190a97097406120a3986094a054706276919641a4907190a970974061206094a054706276914031a49071906094a054a083706276915491439180915091964190317190 box27516_9_gram38_run0_eq (box27516_9_gram38_run32_eq)

def box27516_9_gram38 : Tree 12 := .close 63 0x93a8a3b7b397ba95b7957395b7a375a3a983b763b762b2617341634175907190a970216097406120a398a098ba9563946094a9837062769196417190a97097406120a3986094a054706276919641a4907190a970974061206094a054706276914031a49071906094a054a083706276915491439180915091964190317190
private theorem box27516_9_gram38_checked : box27516_9_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram38_run (by decide +kernel)

private def box27516_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram37_right.bind (run row27516Orientation.signs 11 0x61206094964161206094964161206094403196b14391))).map Grid.toRows)
private def box27516_9_gram39_run0 : Option (Grid 12) := box27516_9_gram39_run0Rows.map Grid.ofRows
private theorem box27516_9_gram39_run0_eq : (box27516_9_gram37_right.bind (run row27516Orientation.signs 11 0x61206094964161206094964161206094403196b14391)) = box27516_9_gram39_run0 := by decide +kernel

private theorem box27516_9_gram39_run : box27516_9_gram37_right.bind (run row27516Orientation.signs 11 0x61206094964161206094964161206094403196b14391) = box27516_9_gram39_run0 :=
  box27516_9_gram39_run0_eq

def box27516_9_gram39 : Tree 12 := .close 11 0x61206094964161206094964161206094403196b14391
private theorem box27516_9_gram39_checked : box27516_9_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram39_run (by decide +kernel)

def box27516_9_gram37 : Tree 12 := .split 1 0xb195 1 9 (100618900145563) box27516_9_gram38 box27516_9_gram39
private theorem box27516_9_gram37_checked : box27516_9_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram37_run box27516_9_gram37_left_eq box27516_9_gram37_right_eq box27516_9_gram38_checked box27516_9_gram39_checked

private def box27516_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram36_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_9_gram40_run0 : Option (Grid 12) := box27516_9_gram40_run0Rows.map Grid.ofRows
private theorem box27516_9_gram40_run0_eq : (box27516_9_gram36_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_9_gram40_run0 := by decide +kernel

private theorem box27516_9_gram40_run : box27516_9_gram36_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_9_gram40_run0 :=
  box27516_9_gram40_run0_eq

private def box27516_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram40_run0 0 0 1 9 (100618900145563) false).map Grid.toRows)
private def box27516_9_gram40_left : Option (Grid 12) := box27516_9_gram40_leftRows.map Grid.ofRows
private theorem box27516_9_gram40_left_eq : splitChild? row27516Orientation.signs box27516_9_gram40_run0 0 0 1 9 (100618900145563) false = box27516_9_gram40_left := by decide +kernel

private def box27516_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram40_run0 0 0 1 9 (100618900145563) true).map Grid.toRows)
private def box27516_9_gram40_right : Option (Grid 12) := box27516_9_gram40_rightRows.map Grid.ofRows
private theorem box27516_9_gram40_right_eq : splitChild? row27516Orientation.signs box27516_9_gram40_run0 0 0 1 9 (100618900145563) true = box27516_9_gram40_right := by decide +kernel

private def box27516_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram40_left.bind (run row27516Orientation.signs 16 0xa980a97070a970a8a095a9858593a08370627691859153918091509190317190))).map Grid.toRows)
private def box27516_9_gram41_run0 : Option (Grid 12) := box27516_9_gram41_run0Rows.map Grid.ofRows
private theorem box27516_9_gram41_run0_eq : (box27516_9_gram40_left.bind (run row27516Orientation.signs 16 0xa980a97070a970a8a095a9858593a08370627691859153918091509190317190)) = box27516_9_gram41_run0 := by decide +kernel

private theorem box27516_9_gram41_run : box27516_9_gram40_left.bind (run row27516Orientation.signs 16 0xa980a97070a970a8a095a9858593a08370627691859153918091509190317190) = box27516_9_gram41_run0 :=
  box27516_9_gram41_run0_eq

def box27516_9_gram41 : Tree 12 := .close 16 0xa980a97070a970a8a095a9858593a08370627691859153918091509190317190
private theorem box27516_9_gram41_checked : box27516_9_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram41_run (by decide +kernel)

private def box27516_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram40_right.bind (run row27516Orientation.signs 11 0x61206094964161206094964161206094403196b14391))).map Grid.toRows)
private def box27516_9_gram42_run0 : Option (Grid 12) := box27516_9_gram42_run0Rows.map Grid.ofRows
private theorem box27516_9_gram42_run0_eq : (box27516_9_gram40_right.bind (run row27516Orientation.signs 11 0x61206094964161206094964161206094403196b14391)) = box27516_9_gram42_run0 := by decide +kernel

private theorem box27516_9_gram42_run : box27516_9_gram40_right.bind (run row27516Orientation.signs 11 0x61206094964161206094964161206094403196b14391) = box27516_9_gram42_run0 :=
  box27516_9_gram42_run0_eq

def box27516_9_gram42 : Tree 12 := .close 11 0x61206094964161206094964161206094403196b14391
private theorem box27516_9_gram42_checked : box27516_9_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram42_run (by decide +kernel)

def box27516_9_gram40 : Tree 12 := .split 1 0x8593 1 9 (100618900145563) box27516_9_gram41 box27516_9_gram42
private theorem box27516_9_gram40_checked : box27516_9_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram40_run box27516_9_gram40_left_eq box27516_9_gram40_right_eq box27516_9_gram41_checked box27516_9_gram42_checked

def box27516_9_gram36 : Tree 12 := .split 7 0x6094874140317194819343919031 5 9 (-94299342484345) box27516_9_gram37 box27516_9_gram40
private theorem box27516_9_gram36_checked : box27516_9_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram36_run box27516_9_gram36_left_eq box27516_9_gram36_right_eq box27516_9_gram37_checked box27516_9_gram40_checked

private def box27516_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram35_right.bind (run row27516Orientation.signs 9 0x6120609440315210b09396b1439150919031))).map Grid.toRows)
private def box27516_9_gram43_run0 : Option (Grid 12) := box27516_9_gram43_run0Rows.map Grid.ofRows
private theorem box27516_9_gram43_run0_eq : (box27516_9_gram35_right.bind (run row27516Orientation.signs 9 0x6120609440315210b09396b1439150919031)) = box27516_9_gram43_run0 := by decide +kernel

private theorem box27516_9_gram43_run : box27516_9_gram35_right.bind (run row27516Orientation.signs 9 0x6120609440315210b09396b1439150919031) = box27516_9_gram43_run0 :=
  box27516_9_gram43_run0_eq

private def box27516_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram43_run0 0 0 5 9 (-94299342484345) false).map Grid.toRows)
private def box27516_9_gram43_left : Option (Grid 12) := box27516_9_gram43_leftRows.map Grid.ofRows
private theorem box27516_9_gram43_left_eq : splitChild? row27516Orientation.signs box27516_9_gram43_run0 0 0 5 9 (-94299342484345) false = box27516_9_gram43_left := by decide +kernel

private def box27516_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram43_run0 0 0 5 9 (-94299342484345) true).map Grid.toRows)
private def box27516_9_gram43_right : Option (Grid 12) := box27516_9_gram43_rightRows.map Grid.ofRows
private theorem box27516_9_gram43_right_eq : splitChild? row27516Orientation.signs box27516_9_gram43_run0 0 0 5 9 (-94299342484345) true = box27516_9_gram43_right := by decide +kernel

private def box27516_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram43_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_9_gram44_run0 : Option (Grid 12) := box27516_9_gram44_run0Rows.map Grid.ofRows
private theorem box27516_9_gram44_run0_eq : (box27516_9_gram43_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_9_gram44_run0 := by decide +kernel

private theorem box27516_9_gram44_run : box27516_9_gram43_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_9_gram44_run0 :=
  box27516_9_gram44_run0_eq

def box27516_9_gram44 : Tree 12 := .close 1 0x9051
private theorem box27516_9_gram44_checked : box27516_9_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram44_run (by decide +kernel)

private def box27516_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram43_right.bind (run row27516Orientation.signs 32 0xb592b26192615261923121606120321065b9609460212190962092b6b26192312190321092b6b2619231219092b69230b2103210b095b261b0312160b19560212160))).map Grid.toRows)
private def box27516_9_gram45_run0 : Option (Grid 12) := box27516_9_gram45_run0Rows.map Grid.ofRows
private theorem box27516_9_gram45_run0_eq : (box27516_9_gram43_right.bind (run row27516Orientation.signs 32 0xb592b26192615261923121606120321065b9609460212190962092b6b26192312190321092b6b2619231219092b69230b2103210b095b261b0312160b19560212160)) = box27516_9_gram45_run0 := by decide +kernel

private def box27516_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram45_run0.bind (run row27516Orientation.signs 1 0xb592))).map Grid.toRows)
private def box27516_9_gram45_run32 : Option (Grid 12) := box27516_9_gram45_run32Rows.map Grid.ofRows
private theorem box27516_9_gram45_run32_eq : (box27516_9_gram45_run0.bind (run row27516Orientation.signs 1 0xb592)) = box27516_9_gram45_run32 := by decide +kernel

private theorem box27516_9_gram45_run : box27516_9_gram43_right.bind (run row27516Orientation.signs 33 0xb592b26192615261923121606120321065b9609460212190962092b6b26192312190321092b6b2619231219092b69230b2103210b095b261b0312160b19560212160) = box27516_9_gram45_run32 :=
  run_from_eq row27516Orientation.signs 32 1 0xb592b26192615261923121606120321065b9609460212190962092b6b26192312190321092b6b2619231219092b69230b2103210b095b261b0312160b19560212160 box27516_9_gram45_run0_eq (box27516_9_gram45_run32_eq)

def box27516_9_gram45 : Tree 12 := .close 33 0xb592b26192615261923121606120321065b9609460212190962092b6b26192312190321092b6b2619231219092b69230b2103210b095b261b0312160b19560212160
private theorem box27516_9_gram45_checked : box27516_9_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram45_run (by decide +kernel)

def box27516_9_gram43 : Tree 12 := .split 9 0x6120609440315210b09396b1439150919031 5 9 (-94299342484345) box27516_9_gram44 box27516_9_gram45
private theorem box27516_9_gram43_checked : box27516_9_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram43_run box27516_9_gram43_left_eq box27516_9_gram43_right_eq box27516_9_gram44_checked box27516_9_gram45_checked

def box27516_9_gram35 : Tree 12 := .split 0 0x0 1 9 (110237846303420) box27516_9_gram36 box27516_9_gram43
private theorem box27516_9_gram35_checked : box27516_9_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram35_run box27516_9_gram35_left_eq box27516_9_gram35_right_eq box27516_9_gram36_checked box27516_9_gram43_checked

private theorem box27516_9_gram46_run : box27516_9_gram34_right.bind (run row27516Orientation.signs 0 0x0) = box27516_9_gram34_right :=
  run_from_zero row27516Orientation.signs 0 box27516_9_gram34_right

private def box27516_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram34_right 0 0 1 9 (110237846303420) false).map Grid.toRows)
private def box27516_9_gram46_left : Option (Grid 12) := box27516_9_gram46_leftRows.map Grid.ofRows
private theorem box27516_9_gram46_left_eq : splitChild? row27516Orientation.signs box27516_9_gram34_right 0 0 1 9 (110237846303420) false = box27516_9_gram46_left := by decide +kernel

private def box27516_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram34_right 0 0 1 9 (110237846303420) true).map Grid.toRows)
private def box27516_9_gram46_right : Option (Grid 12) := box27516_9_gram46_rightRows.map Grid.ofRows
private theorem box27516_9_gram46_right_eq : splitChild? row27516Orientation.signs box27516_9_gram34_right 0 0 1 9 (110237846303420) true = box27516_9_gram46_right := by decide +kernel

private def box27516_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram46_left.bind (run row27516Orientation.signs 32 0x87a587417590719075a885a787a5859370628541534187907590609496547062769154915490719075a8609470627691859180915091874150314031719071946094859381935391439170919031))).map Grid.toRows)
private def box27516_9_gram47_run0 : Option (Grid 12) := box27516_9_gram47_run0Rows.map Grid.ofRows
private theorem box27516_9_gram47_run0_eq : (box27516_9_gram46_left.bind (run row27516Orientation.signs 32 0x87a587417590719075a885a787a5859370628541534187907590609496547062769154915490719075a8609470627691859180915091874150314031719071946094859381935391439170919031)) = box27516_9_gram47_run0 := by decide +kernel

private def box27516_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram47_run0.bind (run row27516Orientation.signs 7 0x87a587417590719075a885a787a5))).map Grid.toRows)
private def box27516_9_gram47_run32 : Option (Grid 12) := box27516_9_gram47_run32Rows.map Grid.ofRows
private theorem box27516_9_gram47_run32_eq : (box27516_9_gram47_run0.bind (run row27516Orientation.signs 7 0x87a587417590719075a885a787a5)) = box27516_9_gram47_run32 := by decide +kernel

private theorem box27516_9_gram47_run : box27516_9_gram46_left.bind (run row27516Orientation.signs 39 0x87a587417590719075a885a787a5859370628541534187907590609496547062769154915490719075a8609470627691859180915091874150314031719071946094859381935391439170919031) = box27516_9_gram47_run32 :=
  run_from_eq row27516Orientation.signs 32 7 0x87a587417590719075a885a787a5859370628541534187907590609496547062769154915490719075a8609470627691859180915091874150314031719071946094859381935391439170919031 box27516_9_gram47_run0_eq (box27516_9_gram47_run32_eq)

def box27516_9_gram47 : Tree 12 := .close 39 0x87a587417590719075a885a787a5859370628541534187907590609496547062769154915490719075a8609470627691859180915091874150314031719071946094859381935391439170919031
private theorem box27516_9_gram47_checked : box27516_9_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram47_run (by decide +kernel)

private def box27516_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram46_right.bind (run row27516Orientation.signs 10 0x879070627640609480914031819396b143919031))).map Grid.toRows)
private def box27516_9_gram48_run0 : Option (Grid 12) := box27516_9_gram48_run0Rows.map Grid.ofRows
private theorem box27516_9_gram48_run0_eq : (box27516_9_gram46_right.bind (run row27516Orientation.signs 10 0x879070627640609480914031819396b143919031)) = box27516_9_gram48_run0 := by decide +kernel

private theorem box27516_9_gram48_run : box27516_9_gram46_right.bind (run row27516Orientation.signs 10 0x879070627640609480914031819396b143919031) = box27516_9_gram48_run0 :=
  box27516_9_gram48_run0_eq

private def box27516_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram48_run0 0 0 5 9 (-74018789449365) false).map Grid.toRows)
private def box27516_9_gram48_left : Option (Grid 12) := box27516_9_gram48_leftRows.map Grid.ofRows
private theorem box27516_9_gram48_left_eq : splitChild? row27516Orientation.signs box27516_9_gram48_run0 0 0 5 9 (-74018789449365) false = box27516_9_gram48_left := by decide +kernel

private def box27516_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram48_run0 0 0 5 9 (-74018789449365) true).map Grid.toRows)
private def box27516_9_gram48_right : Option (Grid 12) := box27516_9_gram48_rightRows.map Grid.ofRows
private theorem box27516_9_gram48_right_eq : splitChild? row27516Orientation.signs box27516_9_gram48_run0 0 0 5 9 (-74018789449365) true = box27516_9_gram48_right := by decide +kernel

private theorem box27516_9_gram49_run : box27516_9_gram48_left.bind (run row27516Orientation.signs 0 0x0) = box27516_9_gram48_left :=
  run_from_zero row27516Orientation.signs 0 box27516_9_gram48_left

private def box27516_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram48_left 0 0 1 9 (119856792461277) false).map Grid.toRows)
private def box27516_9_gram49_left : Option (Grid 12) := box27516_9_gram49_leftRows.map Grid.ofRows
private theorem box27516_9_gram49_left_eq : splitChild? row27516Orientation.signs box27516_9_gram48_left 0 0 1 9 (119856792461277) false = box27516_9_gram49_left := by decide +kernel

private def box27516_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram48_left 0 0 1 9 (119856792461277) true).map Grid.toRows)
private def box27516_9_gram49_right : Option (Grid 12) := box27516_9_gram49_rightRows.map Grid.ofRows
private theorem box27516_9_gram49_right_eq : splitChild? row27516Orientation.signs box27516_9_gram48_left 0 0 1 9 (119856792461277) true = box27516_9_gram49_right := by decide +kernel

private def box27516_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram49_left.bind (run row27516Orientation.signs 8 0x61206094964140316120609443919031))).map Grid.toRows)
private def box27516_9_gram50_run0 : Option (Grid 12) := box27516_9_gram50_run0Rows.map Grid.ofRows
private theorem box27516_9_gram50_run0_eq : (box27516_9_gram49_left.bind (run row27516Orientation.signs 8 0x61206094964140316120609443919031)) = box27516_9_gram50_run0 := by decide +kernel

private theorem box27516_9_gram50_run : box27516_9_gram49_left.bind (run row27516Orientation.signs 8 0x61206094964140316120609443919031) = box27516_9_gram50_run0 :=
  box27516_9_gram50_run0_eq

def box27516_9_gram50 : Tree 12 := .close 8 0x61206094964140316120609443919031
private theorem box27516_9_gram50_checked : box27516_9_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram50_run (by decide +kernel)

private def box27516_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram49_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391))).map Grid.toRows)
private def box27516_9_gram51_run0 : Option (Grid 12) := box27516_9_gram51_run0Rows.map Grid.ofRows
private theorem box27516_9_gram51_run0_eq : (box27516_9_gram49_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391)) = box27516_9_gram51_run0 := by decide +kernel

private theorem box27516_9_gram51_run : box27516_9_gram49_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391) = box27516_9_gram51_run0 :=
  box27516_9_gram51_run0_eq

def box27516_9_gram51 : Tree 12 := .close 8 0x61206094964140316120609496b14391
private theorem box27516_9_gram51_checked : box27516_9_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram51_run (by decide +kernel)

def box27516_9_gram49 : Tree 12 := .split 0 0x0 1 9 (119856792461277) box27516_9_gram50 box27516_9_gram51
private theorem box27516_9_gram49_checked : box27516_9_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram49_run box27516_9_gram49_left_eq box27516_9_gram49_right_eq box27516_9_gram50_checked box27516_9_gram51_checked

private def box27516_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram48_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_9_gram52_run0 : Option (Grid 12) := box27516_9_gram52_run0Rows.map Grid.ofRows
private theorem box27516_9_gram52_run0_eq : (box27516_9_gram48_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_9_gram52_run0 := by decide +kernel

private theorem box27516_9_gram52_run : box27516_9_gram48_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_9_gram52_run0 :=
  box27516_9_gram52_run0_eq

private def box27516_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram52_run0 0 0 1 9 (119856792461277) false).map Grid.toRows)
private def box27516_9_gram52_left : Option (Grid 12) := box27516_9_gram52_leftRows.map Grid.ofRows
private theorem box27516_9_gram52_left_eq : splitChild? row27516Orientation.signs box27516_9_gram52_run0 0 0 1 9 (119856792461277) false = box27516_9_gram52_left := by decide +kernel

private def box27516_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram52_run0 0 0 1 9 (119856792461277) true).map Grid.toRows)
private def box27516_9_gram52_right : Option (Grid 12) := box27516_9_gram52_rightRows.map Grid.ofRows
private theorem box27516_9_gram52_right_eq : splitChild? row27516Orientation.signs box27516_9_gram52_run0 0 0 1 9 (119856792461277) true = box27516_9_gram52_right := by decide +kernel

private def box27516_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram52_left.bind (run row27516Orientation.signs 14 0x70a880a7a095a9858593a08370627691859153918091509190317190))).map Grid.toRows)
private def box27516_9_gram53_run0 : Option (Grid 12) := box27516_9_gram53_run0Rows.map Grid.ofRows
private theorem box27516_9_gram53_run0_eq : (box27516_9_gram52_left.bind (run row27516Orientation.signs 14 0x70a880a7a095a9858593a08370627691859153918091509190317190)) = box27516_9_gram53_run0 := by decide +kernel

private theorem box27516_9_gram53_run : box27516_9_gram52_left.bind (run row27516Orientation.signs 14 0x70a880a7a095a9858593a08370627691859153918091509190317190) = box27516_9_gram53_run0 :=
  box27516_9_gram53_run0_eq

def box27516_9_gram53 : Tree 12 := .close 14 0x70a880a7a095a9858593a08370627691859153918091509190317190
private theorem box27516_9_gram53_checked : box27516_9_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram53_run (by decide +kernel)

private def box27516_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram52_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391))).map Grid.toRows)
private def box27516_9_gram54_run0 : Option (Grid 12) := box27516_9_gram54_run0Rows.map Grid.ofRows
private theorem box27516_9_gram54_run0_eq : (box27516_9_gram52_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391)) = box27516_9_gram54_run0 := by decide +kernel

private theorem box27516_9_gram54_run : box27516_9_gram52_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391) = box27516_9_gram54_run0 :=
  box27516_9_gram54_run0_eq

def box27516_9_gram54 : Tree 12 := .close 8 0x61206094964140316120609496b14391
private theorem box27516_9_gram54_checked : box27516_9_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram54_run (by decide +kernel)

def box27516_9_gram52 : Tree 12 := .split 1 0x8593 1 9 (119856792461277) box27516_9_gram53 box27516_9_gram54
private theorem box27516_9_gram52_checked : box27516_9_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram48_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram52_run box27516_9_gram52_left_eq box27516_9_gram52_right_eq box27516_9_gram53_checked box27516_9_gram54_checked

def box27516_9_gram48 : Tree 12 := .split 10 0x879070627640609480914031819396b143919031 5 9 (-74018789449365) box27516_9_gram49 box27516_9_gram52
private theorem box27516_9_gram48_checked : box27516_9_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram48_run box27516_9_gram48_left_eq box27516_9_gram48_right_eq box27516_9_gram49_checked box27516_9_gram52_checked

def box27516_9_gram46 : Tree 12 := .split 0 0x0 1 9 (110237846303420) box27516_9_gram47 box27516_9_gram48
private theorem box27516_9_gram46_checked : box27516_9_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram46_run box27516_9_gram46_left_eq box27516_9_gram46_right_eq box27516_9_gram47_checked box27516_9_gram48_checked

def box27516_9_gram34 : Tree 12 := .split 1 0x96b1 5 9 (-84159065966855) box27516_9_gram35 box27516_9_gram46
private theorem box27516_9_gram34_checked : box27516_9_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram34_run box27516_9_gram34_left_eq box27516_9_gram34_right_eq box27516_9_gram35_checked box27516_9_gram46_checked

def box27516_9_gram22 : Tree 12 := .split 0 0x0 1 9 (90999953987706) box27516_9_gram23 box27516_9_gram34
private theorem box27516_9_gram22_checked : box27516_9_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram22_run box27516_9_gram22_left_eq box27516_9_gram22_right_eq box27516_9_gram23_checked box27516_9_gram34_checked

private theorem box27516_9_gram55_run : box27516_9_gram21_right.bind (run row27516Orientation.signs 0 0x0) = box27516_9_gram21_right :=
  run_from_zero row27516Orientation.signs 0 box27516_9_gram21_right

private def box27516_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram21_right 0 0 1 9 (90999953987706) false).map Grid.toRows)
private def box27516_9_gram55_left : Option (Grid 12) := box27516_9_gram55_leftRows.map Grid.ofRows
private theorem box27516_9_gram55_left_eq : splitChild? row27516Orientation.signs box27516_9_gram21_right 0 0 1 9 (90999953987706) false = box27516_9_gram55_left := by decide +kernel

private def box27516_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram21_right 0 0 1 9 (90999953987706) true).map Grid.toRows)
private def box27516_9_gram55_right : Option (Grid 12) := box27516_9_gram55_rightRows.map Grid.ofRows
private theorem box27516_9_gram55_right_eq : splitChild? row27516Orientation.signs box27516_9_gram21_right 0 0 1 9 (90999953987706) true = box27516_9_gram55_right := by decide +kernel

private def box27516_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram55_left.bind (run row27516Orientation.signs 13 0x6591659095609650651060946051903140316591439150919641))).map Grid.toRows)
private def box27516_9_gram56_run0 : Option (Grid 12) := box27516_9_gram56_run0Rows.map Grid.ofRows
private theorem box27516_9_gram56_run0_eq : (box27516_9_gram55_left.bind (run row27516Orientation.signs 13 0x6591659095609650651060946051903140316591439150919641)) = box27516_9_gram56_run0 := by decide +kernel

private theorem box27516_9_gram56_run : box27516_9_gram55_left.bind (run row27516Orientation.signs 13 0x6591659095609650651060946051903140316591439150919641) = box27516_9_gram56_run0 :=
  box27516_9_gram56_run0_eq

def box27516_9_gram56 : Tree 12 := .close 13 0x6591659095609650651060946051903140316591439150919641
private theorem box27516_9_gram56_checked : box27516_9_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram56_run (by decide +kernel)

private def box27516_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram55_right.bind (run row27516Orientation.signs 9 0x50616094874173414031819396b143919031))).map Grid.toRows)
private def box27516_9_gram57_run0 : Option (Grid 12) := box27516_9_gram57_run0Rows.map Grid.ofRows
private theorem box27516_9_gram57_run0_eq : (box27516_9_gram55_right.bind (run row27516Orientation.signs 9 0x50616094874173414031819396b143919031)) = box27516_9_gram57_run0 := by decide +kernel

private theorem box27516_9_gram57_run : box27516_9_gram55_right.bind (run row27516Orientation.signs 9 0x50616094874173414031819396b143919031) = box27516_9_gram57_run0 :=
  box27516_9_gram57_run0_eq

private def box27516_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram57_run0 0 0 5 9 (-43597959896895) false).map Grid.toRows)
private def box27516_9_gram57_left : Option (Grid 12) := box27516_9_gram57_leftRows.map Grid.ofRows
private theorem box27516_9_gram57_left_eq : splitChild? row27516Orientation.signs box27516_9_gram57_run0 0 0 5 9 (-43597959896895) false = box27516_9_gram57_left := by decide +kernel

private def box27516_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram57_run0 0 0 5 9 (-43597959896895) true).map Grid.toRows)
private def box27516_9_gram57_right : Option (Grid 12) := box27516_9_gram57_rightRows.map Grid.ofRows
private theorem box27516_9_gram57_right_eq : splitChild? row27516Orientation.signs box27516_9_gram57_run0 0 0 5 9 (-43597959896895) true = box27516_9_gram57_right := by decide +kernel

private theorem box27516_9_gram58_run : box27516_9_gram57_left.bind (run row27516Orientation.signs 0 0x0) = box27516_9_gram57_left :=
  run_from_zero row27516Orientation.signs 0 box27516_9_gram57_left

private def box27516_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram57_left 0 0 1 9 (110237846303420) false).map Grid.toRows)
private def box27516_9_gram58_left : Option (Grid 12) := box27516_9_gram58_leftRows.map Grid.ofRows
private theorem box27516_9_gram58_left_eq : splitChild? row27516Orientation.signs box27516_9_gram57_left 0 0 1 9 (110237846303420) false = box27516_9_gram58_left := by decide +kernel

private def box27516_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram57_left 0 0 1 9 (110237846303420) true).map Grid.toRows)
private def box27516_9_gram58_right : Option (Grid 12) := box27516_9_gram58_rightRows.map Grid.ofRows
private theorem box27516_9_gram58_right_eq : splitChild? row27516Orientation.signs box27516_9_gram57_left 0 0 1 9 (110237846303420) true = box27516_9_gram58_right := by decide +kernel

private def box27516_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram58_left.bind (run row27516Orientation.signs 32 0x70627691975175907190762075a870a885a787a5a095a985609496548593809170918741534140317590549071948193a0837062769154914391809150919031))).map Grid.toRows)
private def box27516_9_gram59_run0 : Option (Grid 12) := box27516_9_gram59_run0Rows.map Grid.ofRows
private theorem box27516_9_gram59_run0_eq : (box27516_9_gram58_left.bind (run row27516Orientation.signs 32 0x70627691975175907190762075a870a885a787a5a095a985609496548593809170918741534140317590549071948193a0837062769154914391809150919031)) = box27516_9_gram59_run0 := by decide +kernel

private theorem box27516_9_gram59_run : box27516_9_gram58_left.bind (run row27516Orientation.signs 32 0x70627691975175907190762075a870a885a787a5a095a985609496548593809170918741534140317590549071948193a0837062769154914391809150919031) = box27516_9_gram59_run0 :=
  box27516_9_gram59_run0_eq

def box27516_9_gram59 : Tree 12 := .close 32 0x70627691975175907190762075a870a885a787a5a095a985609496548593809170918741534140317590549071948193a0837062769154914391809150919031
private theorem box27516_9_gram59_checked : box27516_9_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram59_run (by decide +kernel)

private def box27516_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram58_right.bind (run row27516Orientation.signs 28 0x87a587907590974075a887a58593706285415341879075907640609496547062549180914031549076406094819396b14391509140919031))).map Grid.toRows)
private def box27516_9_gram60_run0 : Option (Grid 12) := box27516_9_gram60_run0Rows.map Grid.ofRows
private theorem box27516_9_gram60_run0_eq : (box27516_9_gram58_right.bind (run row27516Orientation.signs 28 0x87a587907590974075a887a58593706285415341879075907640609496547062549180914031549076406094819396b14391509140919031)) = box27516_9_gram60_run0 := by decide +kernel

private theorem box27516_9_gram60_run : box27516_9_gram58_right.bind (run row27516Orientation.signs 28 0x87a587907590974075a887a58593706285415341879075907640609496547062549180914031549076406094819396b14391509140919031) = box27516_9_gram60_run0 :=
  box27516_9_gram60_run0_eq

def box27516_9_gram60 : Tree 12 := .close 28 0x87a587907590974075a887a58593706285415341879075907640609496547062549180914031549076406094819396b14391509140919031
private theorem box27516_9_gram60_checked : box27516_9_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram60_run (by decide +kernel)

def box27516_9_gram58 : Tree 12 := .split 0 0x0 1 9 (110237846303420) box27516_9_gram59 box27516_9_gram60
private theorem box27516_9_gram58_checked : box27516_9_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram57_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram58_run box27516_9_gram58_left_eq box27516_9_gram58_right_eq box27516_9_gram59_checked box27516_9_gram60_checked

private def box27516_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram57_right.bind (run row27516Orientation.signs 32 0x908787a5709580737062768173818741713075a8719885a787a57395709575a887a5859386915341759070625461764060946184869196b486b1b895b495859354915341549086b985b953b9b895b1955091))).map Grid.toRows)
private def box27516_9_gram61_run0 : Option (Grid 12) := box27516_9_gram61_run0Rows.map Grid.ofRows
private theorem box27516_9_gram61_run0_eq : (box27516_9_gram57_right.bind (run row27516Orientation.signs 32 0x908787a5709580737062768173818741713075a8719885a787a57395709575a887a5859386915341759070625461764060946184869196b486b1b895b495859354915341549086b985b953b9b895b1955091)) = box27516_9_gram61_run0 := by decide +kernel

private def box27516_9_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram61_run0.bind (run row27516Orientation.signs 9 0x908787a57095807370627681738187417130))).map Grid.toRows)
private def box27516_9_gram61_run32 : Option (Grid 12) := box27516_9_gram61_run32Rows.map Grid.ofRows
private theorem box27516_9_gram61_run32_eq : (box27516_9_gram61_run0.bind (run row27516Orientation.signs 9 0x908787a57095807370627681738187417130)) = box27516_9_gram61_run32 := by decide +kernel

private theorem box27516_9_gram61_run : box27516_9_gram57_right.bind (run row27516Orientation.signs 41 0x908787a5709580737062768173818741713075a8719885a787a57395709575a887a5859386915341759070625461764060946184869196b486b1b895b495859354915341549086b985b953b9b895b1955091) = box27516_9_gram61_run32 :=
  run_from_eq row27516Orientation.signs 32 9 0x908787a5709580737062768173818741713075a8719885a787a57395709575a887a5859386915341759070625461764060946184869196b486b1b895b495859354915341549086b985b953b9b895b1955091 box27516_9_gram61_run0_eq (box27516_9_gram61_run32_eq)

def box27516_9_gram61 : Tree 12 := .close 41 0x908787a5709580737062768173818741713075a8719885a787a57395709575a887a5859386915341759070625461764060946184869196b486b1b895b495859354915341549086b985b953b9b895b1955091
private theorem box27516_9_gram61_checked : box27516_9_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram61_run (by decide +kernel)

def box27516_9_gram57 : Tree 12 := .split 9 0x50616094874173414031819396b143919031 5 9 (-43597959896895) box27516_9_gram58 box27516_9_gram61
private theorem box27516_9_gram57_checked : box27516_9_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram57_run box27516_9_gram57_left_eq box27516_9_gram57_right_eq box27516_9_gram58_checked box27516_9_gram61_checked

def box27516_9_gram55 : Tree 12 := .split 0 0x0 1 9 (90999953987706) box27516_9_gram56 box27516_9_gram57
private theorem box27516_9_gram55_checked : box27516_9_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram55_run box27516_9_gram55_left_eq box27516_9_gram55_right_eq box27516_9_gram56_checked box27516_9_gram57_checked

def box27516_9_gram21 : Tree 12 := .split 1 0x7194 5 9 (-63878512931875) box27516_9_gram22 box27516_9_gram55
private theorem box27516_9_gram21_checked : box27516_9_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram21_run box27516_9_gram21_left_eq box27516_9_gram21_right_eq box27516_9_gram22_checked box27516_9_gram55_checked

private def box27516_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram20_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_9_gram62_run0 : Option (Grid 12) := box27516_9_gram62_run0Rows.map Grid.ofRows
private theorem box27516_9_gram62_run0_eq : (box27516_9_gram20_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_9_gram62_run0 := by decide +kernel

private theorem box27516_9_gram62_run : box27516_9_gram20_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_9_gram62_run0 :=
  box27516_9_gram62_run0_eq

private def box27516_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram62_run0 0 0 5 9 (-63878512931875) false).map Grid.toRows)
private def box27516_9_gram62_left : Option (Grid 12) := box27516_9_gram62_leftRows.map Grid.ofRows
private theorem box27516_9_gram62_left_eq : splitChild? row27516Orientation.signs box27516_9_gram62_run0 0 0 5 9 (-63878512931875) false = box27516_9_gram62_left := by decide +kernel

private def box27516_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram62_run0 0 0 5 9 (-63878512931875) true).map Grid.toRows)
private def box27516_9_gram62_right : Option (Grid 12) := box27516_9_gram62_rightRows.map Grid.ofRows
private theorem box27516_9_gram62_right_eq : splitChild? row27516Orientation.signs box27516_9_gram62_run0 0 0 5 9 (-63878512931875) true = box27516_9_gram62_right := by decide +kernel

private def box27516_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram62_left.bind (run row27516Orientation.signs 8 0x4031609443914381b195619481939153))).map Grid.toRows)
private def box27516_9_gram63_run0 : Option (Grid 12) := box27516_9_gram63_run0Rows.map Grid.ofRows
private theorem box27516_9_gram63_run0_eq : (box27516_9_gram62_left.bind (run row27516Orientation.signs 8 0x4031609443914381b195619481939153)) = box27516_9_gram63_run0 := by decide +kernel

private theorem box27516_9_gram63_run : box27516_9_gram62_left.bind (run row27516Orientation.signs 8 0x4031609443914381b195619481939153) = box27516_9_gram63_run0 :=
  box27516_9_gram63_run0_eq

private def box27516_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram63_run0 0 0 1 9 (153160584569306) false).map Grid.toRows)
private def box27516_9_gram63_left : Option (Grid 12) := box27516_9_gram63_leftRows.map Grid.ofRows
private theorem box27516_9_gram63_left_eq : splitChild? row27516Orientation.signs box27516_9_gram63_run0 0 0 1 9 (153160584569306) false = box27516_9_gram63_left := by decide +kernel

private def box27516_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram63_run0 0 0 1 9 (153160584569306) true).map Grid.toRows)
private def box27516_9_gram63_right : Option (Grid 12) := box27516_9_gram63_rightRows.map Grid.ofRows
private theorem box27516_9_gram63_right_eq : splitChild? row27516Orientation.signs box27516_9_gram63_run0 0 0 1 9 (153160584569306) true = box27516_9_gram63_right := by decide +kernel

private def box27516_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram63_left.bind (run row27516Orientation.signs 32 0x95b2b261926152619231213061203210609465b332619631216063106021219092b66391b2619231216092306120631032106094403160212160612060944381403160212160521061946094819343915091903160212160))).map Grid.toRows)
private def box27516_9_gram64_run0 : Option (Grid 12) := box27516_9_gram64_run0Rows.map Grid.ofRows
private theorem box27516_9_gram64_run0_eq : (box27516_9_gram63_left.bind (run row27516Orientation.signs 32 0x95b2b261926152619231213061203210609465b332619631216063106021219092b66391b2619231216092306120631032106094403160212160612060944381403160212160521061946094819343915091903160212160)) = box27516_9_gram64_run0 := by decide +kernel

private def box27516_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram64_run0.bind (run row27516Orientation.signs 12 0x95b2b261926152619231213061203210609465b332619631))).map Grid.toRows)
private def box27516_9_gram64_run32 : Option (Grid 12) := box27516_9_gram64_run32Rows.map Grid.ofRows
private theorem box27516_9_gram64_run32_eq : (box27516_9_gram64_run0.bind (run row27516Orientation.signs 12 0x95b2b261926152619231213061203210609465b332619631)) = box27516_9_gram64_run32 := by decide +kernel

private theorem box27516_9_gram64_run : box27516_9_gram63_left.bind (run row27516Orientation.signs 44 0x95b2b261926152619231213061203210609465b332619631216063106021219092b66391b2619231216092306120631032106094403160212160612060944381403160212160521061946094819343915091903160212160) = box27516_9_gram64_run32 :=
  run_from_eq row27516Orientation.signs 32 12 0x95b2b261926152619231213061203210609465b332619631216063106021219092b66391b2619231216092306120631032106094403160212160612060944381403160212160521061946094819343915091903160212160 box27516_9_gram64_run0_eq (box27516_9_gram64_run32_eq)

def box27516_9_gram64 : Tree 12 := .close 44 0x95b2b261926152619231213061203210609465b332619631216063106021219092b66391b2619231216092306120631032106094403160212160612060944381403160212160521061946094819343915091903160212160
private theorem box27516_9_gram64_checked : box27516_9_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram64_run (by decide +kernel)

private def box27516_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram63_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_9_gram65_run0 : Option (Grid 12) := box27516_9_gram65_run0Rows.map Grid.ofRows
private theorem box27516_9_gram65_run0_eq : (box27516_9_gram63_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_9_gram65_run0 := by decide +kernel

private theorem box27516_9_gram65_run : box27516_9_gram63_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_9_gram65_run0 :=
  box27516_9_gram65_run0_eq

def box27516_9_gram65 : Tree 12 := .close 1 0x9051
private theorem box27516_9_gram65_checked : box27516_9_gram65.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram65_run (by decide +kernel)

def box27516_9_gram63 : Tree 12 := .split 8 0x4031609443914381b195619481939153 1 9 (153160584569306) box27516_9_gram64 box27516_9_gram65
private theorem box27516_9_gram63_checked : box27516_9_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram63_run box27516_9_gram63_left_eq box27516_9_gram63_right_eq box27516_9_gram64_checked box27516_9_gram65_checked

private theorem box27516_9_gram66_run : box27516_9_gram62_right.bind (run row27516Orientation.signs 0 0x0) = box27516_9_gram62_right :=
  run_from_zero row27516Orientation.signs 0 box27516_9_gram62_right

private def box27516_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram62_right 0 0 1 9 (167951523250564) false).map Grid.toRows)
private def box27516_9_gram66_left : Option (Grid 12) := box27516_9_gram66_leftRows.map Grid.ofRows
private theorem box27516_9_gram66_left_eq : splitChild? row27516Orientation.signs box27516_9_gram62_right 0 0 1 9 (167951523250564) false = box27516_9_gram66_left := by decide +kernel

private def box27516_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram62_right 0 0 1 9 (167951523250564) true).map Grid.toRows)
private def box27516_9_gram66_right : Option (Grid 12) := box27516_9_gram66_rightRows.map Grid.ofRows
private theorem box27516_9_gram66_right_eq : splitChild? row27516Orientation.signs box27516_9_gram62_right 0 0 1 9 (167951523250564) true = box27516_9_gram66_right := by decide +kernel

private def box27516_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram66_left.bind (run row27516Orientation.signs 11 0x87907062764060944031438181938043439180919031))).map Grid.toRows)
private def box27516_9_gram67_run0 : Option (Grid 12) := box27516_9_gram67_run0Rows.map Grid.ofRows
private theorem box27516_9_gram67_run0_eq : (box27516_9_gram66_left.bind (run row27516Orientation.signs 11 0x87907062764060944031438181938043439180919031)) = box27516_9_gram67_run0 := by decide +kernel

private theorem box27516_9_gram67_run : box27516_9_gram66_left.bind (run row27516Orientation.signs 11 0x87907062764060944031438181938043439180919031) = box27516_9_gram67_run0 :=
  box27516_9_gram67_run0_eq

private def box27516_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram67_run0 0 0 5 9 (-43597959896895) false).map Grid.toRows)
private def box27516_9_gram67_left : Option (Grid 12) := box27516_9_gram67_leftRows.map Grid.ofRows
private theorem box27516_9_gram67_left_eq : splitChild? row27516Orientation.signs box27516_9_gram67_run0 0 0 5 9 (-43597959896895) false = box27516_9_gram67_left := by decide +kernel

private def box27516_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram67_run0 0 0 5 9 (-43597959896895) true).map Grid.toRows)
private def box27516_9_gram67_right : Option (Grid 12) := box27516_9_gram67_rightRows.map Grid.ofRows
private theorem box27516_9_gram67_right_eq : splitChild? row27516Orientation.signs box27516_9_gram67_run0 0 0 5 9 (-43597959896895) true = box27516_9_gram67_right := by decide +kernel

private def box27516_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram67_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_9_gram68_run0 : Option (Grid 12) := box27516_9_gram68_run0Rows.map Grid.ofRows
private theorem box27516_9_gram68_run0_eq : (box27516_9_gram67_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_9_gram68_run0 := by decide +kernel

private theorem box27516_9_gram68_run : box27516_9_gram67_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_9_gram68_run0 :=
  box27516_9_gram68_run0_eq

private def box27516_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram68_run0 0 0 1 9 (148713630934849) false).map Grid.toRows)
private def box27516_9_gram68_left : Option (Grid 12) := box27516_9_gram68_leftRows.map Grid.ofRows
private theorem box27516_9_gram68_left_eq : splitChild? row27516Orientation.signs box27516_9_gram68_run0 0 0 1 9 (148713630934849) false = box27516_9_gram68_left := by decide +kernel

private def box27516_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram68_run0 0 0 1 9 (148713630934849) true).map Grid.toRows)
private def box27516_9_gram68_right : Option (Grid 12) := box27516_9_gram68_rightRows.map Grid.ofRows
private theorem box27516_9_gram68_right_eq : splitChild? row27516Orientation.signs box27516_9_gram68_run0 0 0 1 9 (148713630934849) true = box27516_9_gram68_right := by decide +kernel

private def box27516_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram68_left.bind (run row27516Orientation.signs 32 0x6510509885a787a565b3809390616031632160218790759032702160974061206310321075a860947062874196414031602187902160974076407340612063946094706280914381734180314031602171902160764061206094819343919031))).map Grid.toRows)
private def box27516_9_gram69_run0 : Option (Grid 12) := box27516_9_gram69_run0Rows.map Grid.ofRows
private theorem box27516_9_gram69_run0_eq : (box27516_9_gram68_left.bind (run row27516Orientation.signs 32 0x6510509885a787a565b3809390616031632160218790759032702160974061206310321075a860947062874196414031602187902160974076407340612063946094706280914381734180314031602171902160764061206094819343919031)) = box27516_9_gram69_run0 := by decide +kernel

private def box27516_9_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram69_run0.bind (run row27516Orientation.signs 16 0x6510509885a787a565b380939061603163216021879075903270216097406120))).map Grid.toRows)
private def box27516_9_gram69_run32 : Option (Grid 12) := box27516_9_gram69_run32Rows.map Grid.ofRows
private theorem box27516_9_gram69_run32_eq : (box27516_9_gram69_run0.bind (run row27516Orientation.signs 16 0x6510509885a787a565b380939061603163216021879075903270216097406120)) = box27516_9_gram69_run32 := by decide +kernel

private theorem box27516_9_gram69_run : box27516_9_gram68_left.bind (run row27516Orientation.signs 48 0x6510509885a787a565b3809390616031632160218790759032702160974061206310321075a860947062874196414031602187902160974076407340612063946094706280914381734180314031602171902160764061206094819343919031) = box27516_9_gram69_run32 :=
  run_from_eq row27516Orientation.signs 32 16 0x6510509885a787a565b3809390616031632160218790759032702160974061206310321075a860947062874196414031602187902160974076407340612063946094706280914381734180314031602171902160764061206094819343919031 box27516_9_gram69_run0_eq (box27516_9_gram69_run32_eq)

def box27516_9_gram69 : Tree 12 := .close 48 0x6510509885a787a565b3809390616031632160218790759032702160974061206310321075a860947062874196414031602187902160974076407340612063946094706280914381734180314031602171902160764061206094819343919031
private theorem box27516_9_gram69_checked : box27516_9_gram69.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram68_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram69_run (by decide +kernel)

private def box27516_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram68_right.bind (run row27516Orientation.signs 9 0x61206094408180318493819396b143919031))).map Grid.toRows)
private def box27516_9_gram70_run0 : Option (Grid 12) := box27516_9_gram70_run0Rows.map Grid.ofRows
private theorem box27516_9_gram70_run0_eq : (box27516_9_gram68_right.bind (run row27516Orientation.signs 9 0x61206094408180318493819396b143919031)) = box27516_9_gram70_run0 := by decide +kernel

private theorem box27516_9_gram70_run : box27516_9_gram68_right.bind (run row27516Orientation.signs 9 0x61206094408180318493819396b143919031) = box27516_9_gram70_run0 :=
  box27516_9_gram70_run0_eq

def box27516_9_gram70 : Tree 12 := .close 9 0x61206094408180318493819396b143919031
private theorem box27516_9_gram70_checked : box27516_9_gram70.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram68_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram70_run (by decide +kernel)

def box27516_9_gram68 : Tree 12 := .split 1 0x8593 1 9 (148713630934849) box27516_9_gram69 box27516_9_gram70
private theorem box27516_9_gram68_checked : box27516_9_gram68.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram67_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram68_run box27516_9_gram68_left_eq box27516_9_gram68_right_eq box27516_9_gram69_checked box27516_9_gram70_checked

private def box27516_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram67_right.bind (run row27516Orientation.signs 3 0x859385b953b9))).map Grid.toRows)
private def box27516_9_gram71_run0 : Option (Grid 12) := box27516_9_gram71_run0Rows.map Grid.ofRows
private theorem box27516_9_gram71_run0_eq : (box27516_9_gram67_right.bind (run row27516Orientation.signs 3 0x859385b953b9)) = box27516_9_gram71_run0 := by decide +kernel

private theorem box27516_9_gram71_run : box27516_9_gram67_right.bind (run row27516Orientation.signs 3 0x859385b953b9) = box27516_9_gram71_run0 :=
  box27516_9_gram71_run0_eq

private def box27516_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram71_run0 0 0 1 9 (148713630934849) false).map Grid.toRows)
private def box27516_9_gram71_left : Option (Grid 12) := box27516_9_gram71_leftRows.map Grid.ofRows
private theorem box27516_9_gram71_left_eq : splitChild? row27516Orientation.signs box27516_9_gram71_run0 0 0 1 9 (148713630934849) false = box27516_9_gram71_left := by decide +kernel

private def box27516_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_9_gram71_run0 0 0 1 9 (148713630934849) true).map Grid.toRows)
private def box27516_9_gram71_right : Option (Grid 12) := box27516_9_gram71_rightRows.map Grid.ofRows
private theorem box27516_9_gram71_right_eq : splitChild? row27516Orientation.signs box27516_9_gram71_run0 0 0 1 9 (148713630934849) true = box27516_9_gram71_right := by decide +kernel

private def box27516_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram71_left.bind (run row27516Orientation.signs 28 0x9075706275909740764075a885a787a56094706285414031879075905490764075a860948493819380938043549143915091874190317190))).map Grid.toRows)
private def box27516_9_gram72_run0 : Option (Grid 12) := box27516_9_gram72_run0Rows.map Grid.ofRows
private theorem box27516_9_gram72_run0_eq : (box27516_9_gram71_left.bind (run row27516Orientation.signs 28 0x9075706275909740764075a885a787a56094706285414031879075905490764075a860948493819380938043549143915091874190317190)) = box27516_9_gram72_run0 := by decide +kernel

private theorem box27516_9_gram72_run : box27516_9_gram71_left.bind (run row27516Orientation.signs 28 0x9075706275909740764075a885a787a56094706285414031879075905490764075a860948493819380938043549143915091874190317190) = box27516_9_gram72_run0 :=
  box27516_9_gram72_run0_eq

def box27516_9_gram72 : Tree 12 := .close 28 0x9075706275909740764075a885a787a56094706285414031879075905490764075a860948493819380938043549143915091874190317190
private theorem box27516_9_gram72_checked : box27516_9_gram72.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram71_left = true :=
  Tree.checkToFrom_close_eq box27516_9_gram72_run (by decide +kernel)

private def box27516_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram71_right.bind (run row27516Orientation.signs 10 0x612060944081803184908193804396b143919031))).map Grid.toRows)
private def box27516_9_gram73_run0 : Option (Grid 12) := box27516_9_gram73_run0Rows.map Grid.ofRows
private theorem box27516_9_gram73_run0_eq : (box27516_9_gram71_right.bind (run row27516Orientation.signs 10 0x612060944081803184908193804396b143919031)) = box27516_9_gram73_run0 := by decide +kernel

private theorem box27516_9_gram73_run : box27516_9_gram71_right.bind (run row27516Orientation.signs 10 0x612060944081803184908193804396b143919031) = box27516_9_gram73_run0 :=
  box27516_9_gram73_run0_eq

def box27516_9_gram73 : Tree 12 := .close 10 0x612060944081803184908193804396b143919031
private theorem box27516_9_gram73_checked : box27516_9_gram73.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram71_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram73_run (by decide +kernel)

def box27516_9_gram71 : Tree 12 := .split 3 0x859385b953b9 1 9 (148713630934849) box27516_9_gram72 box27516_9_gram73
private theorem box27516_9_gram71_checked : box27516_9_gram71.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram67_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram71_run box27516_9_gram71_left_eq box27516_9_gram71_right_eq box27516_9_gram72_checked box27516_9_gram73_checked

def box27516_9_gram67 : Tree 12 := .split 11 0x87907062764060944031438181938043439180919031 5 9 (-43597959896895) box27516_9_gram68 box27516_9_gram71
private theorem box27516_9_gram67_checked : box27516_9_gram67.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram66_left = true :=
  Tree.checkToFrom_split_eq box27516_9_gram67_run box27516_9_gram67_left_eq box27516_9_gram67_right_eq box27516_9_gram68_checked box27516_9_gram71_checked

private def box27516_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_9_gram66_right.bind (run row27516Orientation.signs 25 0x321021b621b332b1b26121606120b210321060944081b031803184902160b195609481938093804396b14391b09195319031))).map Grid.toRows)
private def box27516_9_gram74_run0 : Option (Grid 12) := box27516_9_gram74_run0Rows.map Grid.ofRows
private theorem box27516_9_gram74_run0_eq : (box27516_9_gram66_right.bind (run row27516Orientation.signs 25 0x321021b621b332b1b26121606120b210321060944081b031803184902160b195609481938093804396b14391b09195319031)) = box27516_9_gram74_run0 := by decide +kernel

private theorem box27516_9_gram74_run : box27516_9_gram66_right.bind (run row27516Orientation.signs 25 0x321021b621b332b1b26121606120b210321060944081b031803184902160b195609481938093804396b14391b09195319031) = box27516_9_gram74_run0 :=
  box27516_9_gram74_run0_eq

def box27516_9_gram74 : Tree 12 := .close 25 0x321021b621b332b1b26121606120b210321060944081b031803184902160b195609481938093804396b14391b09195319031
private theorem box27516_9_gram74_checked : box27516_9_gram74.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box27516_9_gram74_run (by decide +kernel)

def box27516_9_gram66 : Tree 12 := .split 0 0x0 1 9 (167951523250564) box27516_9_gram67 box27516_9_gram74
private theorem box27516_9_gram66_checked : box27516_9_gram66.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram62_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram66_run box27516_9_gram66_left_eq box27516_9_gram66_right_eq box27516_9_gram67_checked box27516_9_gram74_checked

def box27516_9_gram62 : Tree 12 := .split 1 0x96b1 5 9 (-63878512931875) box27516_9_gram63 box27516_9_gram66
private theorem box27516_9_gram62_checked : box27516_9_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram62_run box27516_9_gram62_left_eq box27516_9_gram62_right_eq box27516_9_gram63_checked box27516_9_gram66_checked

def box27516_9_gram20 : Tree 12 := .split 0 0x0 1 9 (129475738619135) box27516_9_gram21 box27516_9_gram62
theorem box27516_9_gram20_checked : box27516_9_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_9_gram20_run box27516_9_gram20_left_eq box27516_9_gram20_right_eq box27516_9_gram21_checked box27516_9_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
