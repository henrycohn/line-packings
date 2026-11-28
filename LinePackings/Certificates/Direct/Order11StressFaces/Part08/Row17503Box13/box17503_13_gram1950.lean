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
private def box17503_13_gram1950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1949_left.bind (run row17503Orientation.signs 5 0x9183938190419183a371))).map Grid.toRows)
private def box17503_13_gram1950_run0 : Option (Grid 11) := box17503_13_gram1950_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1950_run0_eq : (box17503_13_gram1949_left.bind (run row17503Orientation.signs 5 0x9183938190419183a371)) = box17503_13_gram1950_run0 := by decide +kernel

private theorem box17503_13_gram1950_run : box17503_13_gram1949_left.bind (run row17503Orientation.signs 5 0x9183938190419183a371) = box17503_13_gram1950_run0 :=
  box17503_13_gram1950_run0_eq

private def box17503_13_gram1950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1950_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram1950_left : Option (Grid 11) := box17503_13_gram1950_leftRows.map Grid.ofRows
private theorem box17503_13_gram1950_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1950_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram1950_left := by decide +kernel

private def box17503_13_gram1950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1950_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram1950_right : Option (Grid 11) := box17503_13_gram1950_rightRows.map Grid.ofRows
private theorem box17503_13_gram1950_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1950_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram1950_right := by decide +kernel

private theorem box17503_13_gram1951_run : box17503_13_gram1950_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1950_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1950_left

private def box17503_13_gram1951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1950_left 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1951_left : Option (Grid 11) := box17503_13_gram1951_leftRows.map Grid.ofRows
private theorem box17503_13_gram1951_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1950_left 0 0 1 8 (188213684013902) false = box17503_13_gram1951_left := by decide +kernel

private def box17503_13_gram1951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1950_left 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1951_right : Option (Grid 11) := box17503_13_gram1951_rightRows.map Grid.ofRows
private theorem box17503_13_gram1951_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1950_left 0 0 1 8 (188213684013902) true = box17503_13_gram1951_right := by decide +kernel

private def box17503_13_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1951_left.bind (run row17503Orientation.signs 5 0x87a3a381938143818031))).map Grid.toRows)
private def box17503_13_gram1952_run0 : Option (Grid 11) := box17503_13_gram1952_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1952_run0_eq : (box17503_13_gram1951_left.bind (run row17503Orientation.signs 5 0x87a3a381938143818031)) = box17503_13_gram1952_run0 := by decide +kernel

private theorem box17503_13_gram1952_run : box17503_13_gram1951_left.bind (run row17503Orientation.signs 5 0x87a3a381938143818031) = box17503_13_gram1952_run0 :=
  box17503_13_gram1952_run0_eq

private def box17503_13_gram1952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1952_run0 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1952_left : Option (Grid 11) := box17503_13_gram1952_leftRows.map Grid.ofRows
private theorem box17503_13_gram1952_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1952_run0 0 0 1 10 (132157911031555) false = box17503_13_gram1952_left := by decide +kernel

private def box17503_13_gram1952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1952_run0 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1952_right : Option (Grid 11) := box17503_13_gram1952_rightRows.map Grid.ofRows
private theorem box17503_13_gram1952_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1952_run0 0 0 1 10 (132157911031555) true = box17503_13_gram1952_right := by decide +kernel

private def box17503_13_gram1953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1952_left.bind (run row17503Orientation.signs 8 0x93a891a8a941213091a8325491834251a941213093a891a832544251a94121303254918393a84251a941918393a854a1a94153a851a843989184918387a184a1a381))).map Grid.toRows)
private def box17503_13_gram1953_run0 : Option (Grid 11) := box17503_13_gram1953_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1953_run0_eq : (box17503_13_gram1952_left.bind (run row17503Orientation.signs 8 0x93a891a8a941213091a8325491834251a941213093a891a832544251a94121303254918393a84251a941918393a854a1a94153a851a843989184918387a184a1a381)) = box17503_13_gram1953_run0 := by decide +kernel

private def box17503_13_gram1953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1953_run0.bind (run row17503Orientation.signs 8 0x93a891a8a941213091a8325491834251a941213093a891a832544251a94121303254918393a84251a941918393a854a1a941))).map Grid.toRows)
private def box17503_13_gram1953_run8 : Option (Grid 11) := box17503_13_gram1953_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1953_run8_eq : (box17503_13_gram1953_run0.bind (run row17503Orientation.signs 8 0x93a891a8a941213091a8325491834251a941213093a891a832544251a94121303254918393a84251a941918393a854a1a941)) = box17503_13_gram1953_run8 := by decide +kernel

private def box17503_13_gram1953_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1953_run8.bind (run row17503Orientation.signs 8 0x93a891a8a941213091a8325491834251a941213093a891a832544251a94121303254))).map Grid.toRows)
private def box17503_13_gram1953_run16 : Option (Grid 11) := box17503_13_gram1953_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1953_run16_eq : (box17503_13_gram1953_run8.bind (run row17503Orientation.signs 8 0x93a891a8a941213091a8325491834251a941213093a891a832544251a94121303254)) = box17503_13_gram1953_run16 := by decide +kernel

private def box17503_13_gram1953_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1953_run16.bind (run row17503Orientation.signs 8 0x93a891a8a941213091a8325491834251a941))).map Grid.toRows)
private def box17503_13_gram1953_run24 : Option (Grid 11) := box17503_13_gram1953_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1953_run24_eq : (box17503_13_gram1953_run16.bind (run row17503Orientation.signs 8 0x93a891a8a941213091a8325491834251a941)) = box17503_13_gram1953_run24 := by decide +kernel

private def box17503_13_gram1953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1953_run24.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_13_gram1953_run32 : Option (Grid 11) := box17503_13_gram1953_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1953_run32_eq : (box17503_13_gram1953_run24.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_13_gram1953_run32 := by decide +kernel

private theorem box17503_13_gram1953_run : box17503_13_gram1952_left.bind (run row17503Orientation.signs 33 0x93a891a8a941213091a8325491834251a941213093a891a832544251a94121303254918393a84251a941918393a854a1a94153a851a843989184918387a184a1a381) = box17503_13_gram1953_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x93a891a8a941213091a8325491834251a941213093a891a832544251a94121303254918393a84251a941918393a854a1a94153a851a843989184918387a184a1a381 box17503_13_gram1953_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x93a891a8a941213091a8325491834251a941213093a891a832544251a94121303254918393a84251a941918393a854a1a941 box17503_13_gram1953_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x93a891a8a941213091a8325491834251a941213093a891a832544251a94121303254 box17503_13_gram1953_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x93a891a8a941213091a8325491834251a941 box17503_13_gram1953_run24_eq (box17503_13_gram1953_run32_eq))))

private def box17503_13_gram1953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1953_run32 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram1953_left : Option (Grid 11) := box17503_13_gram1953_leftRows.map Grid.ofRows
private theorem box17503_13_gram1953_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1953_run32 0 0 8 10 (-20757655685272) false = box17503_13_gram1953_left := by decide +kernel

private def box17503_13_gram1953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1953_run32 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram1953_right : Option (Grid 11) := box17503_13_gram1953_rightRows.map Grid.ofRows
private theorem box17503_13_gram1953_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1953_run32 0 0 8 10 (-20757655685272) true = box17503_13_gram1953_right := by decide +kernel

private def box17503_13_gram1954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1953_left.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941954182a097a891a83254918354a14381a2514251a94195a893a853a891a851a870a8a285918384a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1954_run0 : Option (Grid 11) := box17503_13_gram1954_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1954_run0_eq : (box17503_13_gram1953_left.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941954182a097a891a83254918354a14381a2514251a94195a893a853a891a851a870a8a285918384a140a1a381a081a941)) = box17503_13_gram1954_run0 := by decide +kernel

private def box17503_13_gram1954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1954_run0.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941954182a097a891a83254918354a14381a2514251a94195a893a853a891a851a8))).map Grid.toRows)
private def box17503_13_gram1954_run8 : Option (Grid 11) := box17503_13_gram1954_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1954_run8_eq : (box17503_13_gram1954_run0.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941954182a097a891a83254918354a14381a2514251a94195a893a853a891a851a8)) = box17503_13_gram1954_run8 := by decide +kernel

private def box17503_13_gram1954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1954_run8.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941954182a097a891a83254918354a14381))).map Grid.toRows)
private def box17503_13_gram1954_run16 : Option (Grid 11) := box17503_13_gram1954_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1954_run16_eq : (box17503_13_gram1954_run8.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941954182a097a891a83254918354a14381)) = box17503_13_gram1954_run16 := by decide +kernel

private def box17503_13_gram1954_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1954_run16.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941))).map Grid.toRows)
private def box17503_13_gram1954_run24 : Option (Grid 11) := box17503_13_gram1954_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1954_run24_eq : (box17503_13_gram1954_run16.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941)) = box17503_13_gram1954_run24 := by decide +kernel

private def box17503_13_gram1954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1954_run24.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a891836072))).map Grid.toRows)
private def box17503_13_gram1954_run32 : Option (Grid 11) := box17503_13_gram1954_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1954_run32_eq : (box17503_13_gram1954_run24.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a891836072)) = box17503_13_gram1954_run32 := by decide +kernel

private def box17503_13_gram1954_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1954_run32.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_13_gram1954_run40 : Option (Grid 11) := box17503_13_gram1954_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1954_run40_eq : (box17503_13_gram1954_run32.bind (run row17503Orientation.signs 1 0x8410)) = box17503_13_gram1954_run40 := by decide +kernel

private theorem box17503_13_gram1954_run : box17503_13_gram1953_left.bind (run row17503Orientation.signs 41 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941954182a097a891a83254918354a14381a2514251a94195a893a853a891a851a870a8a285918384a140a1a381a081a941) = box17503_13_gram1954_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941954182a097a891a83254918354a14381a2514251a94195a893a853a891a851a870a8a285918384a140a1a381a081a941 box17503_13_gram1954_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941954182a097a891a83254918354a14381a2514251a94195a893a853a891a851a8 box17503_13_gram1954_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941954182a097a891a83254918354a14381 box17503_13_gram1954_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941 box17503_13_gram1954_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x84104098906292519541213091a891836072 box17503_13_gram1954_run32_eq (box17503_13_gram1954_run40_eq)))))

def box17503_13_gram1954 : Tree 11 := .close 41 0x84104098906292519541213091a891836072a941324093a891a8729692854251a941954182a097a891a83254918354a14381a2514251a94195a893a853a891a851a870a8a285918384a140a1a381a081a941
private theorem box17503_13_gram1954_checked : box17503_13_gram1954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1953_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1954_run (by decide +kernel)

private def box17503_13_gram1955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1953_right.bind (run row17503Orientation.signs 8 0x431040989062925195419231213095a891a832546054918354a1a98165714251403175a893a853a851a850a84398619884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1955_run0 : Option (Grid 11) := box17503_13_gram1955_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1955_run0_eq : (box17503_13_gram1953_right.bind (run row17503Orientation.signs 8 0x431040989062925195419231213095a891a832546054918354a1a98165714251403175a893a853a851a850a84398619884a1a381a081)) = box17503_13_gram1955_run0 := by decide +kernel

private def box17503_13_gram1955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1955_run0.bind (run row17503Orientation.signs 8 0x431040989062925195419231213095a891a832546054918354a1a98165714251403175a893a8))).map Grid.toRows)
private def box17503_13_gram1955_run8 : Option (Grid 11) := box17503_13_gram1955_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1955_run8_eq : (box17503_13_gram1955_run0.bind (run row17503Orientation.signs 8 0x431040989062925195419231213095a891a832546054918354a1a98165714251403175a893a8)) = box17503_13_gram1955_run8 := by decide +kernel

private def box17503_13_gram1955_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1955_run8.bind (run row17503Orientation.signs 8 0x431040989062925195419231213095a891a832546054))).map Grid.toRows)
private def box17503_13_gram1955_run16 : Option (Grid 11) := box17503_13_gram1955_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1955_run16_eq : (box17503_13_gram1955_run8.bind (run row17503Orientation.signs 8 0x431040989062925195419231213095a891a832546054)) = box17503_13_gram1955_run16 := by decide +kernel

private def box17503_13_gram1955_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1955_run16.bind (run row17503Orientation.signs 3 0x431040989062))).map Grid.toRows)
private def box17503_13_gram1955_run24 : Option (Grid 11) := box17503_13_gram1955_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1955_run24_eq : (box17503_13_gram1955_run16.bind (run row17503Orientation.signs 3 0x431040989062)) = box17503_13_gram1955_run24 := by decide +kernel

private theorem box17503_13_gram1955_run : box17503_13_gram1953_right.bind (run row17503Orientation.signs 27 0x431040989062925195419231213095a891a832546054918354a1a98165714251403175a893a853a851a850a84398619884a1a381a081) = box17503_13_gram1955_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x431040989062925195419231213095a891a832546054918354a1a98165714251403175a893a853a851a850a84398619884a1a381a081 box17503_13_gram1955_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x431040989062925195419231213095a891a832546054918354a1a98165714251403175a893a8 box17503_13_gram1955_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x431040989062925195419231213095a891a832546054 box17503_13_gram1955_run16_eq (box17503_13_gram1955_run24_eq)))

def box17503_13_gram1955 : Tree 11 := .close 27 0x431040989062925195419231213095a891a832546054918354a1a98165714251403175a893a853a851a850a84398619884a1a381a081
private theorem box17503_13_gram1955_checked : box17503_13_gram1955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1953_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1955_run (by decide +kernel)

def box17503_13_gram1953 : Tree 11 := .split 33 0x93a891a8a941213091a8325491834251a941213093a891a832544251a94121303254918393a84251a941918393a854a1a94153a851a843989184918387a184a1a381 8 10 (-20757655685272) box17503_13_gram1954 box17503_13_gram1955
private theorem box17503_13_gram1953_checked : box17503_13_gram1953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1952_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1953_run box17503_13_gram1953_left_eq box17503_13_gram1953_right_eq box17503_13_gram1954_checked box17503_13_gram1955_checked

private def box17503_13_gram1956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1952_right.bind (run row17503Orientation.signs 8 0x93a891a89183a941213093a891a832544251a9412130325491834251213093a832544251a941918354a1438193a853a851a8439851a4918484a1a381a941))).map Grid.toRows)
private def box17503_13_gram1956_run0 : Option (Grid 11) := box17503_13_gram1956_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1956_run0_eq : (box17503_13_gram1952_right.bind (run row17503Orientation.signs 8 0x93a891a89183a941213093a891a832544251a9412130325491834251213093a832544251a941918354a1438193a853a851a8439851a4918484a1a381a941)) = box17503_13_gram1956_run0 := by decide +kernel

private def box17503_13_gram1956_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1956_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a941213093a891a832544251a9412130325491834251213093a832544251a941918354a1438193a8))).map Grid.toRows)
private def box17503_13_gram1956_run8 : Option (Grid 11) := box17503_13_gram1956_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1956_run8_eq : (box17503_13_gram1956_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a941213093a891a832544251a9412130325491834251213093a832544251a941918354a1438193a8)) = box17503_13_gram1956_run8 := by decide +kernel

private def box17503_13_gram1956_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1956_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a941213093a891a832544251a94121303254918342512130))).map Grid.toRows)
private def box17503_13_gram1956_run16 : Option (Grid 11) := box17503_13_gram1956_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1956_run16_eq : (box17503_13_gram1956_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a941213093a891a832544251a94121303254918342512130)) = box17503_13_gram1956_run16 := by decide +kernel

private def box17503_13_gram1956_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1956_run16.bind (run row17503Orientation.signs 7 0x93a891a89183a941213093a891a8))).map Grid.toRows)
private def box17503_13_gram1956_run24 : Option (Grid 11) := box17503_13_gram1956_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1956_run24_eq : (box17503_13_gram1956_run16.bind (run row17503Orientation.signs 7 0x93a891a89183a941213093a891a8)) = box17503_13_gram1956_run24 := by decide +kernel

private theorem box17503_13_gram1956_run : box17503_13_gram1952_right.bind (run row17503Orientation.signs 31 0x93a891a89183a941213093a891a832544251a9412130325491834251213093a832544251a941918354a1438193a853a851a8439851a4918484a1a381a941) = box17503_13_gram1956_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x93a891a89183a941213093a891a832544251a9412130325491834251213093a832544251a941918354a1438193a853a851a8439851a4918484a1a381a941 box17503_13_gram1956_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x93a891a89183a941213093a891a832544251a9412130325491834251213093a832544251a941918354a1438193a8 box17503_13_gram1956_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x93a891a89183a941213093a891a832544251a94121303254918342512130 box17503_13_gram1956_run16_eq (box17503_13_gram1956_run24_eq)))

private def box17503_13_gram1956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1956_run24 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram1956_left : Option (Grid 11) := box17503_13_gram1956_leftRows.map Grid.ofRows
private theorem box17503_13_gram1956_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1956_run24 0 0 8 10 (-20757655685272) false = box17503_13_gram1956_left := by decide +kernel

private def box17503_13_gram1956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1956_run24 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram1956_right : Option (Grid 11) := box17503_13_gram1956_rightRows.map Grid.ofRows
private theorem box17503_13_gram1956_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1956_run24 0 0 8 10 (-20757655685272) true = box17503_13_gram1956_right := by decide +kernel

private def box17503_13_gram1957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1956_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285918487a3918384a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1957_run0 : Option (Grid 11) := box17503_13_gram1957_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1957_run0_eq : (box17503_13_gram1956_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285918487a3918384a140a1a381a081a941)) = box17503_13_gram1957_run0 := by decide +kernel

private def box17503_13_gram1957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1957_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285))).map Grid.toRows)
private def box17503_13_gram1957_run8 : Option (Grid 11) := box17503_13_gram1957_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1957_run8_eq : (box17503_13_gram1957_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285)) = box17503_13_gram1957_run8 := by decide +kernel

private def box17503_13_gram1957_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1957_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285a94182a097a89183954354a14381a251))).map Grid.toRows)
private def box17503_13_gram1957_run16 : Option (Grid 11) := box17503_13_gram1957_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1957_run16_eq : (box17503_13_gram1957_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285a94182a097a89183954354a14381a251)) = box17503_13_gram1957_run16 := by decide +kernel

private def box17503_13_gram1957_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1957_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285))).map Grid.toRows)
private def box17503_13_gram1957_run24 : Option (Grid 11) := box17503_13_gram1957_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1957_run24_eq : (box17503_13_gram1957_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285)) = box17503_13_gram1957_run24 := by decide +kernel

private def box17503_13_gram1957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1957_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a8))).map Grid.toRows)
private def box17503_13_gram1957_run32 : Option (Grid 11) := box17503_13_gram1957_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1957_run32_eq : (box17503_13_gram1957_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a8)) = box17503_13_gram1957_run32 := by decide +kernel

private def box17503_13_gram1957_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1957_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a290a980958091802150))).map Grid.toRows)
private def box17503_13_gram1957_run40 : Option (Grid 11) := box17503_13_gram1957_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1957_run40_eq : (box17503_13_gram1957_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a290a980958091802150)) = box17503_13_gram1957_run40 := by decide +kernel

private def box17503_13_gram1957_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1957_run40.bind (run row17503Orientation.signs 5 0x905292a190a150a1a251))).map Grid.toRows)
private def box17503_13_gram1957_run48 : Option (Grid 11) := box17503_13_gram1957_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1957_run48_eq : (box17503_13_gram1957_run40.bind (run row17503Orientation.signs 5 0x905292a190a150a1a251)) = box17503_13_gram1957_run48 := by decide +kernel

private theorem box17503_13_gram1957_run : box17503_13_gram1956_left.bind (run row17503Orientation.signs 53 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285918487a3918384a140a1a381a081a941) = box17503_13_gram1957_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285918487a3918384a140a1a381a081a941 box17503_13_gram1957_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285 box17503_13_gram1957_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285a94182a097a89183954354a14381a251 box17503_13_gram1957_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285 box17503_13_gram1957_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a8 box17503_13_gram1957_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a190a150a1a251a9419541a041a290a980958091802150 box17503_13_gram1957_run40_eq (box17503_13_gram1957_run48_eq))))))

def box17503_13_gram1957 : Tree 11 := .close 53 0x905292a190a150a1a251a9419541a041a290a980958091802150a94091a850a8a09840989062a94191a890a891836072a94193a891a872969285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285918487a3918384a140a1a381a081a941
private theorem box17503_13_gram1957_checked : box17503_13_gram1957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1956_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1957_run (by decide +kernel)

private def box17503_13_gram1958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1956_right.bind (run row17503Orientation.signs 8 0x304140989062925195419231213091a890a832546054918354a165714251a94195a875a893a853a891a851a850a8439887a3918384a140a1a381a081a9416120))).map Grid.toRows)
private def box17503_13_gram1958_run0 : Option (Grid 11) := box17503_13_gram1958_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1958_run0_eq : (box17503_13_gram1956_right.bind (run row17503Orientation.signs 8 0x304140989062925195419231213091a890a832546054918354a165714251a94195a875a893a853a891a851a850a8439887a3918384a140a1a381a081a9416120)) = box17503_13_gram1958_run0 := by decide +kernel

private def box17503_13_gram1958_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1958_run0.bind (run row17503Orientation.signs 8 0x304140989062925195419231213091a890a832546054918354a165714251a94195a875a893a853a891a851a850a84398))).map Grid.toRows)
private def box17503_13_gram1958_run8 : Option (Grid 11) := box17503_13_gram1958_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1958_run8_eq : (box17503_13_gram1958_run0.bind (run row17503Orientation.signs 8 0x304140989062925195419231213091a890a832546054918354a165714251a94195a875a893a853a891a851a850a84398)) = box17503_13_gram1958_run8 := by decide +kernel

private def box17503_13_gram1958_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1958_run8.bind (run row17503Orientation.signs 8 0x304140989062925195419231213091a890a832546054918354a165714251a941))).map Grid.toRows)
private def box17503_13_gram1958_run16 : Option (Grid 11) := box17503_13_gram1958_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1958_run16_eq : (box17503_13_gram1958_run8.bind (run row17503Orientation.signs 8 0x304140989062925195419231213091a890a832546054918354a165714251a941)) = box17503_13_gram1958_run16 := by decide +kernel

private def box17503_13_gram1958_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1958_run16.bind (run row17503Orientation.signs 8 0x304140989062925195419231213091a8))).map Grid.toRows)
private def box17503_13_gram1958_run24 : Option (Grid 11) := box17503_13_gram1958_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1958_run24_eq : (box17503_13_gram1958_run16.bind (run row17503Orientation.signs 8 0x304140989062925195419231213091a8)) = box17503_13_gram1958_run24 := by decide +kernel

private theorem box17503_13_gram1958_run : box17503_13_gram1956_right.bind (run row17503Orientation.signs 32 0x304140989062925195419231213091a890a832546054918354a165714251a94195a875a893a853a891a851a850a8439887a3918384a140a1a381a081a9416120) = box17503_13_gram1958_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x304140989062925195419231213091a890a832546054918354a165714251a94195a875a893a853a891a851a850a8439887a3918384a140a1a381a081a9416120 box17503_13_gram1958_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x304140989062925195419231213091a890a832546054918354a165714251a94195a875a893a853a891a851a850a84398 box17503_13_gram1958_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x304140989062925195419231213091a890a832546054918354a165714251a941 box17503_13_gram1958_run16_eq (box17503_13_gram1958_run24_eq)))

def box17503_13_gram1958 : Tree 11 := .close 32 0x304140989062925195419231213091a890a832546054918354a165714251a94195a875a893a853a891a851a850a8439887a3918384a140a1a381a081a9416120
private theorem box17503_13_gram1958_checked : box17503_13_gram1958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1956_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1958_run (by decide +kernel)

def box17503_13_gram1956 : Tree 11 := .split 31 0x93a891a89183a941213093a891a832544251a9412130325491834251213093a832544251a941918354a1438193a853a851a8439851a4918484a1a381a941 8 10 (-20757655685272) box17503_13_gram1957 box17503_13_gram1958
private theorem box17503_13_gram1956_checked : box17503_13_gram1956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1952_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1956_run box17503_13_gram1956_left_eq box17503_13_gram1956_right_eq box17503_13_gram1957_checked box17503_13_gram1958_checked

def box17503_13_gram1952 : Tree 11 := .split 5 0x87a3a381938143818031 1 10 (132157911031555) box17503_13_gram1953 box17503_13_gram1956
private theorem box17503_13_gram1952_checked : box17503_13_gram1952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1951_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1952_run box17503_13_gram1952_left_eq box17503_13_gram1952_right_eq box17503_13_gram1953_checked box17503_13_gram1956_checked

private def box17503_13_gram1959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1951_right.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_13_gram1959_run0 : Option (Grid 11) := box17503_13_gram1959_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1959_run0_eq : (box17503_13_gram1951_right.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_13_gram1959_run0 := by decide +kernel

private theorem box17503_13_gram1959_run : box17503_13_gram1951_right.bind (run row17503Orientation.signs 2 0x93818031) = box17503_13_gram1959_run0 :=
  box17503_13_gram1959_run0_eq

private def box17503_13_gram1959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1959_run0 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1959_left : Option (Grid 11) := box17503_13_gram1959_leftRows.map Grid.ofRows
private theorem box17503_13_gram1959_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1959_run0 0 0 1 10 (132157911031555) false = box17503_13_gram1959_left := by decide +kernel

private def box17503_13_gram1959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1959_run0 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1959_right : Option (Grid 11) := box17503_13_gram1959_rightRows.map Grid.ofRows
private theorem box17503_13_gram1959_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1959_run0 0 0 1 10 (132157911031555) true = box17503_13_gram1959_right := by decide +kernel

private def box17503_13_gram1960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1959_left.bind (run row17503Orientation.signs 8 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a94193a891a891834251a94193a891a89183a94193a891a8a941918393a887a154a1a94153a851a8439887a3918384a1a381))).map Grid.toRows)
private def box17503_13_gram1960_run0 : Option (Grid 11) := box17503_13_gram1960_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1960_run0_eq : (box17503_13_gram1959_left.bind (run row17503Orientation.signs 8 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a94193a891a891834251a94193a891a89183a94193a891a8a941918393a887a154a1a94153a851a8439887a3918384a1a381)) = box17503_13_gram1960_run0 := by decide +kernel

private def box17503_13_gram1960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1960_run0.bind (run row17503Orientation.signs 8 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a94193a891a891834251a94193a891a89183a94193a891a8a941918393a887a154a1))).map Grid.toRows)
private def box17503_13_gram1960_run8 : Option (Grid 11) := box17503_13_gram1960_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1960_run8_eq : (box17503_13_gram1960_run0.bind (run row17503Orientation.signs 8 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a94193a891a891834251a94193a891a89183a94193a891a8a941918393a887a154a1)) = box17503_13_gram1960_run8 := by decide +kernel

private def box17503_13_gram1960_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1960_run8.bind (run row17503Orientation.signs 8 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a94193a891a891834251a94193a891a89183))).map Grid.toRows)
private def box17503_13_gram1960_run16 : Option (Grid 11) := box17503_13_gram1960_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1960_run16_eq : (box17503_13_gram1960_run8.bind (run row17503Orientation.signs 8 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a94193a891a891834251a94193a891a89183)) = box17503_13_gram1960_run16 := by decide +kernel

private def box17503_13_gram1960_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1960_run16.bind (run row17503Orientation.signs 8 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a941))).map Grid.toRows)
private def box17503_13_gram1960_run24 : Option (Grid 11) := box17503_13_gram1960_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1960_run24_eq : (box17503_13_gram1960_run16.bind (run row17503Orientation.signs 8 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a941)) = box17503_13_gram1960_run24 := by decide +kernel

private def box17503_13_gram1960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1960_run24.bind (run row17503Orientation.signs 8 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941))).map Grid.toRows)
private def box17503_13_gram1960_run32 : Option (Grid 11) := box17503_13_gram1960_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1960_run32_eq : (box17503_13_gram1960_run24.bind (run row17503Orientation.signs 8 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941)) = box17503_13_gram1960_run32 := by decide +kernel

private def box17503_13_gram1960_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1960_run32.bind (run row17503Orientation.signs 8 0x64a993a891a83254849343814251a9412130))).map Grid.toRows)
private def box17503_13_gram1960_run40 : Option (Grid 11) := box17503_13_gram1960_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1960_run40_eq : (box17503_13_gram1960_run32.bind (run row17503Orientation.signs 8 0x64a993a891a83254849343814251a9412130)) = box17503_13_gram1960_run40 := by decide +kernel

private def box17503_13_gram1960_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1960_run40.bind (run row17503Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box17503_13_gram1960_run48 : Option (Grid 11) := box17503_13_gram1960_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1960_run48_eq : (box17503_13_gram1960_run40.bind (run row17503Orientation.signs 1 0x64a9)) = box17503_13_gram1960_run48 := by decide +kernel

private theorem box17503_13_gram1960_run : box17503_13_gram1959_left.bind (run row17503Orientation.signs 49 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a94193a891a891834251a94193a891a89183a94193a891a8a941918393a887a154a1a94153a851a8439887a3918384a1a381) = box17503_13_gram1960_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a94193a891a891834251a94193a891a89183a94193a891a8a941918393a887a154a1a94153a851a8439887a3918384a1a381 box17503_13_gram1960_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a94193a891a891834251a94193a891a89183a94193a891a8a941918393a887a154a1 box17503_13_gram1960_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a94193a891a891834251a94193a891a89183 box17503_13_gram1960_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a941 box17503_13_gram1960_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941 box17503_13_gram1960_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x64a993a891a83254849343814251a9412130 box17503_13_gram1960_run40_eq (box17503_13_gram1960_run48_eq))))))

private def box17503_13_gram1960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1960_run48 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram1960_left : Option (Grid 11) := box17503_13_gram1960_leftRows.map Grid.ofRows
private theorem box17503_13_gram1960_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1960_run48 0 0 8 10 (-20757655685272) false = box17503_13_gram1960_left := by decide +kernel

private def box17503_13_gram1960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1960_run48 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram1960_right : Option (Grid 11) := box17503_13_gram1960_rightRows.map Grid.ofRows
private theorem box17503_13_gram1960_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1960_run48 0 0 8 10 (-20757655685272) true = box17503_13_gram1960_right := by decide +kernel

private def box17503_13_gram1961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1960_left.bind (run row17503Orientation.signs 8 0x905295a850a8a0989062a941954191a890a891836072a94193a891a87296918354a192a1a251a941215097a893a891a851a870a850a89183a381a081a941))).map Grid.toRows)
private def box17503_13_gram1961_run0 : Option (Grid 11) := box17503_13_gram1961_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1961_run0_eq : (box17503_13_gram1960_left.bind (run row17503Orientation.signs 8 0x905295a850a8a0989062a941954191a890a891836072a94193a891a87296918354a192a1a251a941215097a893a891a851a870a850a89183a381a081a941)) = box17503_13_gram1961_run0 := by decide +kernel

private def box17503_13_gram1961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1961_run0.bind (run row17503Orientation.signs 8 0x905295a850a8a0989062a941954191a890a891836072a94193a891a87296918354a192a1a251a941215097a893a8))).map Grid.toRows)
private def box17503_13_gram1961_run8 : Option (Grid 11) := box17503_13_gram1961_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1961_run8_eq : (box17503_13_gram1961_run0.bind (run row17503Orientation.signs 8 0x905295a850a8a0989062a941954191a890a891836072a94193a891a87296918354a192a1a251a941215097a893a8)) = box17503_13_gram1961_run8 := by decide +kernel

private def box17503_13_gram1961_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1961_run8.bind (run row17503Orientation.signs 8 0x905295a850a8a0989062a941954191a890a891836072a94193a891a87296))).map Grid.toRows)
private def box17503_13_gram1961_run16 : Option (Grid 11) := box17503_13_gram1961_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1961_run16_eq : (box17503_13_gram1961_run8.bind (run row17503Orientation.signs 8 0x905295a850a8a0989062a941954191a890a891836072a94193a891a87296)) = box17503_13_gram1961_run16 := by decide +kernel

private def box17503_13_gram1961_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1961_run16.bind (run row17503Orientation.signs 7 0x905295a850a8a0989062a9419541))).map Grid.toRows)
private def box17503_13_gram1961_run24 : Option (Grid 11) := box17503_13_gram1961_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1961_run24_eq : (box17503_13_gram1961_run16.bind (run row17503Orientation.signs 7 0x905295a850a8a0989062a9419541)) = box17503_13_gram1961_run24 := by decide +kernel

private theorem box17503_13_gram1961_run : box17503_13_gram1960_left.bind (run row17503Orientation.signs 31 0x905295a850a8a0989062a941954191a890a891836072a94193a891a87296918354a192a1a251a941215097a893a891a851a870a850a89183a381a081a941) = box17503_13_gram1961_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905295a850a8a0989062a941954191a890a891836072a94193a891a87296918354a192a1a251a941215097a893a891a851a870a850a89183a381a081a941 box17503_13_gram1961_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905295a850a8a0989062a941954191a890a891836072a94193a891a87296918354a192a1a251a941215097a893a8 box17503_13_gram1961_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905295a850a8a0989062a941954191a890a891836072a94193a891a87296 box17503_13_gram1961_run16_eq (box17503_13_gram1961_run24_eq)))

def box17503_13_gram1961 : Tree 11 := .close 31 0x905295a850a8a0989062a941954191a890a891836072a94193a891a87296918354a192a1a251a941215097a893a891a851a870a850a89183a381a081a941
private theorem box17503_13_gram1961_checked : box17503_13_gram1961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1960_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1961_run (by decide +kernel)

private def box17503_13_gram1962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1960_right.bind (run row17503Orientation.signs 8 0x43104098849390624381925195414031213093a891a86054849354a143816571a94140313240612095a875a893a891a851a850a84398619432548493918387a184a192a140a1a3814381a081a2514251a9412130))).map Grid.toRows)
private def box17503_13_gram1962_run0 : Option (Grid 11) := box17503_13_gram1962_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1962_run0_eq : (box17503_13_gram1960_right.bind (run row17503Orientation.signs 8 0x43104098849390624381925195414031213093a891a86054849354a143816571a94140313240612095a875a893a891a851a850a84398619432548493918387a184a192a140a1a3814381a081a2514251a9412130)) = box17503_13_gram1962_run0 := by decide +kernel

private def box17503_13_gram1962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1962_run0.bind (run row17503Orientation.signs 8 0x43104098849390624381925195414031213093a891a86054849354a143816571a94140313240612095a875a893a891a851a850a84398619432548493918387a184a192a1))).map Grid.toRows)
private def box17503_13_gram1962_run8 : Option (Grid 11) := box17503_13_gram1962_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1962_run8_eq : (box17503_13_gram1962_run0.bind (run row17503Orientation.signs 8 0x43104098849390624381925195414031213093a891a86054849354a143816571a94140313240612095a875a893a891a851a850a84398619432548493918387a184a192a1)) = box17503_13_gram1962_run8 := by decide +kernel

private def box17503_13_gram1962_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1962_run8.bind (run row17503Orientation.signs 8 0x43104098849390624381925195414031213093a891a86054849354a143816571a94140313240612095a875a893a891a851a850a8))).map Grid.toRows)
private def box17503_13_gram1962_run16 : Option (Grid 11) := box17503_13_gram1962_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1962_run16_eq : (box17503_13_gram1962_run8.bind (run row17503Orientation.signs 8 0x43104098849390624381925195414031213093a891a86054849354a143816571a94140313240612095a875a893a891a851a850a8)) = box17503_13_gram1962_run16 := by decide +kernel

private def box17503_13_gram1962_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1962_run16.bind (run row17503Orientation.signs 8 0x43104098849390624381925195414031213093a891a86054849354a143816571a9414031))).map Grid.toRows)
private def box17503_13_gram1962_run24 : Option (Grid 11) := box17503_13_gram1962_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1962_run24_eq : (box17503_13_gram1962_run16.bind (run row17503Orientation.signs 8 0x43104098849390624381925195414031213093a891a86054849354a143816571a9414031)) = box17503_13_gram1962_run24 := by decide +kernel

private def box17503_13_gram1962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1962_run24.bind (run row17503Orientation.signs 8 0x43104098849390624381925195414031213093a8))).map Grid.toRows)
private def box17503_13_gram1962_run32 : Option (Grid 11) := box17503_13_gram1962_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1962_run32_eq : (box17503_13_gram1962_run24.bind (run row17503Orientation.signs 8 0x43104098849390624381925195414031213093a8)) = box17503_13_gram1962_run32 := by decide +kernel

private def box17503_13_gram1962_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1962_run32.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_13_gram1962_run40 : Option (Grid 11) := box17503_13_gram1962_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1962_run40_eq : (box17503_13_gram1962_run32.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_13_gram1962_run40 := by decide +kernel

private theorem box17503_13_gram1962_run : box17503_13_gram1960_right.bind (run row17503Orientation.signs 42 0x43104098849390624381925195414031213093a891a86054849354a143816571a94140313240612095a875a893a891a851a850a84398619432548493918387a184a192a140a1a3814381a081a2514251a9412130) = box17503_13_gram1962_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x43104098849390624381925195414031213093a891a86054849354a143816571a94140313240612095a875a893a891a851a850a84398619432548493918387a184a192a140a1a3814381a081a2514251a9412130 box17503_13_gram1962_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x43104098849390624381925195414031213093a891a86054849354a143816571a94140313240612095a875a893a891a851a850a84398619432548493918387a184a192a1 box17503_13_gram1962_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x43104098849390624381925195414031213093a891a86054849354a143816571a94140313240612095a875a893a891a851a850a8 box17503_13_gram1962_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x43104098849390624381925195414031213093a891a86054849354a143816571a9414031 box17503_13_gram1962_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x43104098849390624381925195414031213093a8 box17503_13_gram1962_run32_eq (box17503_13_gram1962_run40_eq)))))

def box17503_13_gram1962 : Tree 11 := .close 42 0x43104098849390624381925195414031213093a891a86054849354a143816571a94140313240612095a875a893a891a851a850a84398619432548493918387a184a192a140a1a3814381a081a2514251a9412130
private theorem box17503_13_gram1962_checked : box17503_13_gram1962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1960_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1962_run (by decide +kernel)

def box17503_13_gram1960 : Tree 11 := .split 49 0x64a993a891a83254849343814251a941213093a891a832548493918343814251a941213093a891a83254849391834381a94193a891a891834251a94193a891a89183a94193a891a8a941918393a887a154a1a94153a851a8439887a3918384a1a381 8 10 (-20757655685272) box17503_13_gram1961 box17503_13_gram1962
private theorem box17503_13_gram1960_checked : box17503_13_gram1960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1959_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1960_run box17503_13_gram1960_left_eq box17503_13_gram1960_right_eq box17503_13_gram1961_checked box17503_13_gram1962_checked

private def box17503_13_gram1963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1959_right.bind (run row17503Orientation.signs 8 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a94193a891a891834381a94193a891a89183a94193a891a8a941918393a854a15081a94153a851a8439851a4918384a1a381))).map Grid.toRows)
private def box17503_13_gram1963_run0 : Option (Grid 11) := box17503_13_gram1963_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1963_run0_eq : (box17503_13_gram1959_right.bind (run row17503Orientation.signs 8 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a94193a891a891834381a94193a891a89183a94193a891a8a941918393a854a15081a94153a851a8439851a4918384a1a381)) = box17503_13_gram1963_run0 := by decide +kernel

private def box17503_13_gram1963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1963_run0.bind (run row17503Orientation.signs 8 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a94193a891a891834381a94193a891a89183a94193a891a8a941918393a854a15081))).map Grid.toRows)
private def box17503_13_gram1963_run8 : Option (Grid 11) := box17503_13_gram1963_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1963_run8_eq : (box17503_13_gram1963_run0.bind (run row17503Orientation.signs 8 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a94193a891a891834381a94193a891a89183a94193a891a8a941918393a854a15081)) = box17503_13_gram1963_run8 := by decide +kernel

private def box17503_13_gram1963_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1963_run8.bind (run row17503Orientation.signs 8 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a94193a891a891834381a94193a891a89183))).map Grid.toRows)
private def box17503_13_gram1963_run16 : Option (Grid 11) := box17503_13_gram1963_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1963_run16_eq : (box17503_13_gram1963_run8.bind (run row17503Orientation.signs 8 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a94193a891a891834381a94193a891a89183)) = box17503_13_gram1963_run16 := by decide +kernel

private def box17503_13_gram1963_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1963_run16.bind (run row17503Orientation.signs 8 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a941))).map Grid.toRows)
private def box17503_13_gram1963_run24 : Option (Grid 11) := box17503_13_gram1963_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1963_run24_eq : (box17503_13_gram1963_run16.bind (run row17503Orientation.signs 8 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a941)) = box17503_13_gram1963_run24 := by decide +kernel

private def box17503_13_gram1963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1963_run24.bind (run row17503Orientation.signs 8 0x64a993a891a882a5849391834381a251))).map Grid.toRows)
private def box17503_13_gram1963_run32 : Option (Grid 11) := box17503_13_gram1963_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1963_run32_eq : (box17503_13_gram1963_run24.bind (run row17503Orientation.signs 8 0x64a993a891a882a5849391834381a251)) = box17503_13_gram1963_run32 := by decide +kernel

private theorem box17503_13_gram1963_run : box17503_13_gram1959_right.bind (run row17503Orientation.signs 40 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a94193a891a891834381a94193a891a89183a94193a891a8a941918393a854a15081a94153a851a8439851a4918384a1a381) = box17503_13_gram1963_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a94193a891a891834381a94193a891a89183a94193a891a8a941918393a854a15081a94153a851a8439851a4918384a1a381 box17503_13_gram1963_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a94193a891a891834381a94193a891a89183a94193a891a8a941918393a854a15081 box17503_13_gram1963_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a94193a891a891834381a94193a891a89183 box17503_13_gram1963_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a941 box17503_13_gram1963_run24_eq (box17503_13_gram1963_run32_eq))))

private def box17503_13_gram1963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1963_run32 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram1963_left : Option (Grid 11) := box17503_13_gram1963_leftRows.map Grid.ofRows
private theorem box17503_13_gram1963_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1963_run32 0 0 8 10 (-20757655685272) false = box17503_13_gram1963_left := by decide +kernel

private def box17503_13_gram1963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1963_run32 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram1963_right : Option (Grid 11) := box17503_13_gram1963_rightRows.map Grid.ofRows
private theorem box17503_13_gram1963_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1963_run32 0 0 8 10 (-20757655685272) true = box17503_13_gram1963_right := by decide +kernel

private def box17503_13_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1963_left.bind (run row17503Orientation.signs 8 0x809440939052438195a893a890a850a8928584a140a1a381a081a9419541))).map Grid.toRows)
private def box17503_13_gram1964_run0 : Option (Grid 11) := box17503_13_gram1964_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1964_run0_eq : (box17503_13_gram1963_left.bind (run row17503Orientation.signs 8 0x809440939052438195a893a890a850a8928584a140a1a381a081a9419541)) = box17503_13_gram1964_run0 := by decide +kernel

private def box17503_13_gram1964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1964_run0.bind (run row17503Orientation.signs 7 0x809440939052438195a893a890a8))).map Grid.toRows)
private def box17503_13_gram1964_run8 : Option (Grid 11) := box17503_13_gram1964_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1964_run8_eq : (box17503_13_gram1964_run0.bind (run row17503Orientation.signs 7 0x809440939052438195a893a890a8)) = box17503_13_gram1964_run8 := by decide +kernel

private theorem box17503_13_gram1964_run : box17503_13_gram1963_left.bind (run row17503Orientation.signs 15 0x809440939052438195a893a890a850a8928584a140a1a381a081a9419541) = box17503_13_gram1964_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809440939052438195a893a890a850a8928584a140a1a381a081a9419541 box17503_13_gram1964_run0_eq (box17503_13_gram1964_run8_eq)

def box17503_13_gram1964 : Tree 11 := .close 15 0x809440939052438195a893a890a850a8928584a140a1a381a081a9419541
private theorem box17503_13_gram1964_checked : box17503_13_gram1964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1963_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1964_run (by decide +kernel)

private def box17503_13_gram1965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1963_right.bind (run row17503Orientation.signs 8 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251a94195412150612075a893a853a891a851a850a843989285619487a38493918384a140a1a3814381a081a94195412130))).map Grid.toRows)
private def box17503_13_gram1965_run0 : Option (Grid 11) := box17503_13_gram1965_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1965_run0_eq : (box17503_13_gram1963_right.bind (run row17503Orientation.signs 8 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251a94195412150612075a893a853a891a851a850a843989285619487a38493918384a140a1a3814381a081a94195412130)) = box17503_13_gram1965_run0 := by decide +kernel

private def box17503_13_gram1965_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1965_run0.bind (run row17503Orientation.signs 8 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251a94195412150612075a893a853a891a851a850a843989285619487a384939183))).map Grid.toRows)
private def box17503_13_gram1965_run8 : Option (Grid 11) := box17503_13_gram1965_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1965_run8_eq : (box17503_13_gram1965_run0.bind (run row17503Orientation.signs 8 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251a94195412150612075a893a853a891a851a850a843989285619487a384939183)) = box17503_13_gram1965_run8 := by decide +kernel

private def box17503_13_gram1965_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1965_run8.bind (run row17503Orientation.signs 8 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251a94195412150612075a893a853a891a8))).map Grid.toRows)
private def box17503_13_gram1965_run16 : Option (Grid 11) := box17503_13_gram1965_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1965_run16_eq : (box17503_13_gram1965_run8.bind (run row17503Orientation.signs 8 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251a94195412150612075a893a853a891a8)) = box17503_13_gram1965_run16 := by decide +kernel

private def box17503_13_gram1965_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1965_run16.bind (run row17503Orientation.signs 8 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251))).map Grid.toRows)
private def box17503_13_gram1965_run24 : Option (Grid 11) := box17503_13_gram1965_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1965_run24_eq : (box17503_13_gram1965_run16.bind (run row17503Orientation.signs 8 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251)) = box17503_13_gram1965_run24 := by decide +kernel

private def box17503_13_gram1965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1965_run24.bind (run row17503Orientation.signs 8 0x809484934093906243819251213095a893a891a8))).map Grid.toRows)
private def box17503_13_gram1965_run32 : Option (Grid 11) := box17503_13_gram1965_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1965_run32_eq : (box17503_13_gram1965_run24.bind (run row17503Orientation.signs 8 0x809484934093906243819251213095a893a891a8)) = box17503_13_gram1965_run32 := by decide +kernel

private def box17503_13_gram1965_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1965_run32.bind (run row17503Orientation.signs 2 0x80948493))).map Grid.toRows)
private def box17503_13_gram1965_run40 : Option (Grid 11) := box17503_13_gram1965_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1965_run40_eq : (box17503_13_gram1965_run32.bind (run row17503Orientation.signs 2 0x80948493)) = box17503_13_gram1965_run40 := by decide +kernel

private theorem box17503_13_gram1965_run : box17503_13_gram1963_right.bind (run row17503Orientation.signs 42 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251a94195412150612075a893a853a891a851a850a843989285619487a38493918384a140a1a3814381a081a94195412130) = box17503_13_gram1965_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251a94195412150612075a893a853a891a851a850a843989285619487a38493918384a140a1a3814381a081a94195412130 box17503_13_gram1965_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251a94195412150612075a893a853a891a851a850a843989285619487a384939183 box17503_13_gram1965_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251a94195412150612075a893a853a891a8 box17503_13_gram1965_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251 box17503_13_gram1965_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x809484934093906243819251213095a893a891a8 box17503_13_gram1965_run32_eq (box17503_13_gram1965_run40_eq)))))

def box17503_13_gram1965 : Tree 11 := .close 42 0x809484934093906243819251213095a893a891a890a832546054849354a1438165714251a94195412150612075a893a853a891a851a850a843989285619487a38493918384a140a1a3814381a081a94195412130
private theorem box17503_13_gram1965_checked : box17503_13_gram1965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1963_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1965_run (by decide +kernel)

def box17503_13_gram1963 : Tree 11 := .split 40 0x64a993a891a882a5849391834381a251a94193a891a83254849391834251a94193a891a891834381a94193a891a89183a94193a891a8a941918393a854a15081a94153a851a8439851a4918384a1a381 8 10 (-20757655685272) box17503_13_gram1964 box17503_13_gram1965
private theorem box17503_13_gram1963_checked : box17503_13_gram1963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1959_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1963_run box17503_13_gram1963_left_eq box17503_13_gram1963_right_eq box17503_13_gram1964_checked box17503_13_gram1965_checked

def box17503_13_gram1959 : Tree 11 := .split 2 0x93818031 1 10 (132157911031555) box17503_13_gram1960 box17503_13_gram1963
private theorem box17503_13_gram1959_checked : box17503_13_gram1959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1951_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1959_run box17503_13_gram1959_left_eq box17503_13_gram1959_right_eq box17503_13_gram1960_checked box17503_13_gram1963_checked

def box17503_13_gram1951 : Tree 11 := .split 0 0x0 1 8 (188213684013902) box17503_13_gram1952 box17503_13_gram1959
private theorem box17503_13_gram1951_checked : box17503_13_gram1951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1950_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1951_run box17503_13_gram1951_left_eq box17503_13_gram1951_right_eq box17503_13_gram1952_checked box17503_13_gram1959_checked

private def box17503_13_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1950_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94175a8918387a1938187a5918375a154a1938195a853a851a86194918484a1a381))).map Grid.toRows)
private def box17503_13_gram1966_run0 : Option (Grid 11) := box17503_13_gram1966_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1966_run0_eq : (box17503_13_gram1950_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94175a8918387a1938187a5918375a154a1938195a853a851a86194918484a1a381)) = box17503_13_gram1966_run0 := by decide +kernel

private def box17503_13_gram1966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1966_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94175a8918387a1938187a5918375a154a1))).map Grid.toRows)
private def box17503_13_gram1966_run8 : Option (Grid 11) := box17503_13_gram1966_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1966_run8_eq : (box17503_13_gram1966_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94175a8918387a1938187a5918375a154a1)) = box17503_13_gram1966_run8 := by decide +kernel

private def box17503_13_gram1966_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1966_run8.bind (run row17503Orientation.signs 5 0x93a8a941918393a8a941))).map Grid.toRows)
private def box17503_13_gram1966_run16 : Option (Grid 11) := box17503_13_gram1966_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1966_run16_eq : (box17503_13_gram1966_run8.bind (run row17503Orientation.signs 5 0x93a8a941918393a8a941)) = box17503_13_gram1966_run16 := by decide +kernel

private theorem box17503_13_gram1966_run : box17503_13_gram1950_right.bind (run row17503Orientation.signs 21 0x93a8a941918393a8a94175a8918387a1938187a5918375a154a1938195a853a851a86194918484a1a381) = box17503_13_gram1966_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93a8a941918393a8a94175a8918387a1938187a5918375a154a1938195a853a851a86194918484a1a381 box17503_13_gram1966_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93a8a941918393a8a94175a8918387a1938187a5918375a154a1 box17503_13_gram1966_run8_eq (box17503_13_gram1966_run16_eq))

private def box17503_13_gram1966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1966_run16 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1966_left : Option (Grid 11) := box17503_13_gram1966_leftRows.map Grid.ofRows
private theorem box17503_13_gram1966_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1966_run16 0 0 1 8 (188213684013902) false = box17503_13_gram1966_left := by decide +kernel

private def box17503_13_gram1966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1966_run16 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1966_right : Option (Grid 11) := box17503_13_gram1966_rightRows.map Grid.ofRows
private theorem box17503_13_gram1966_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1966_run16 0 0 1 8 (188213684013902) true = box17503_13_gram1966_right := by decide +kernel

private def box17503_13_gram1967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1966_left.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a165714251a94140316450213075a893a853a851a850a84398619891843254918387a184a1a3814381a0814081657142518031))).map Grid.toRows)
private def box17503_13_gram1967_run0 : Option (Grid 11) := box17503_13_gram1967_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1967_run0_eq : (box17503_13_gram1966_left.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a165714251a94140316450213075a893a853a851a850a84398619891843254918387a184a1a3814381a0814081657142518031)) = box17503_13_gram1967_run0 := by decide +kernel

private def box17503_13_gram1967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1967_run0.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a165714251a94140316450213075a893a853a851a850a84398619891843254918387a1))).map Grid.toRows)
private def box17503_13_gram1967_run8 : Option (Grid 11) := box17503_13_gram1967_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1967_run8_eq : (box17503_13_gram1967_run0.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a165714251a94140316450213075a893a853a851a850a84398619891843254918387a1)) = box17503_13_gram1967_run8 := by decide +kernel

private def box17503_13_gram1967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1967_run8.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a165714251a94140316450213075a893a853a8))).map Grid.toRows)
private def box17503_13_gram1967_run16 : Option (Grid 11) := box17503_13_gram1967_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1967_run16_eq : (box17503_13_gram1967_run8.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a165714251a94140316450213075a893a853a8)) = box17503_13_gram1967_run16 := by decide +kernel

private def box17503_13_gram1967_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1967_run16.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a16571))).map Grid.toRows)
private def box17503_13_gram1967_run24 : Option (Grid 11) := box17503_13_gram1967_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1967_run24_eq : (box17503_13_gram1967_run16.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a16571)) = box17503_13_gram1967_run24 := by decide +kernel

private def box17503_13_gram1967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1967_run24.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a842963254605465714251a94192316450))).map Grid.toRows)
private def box17503_13_gram1967_run32 : Option (Grid 11) := box17503_13_gram1967_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1967_run32_eq : (box17503_13_gram1967_run24.bind (run row17503Orientation.signs 8 0x84104098906292313240213091a842963254605465714251a94192316450)) = box17503_13_gram1967_run32 := by decide +kernel

private def box17503_13_gram1967_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1967_run32.bind (run row17503Orientation.signs 7 0x84104098906292313240213091a8))).map Grid.toRows)
private def box17503_13_gram1967_run40 : Option (Grid 11) := box17503_13_gram1967_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1967_run40_eq : (box17503_13_gram1967_run32.bind (run row17503Orientation.signs 7 0x84104098906292313240213091a8)) = box17503_13_gram1967_run40 := by decide +kernel

private theorem box17503_13_gram1967_run : box17503_13_gram1966_left.bind (run row17503Orientation.signs 47 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a165714251a94140316450213075a893a853a851a850a84398619891843254918387a184a1a3814381a0814081657142518031) = box17503_13_gram1967_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a165714251a94140316450213075a893a853a851a850a84398619891843254918387a184a1a3814381a0814081657142518031 box17503_13_gram1967_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a165714251a94140316450213075a893a853a851a850a84398619891843254918387a1 box17503_13_gram1967_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a165714251a94140316450213075a893a853a8 box17503_13_gram1967_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a16571 box17503_13_gram1967_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x84104098906292313240213091a842963254605465714251a94192316450 box17503_13_gram1967_run32_eq (box17503_13_gram1967_run40_eq)))))

def box17503_13_gram1967 : Tree 11 := .close 47 0x84104098906292313240213091a842963254605465714251a941923164502130612091a861943254918354a165714251a94140316450213075a893a853a851a850a84398619891843254918387a184a1a3814381a0814081657142518031
private theorem box17503_13_gram1967_checked : box17503_13_gram1967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1966_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1967_run (by decide +kernel)

private def box17503_13_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1966_right.bind (run row17503Orientation.signs 8 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a861943254918354a1a94140316450213093a853a851a850a8439891843254918384a140a1a3814381a0815081657142518031))).map Grid.toRows)
private def box17503_13_gram1968_run0 : Option (Grid 11) := box17503_13_gram1968_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1968_run0_eq : (box17503_13_gram1966_right.bind (run row17503Orientation.signs 8 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a861943254918354a1a94140316450213093a853a851a850a8439891843254918384a140a1a3814381a0815081657142518031)) = box17503_13_gram1968_run0 := by decide +kernel

private def box17503_13_gram1968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1968_run0.bind (run row17503Orientation.signs 8 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a861943254918354a1a94140316450213093a853a851a850a8439891843254918384a1))).map Grid.toRows)
private def box17503_13_gram1968_run8 : Option (Grid 11) := box17503_13_gram1968_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1968_run8_eq : (box17503_13_gram1968_run0.bind (run row17503Orientation.signs 8 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a861943254918354a1a94140316450213093a853a851a850a8439891843254918384a1)) = box17503_13_gram1968_run8 := by decide +kernel

private def box17503_13_gram1968_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1968_run8.bind (run row17503Orientation.signs 8 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a861943254918354a1a94140316450213093a8))).map Grid.toRows)
private def box17503_13_gram1968_run16 : Option (Grid 11) := box17503_13_gram1968_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1968_run16_eq : (box17503_13_gram1968_run8.bind (run row17503Orientation.signs 8 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a861943254918354a1a94140316450213093a8)) = box17503_13_gram1968_run16 := by decide +kernel

private def box17503_13_gram1968_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1968_run16.bind (run row17503Orientation.signs 8 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a86194))).map Grid.toRows)
private def box17503_13_gram1968_run24 : Option (Grid 11) := box17503_13_gram1968_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1968_run24_eq : (box17503_13_gram1968_run16.bind (run row17503Orientation.signs 8 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a86194)) = box17503_13_gram1968_run24 := by decide +kernel

private def box17503_13_gram1968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1968_run24.bind (run row17503Orientation.signs 8 0x843043104098849390624381925195419231213093a891a83254605484939183))).map Grid.toRows)
private def box17503_13_gram1968_run32 : Option (Grid 11) := box17503_13_gram1968_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1968_run32_eq : (box17503_13_gram1968_run24.bind (run row17503Orientation.signs 8 0x843043104098849390624381925195419231213093a891a83254605484939183)) = box17503_13_gram1968_run32 := by decide +kernel

private def box17503_13_gram1968_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1968_run32.bind (run row17503Orientation.signs 8 0x84304310409884939062438192519541))).map Grid.toRows)
private def box17503_13_gram1968_run40 : Option (Grid 11) := box17503_13_gram1968_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1968_run40_eq : (box17503_13_gram1968_run32.bind (run row17503Orientation.signs 8 0x84304310409884939062438192519541)) = box17503_13_gram1968_run40 := by decide +kernel

private theorem box17503_13_gram1968_run : box17503_13_gram1966_right.bind (run row17503Orientation.signs 48 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a861943254918354a1a94140316450213093a853a851a850a8439891843254918384a140a1a3814381a0815081657142518031) = box17503_13_gram1968_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a861943254918354a1a94140316450213093a853a851a850a8439891843254918384a140a1a3814381a0815081657142518031 box17503_13_gram1968_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a861943254918354a1a94140316450213093a853a851a850a8439891843254918384a1 box17503_13_gram1968_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a861943254918354a1a94140316450213093a8 box17503_13_gram1968_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a86194 box17503_13_gram1968_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x843043104098849390624381925195419231213093a891a83254605484939183 box17503_13_gram1968_run32_eq (box17503_13_gram1968_run40_eq)))))

def box17503_13_gram1968 : Tree 11 := .close 48 0x843043104098849390624381925195419231213093a891a8325460548493918365714251a9412130612093a891a861943254918354a1a94140316450213093a853a851a850a8439891843254918384a140a1a3814381a0815081657142518031
private theorem box17503_13_gram1968_checked : box17503_13_gram1968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1966_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1968_run (by decide +kernel)

def box17503_13_gram1966 : Tree 11 := .split 21 0x93a8a941918393a8a94175a8918387a1938187a5918375a154a1938195a853a851a86194918484a1a381 1 8 (188213684013902) box17503_13_gram1967 box17503_13_gram1968
private theorem box17503_13_gram1966_checked : box17503_13_gram1966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1950_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1966_run box17503_13_gram1966_left_eq box17503_13_gram1966_right_eq box17503_13_gram1967_checked box17503_13_gram1968_checked

def box17503_13_gram1950 : Tree 11 := .split 5 0x9183938190419183a371 8 10 (-14568752610478) box17503_13_gram1951 box17503_13_gram1966
theorem box17503_13_gram1950_checked : box17503_13_gram1950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1949_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1950_run box17503_13_gram1950_left_eq box17503_13_gram1950_right_eq box17503_13_gram1951_checked box17503_13_gram1966_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
