module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram640_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_9_gram641_run0 : Option (Grid 12) := box27686_9_gram641_run0Rows.map Grid.ofRows
private theorem box27686_9_gram641_run0_eq : (box27686_9_gram640_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_9_gram641_run0 := by decide +kernel

private theorem box27686_9_gram641_run : box27686_9_gram640_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_9_gram641_run0 :=
  box27686_9_gram641_run0_eq

private def box27686_9_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram641_run0 0 0 3 7 (97315743676151) false).map Grid.toRows)
private def box27686_9_gram641_left : Option (Grid 12) := box27686_9_gram641_leftRows.map Grid.ofRows
private theorem box27686_9_gram641_left_eq : splitChild? row27686Orientation.signs box27686_9_gram641_run0 0 0 3 7 (97315743676151) false = box27686_9_gram641_left := by decide +kernel

private def box27686_9_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram641_run0 0 0 3 7 (97315743676151) true).map Grid.toRows)
private def box27686_9_gram641_right : Option (Grid 12) := box27686_9_gram641_rightRows.map Grid.ofRows
private theorem box27686_9_gram641_right_eq : splitChild? row27686Orientation.signs box27686_9_gram641_run0 0 0 3 7 (97315743676151) true = box27686_9_gram641_right := by decide +kernel

private def box27686_9_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram641_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031))).map Grid.toRows)
private def box27686_9_gram642_run0 : Option (Grid 12) := box27686_9_gram642_run0Rows.map Grid.ofRows
private theorem box27686_9_gram642_run0_eq : (box27686_9_gram641_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031)) = box27686_9_gram642_run0 := by decide +kernel

private theorem box27686_9_gram642_run : box27686_9_gram641_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031) = box27686_9_gram642_run0 :=
  box27686_9_gram642_run0_eq

private def box27686_9_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram642_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram642_left : Option (Grid 12) := box27686_9_gram642_leftRows.map Grid.ofRows
private theorem box27686_9_gram642_left_eq : splitChild? row27686Orientation.signs box27686_9_gram642_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram642_left := by decide +kernel

private def box27686_9_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram642_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram642_right : Option (Grid 12) := box27686_9_gram642_rightRows.map Grid.ofRows
private theorem box27686_9_gram642_right_eq : splitChild? row27686Orientation.signs box27686_9_gram642_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram642_right := by decide +kernel

private def box27686_9_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram642_left.bind (run row27686Orientation.signs 32 0x70b2b072b781b281b0817081827187418490b198b09882a7b297b19771949174b1938193978391838173807387a1b7814081847197318731903192a084909840b184a9749174b1938193b78397839183b0838173807387a1a08184718741403184909840b39891748193a9839783a27321739843914387a184a14371403184a084903270983043a784a591748173a073807387a1a4715471a37143717031))).map Grid.toRows)
private def box27686_9_gram643_run0 : Option (Grid 12) := box27686_9_gram643_run0Rows.map Grid.ofRows
private theorem box27686_9_gram643_run0_eq : (box27686_9_gram642_left.bind (run row27686Orientation.signs 32 0x70b2b072b781b281b0817081827187418490b198b09882a7b297b19771949174b1938193978391838173807387a1b7814081847197318731903192a084909840b184a9749174b1938193b78397839183b0838173807387a1a08184718741403184909840b39891748193a9839783a27321739843914387a184a14371403184a084903270983043a784a591748173a073807387a1a4715471a37143717031)) = box27686_9_gram643_run0 := by decide +kernel

private def box27686_9_gram643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram643_run0.bind (run row27686Orientation.signs 32 0x70b2b072b781b281b0817081827187418490b198b09882a7b297b19771949174b1938193978391838173807387a1b7814081847197318731903192a084909840b184a9749174b1938193b78397839183b0838173807387a1a08184718741))).map Grid.toRows)
private def box27686_9_gram643_run32 : Option (Grid 12) := box27686_9_gram643_run32Rows.map Grid.ofRows
private theorem box27686_9_gram643_run32_eq : (box27686_9_gram643_run0.bind (run row27686Orientation.signs 32 0x70b2b072b781b281b0817081827187418490b198b09882a7b297b19771949174b1938193978391838173807387a1b7814081847197318731903192a084909840b184a9749174b1938193b78397839183b0838173807387a1a08184718741)) = box27686_9_gram643_run32 := by decide +kernel

private def box27686_9_gram643_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram643_run32.bind (run row27686Orientation.signs 15 0x70b2b072b781b281b0817081827187418490b198b09882a7b297b1977194))).map Grid.toRows)
private def box27686_9_gram643_run64 : Option (Grid 12) := box27686_9_gram643_run64Rows.map Grid.ofRows
private theorem box27686_9_gram643_run64_eq : (box27686_9_gram643_run32.bind (run row27686Orientation.signs 15 0x70b2b072b781b281b0817081827187418490b198b09882a7b297b1977194)) = box27686_9_gram643_run64 := by decide +kernel

private theorem box27686_9_gram643_run : box27686_9_gram642_left.bind (run row27686Orientation.signs 79 0x70b2b072b781b281b0817081827187418490b198b09882a7b297b19771949174b1938193978391838173807387a1b7814081847197318731903192a084909840b184a9749174b1938193b78397839183b0838173807387a1a08184718741403184909840b39891748193a9839783a27321739843914387a184a14371403184a084903270983043a784a591748173a073807387a1a4715471a37143717031) = box27686_9_gram643_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x70b2b072b781b281b0817081827187418490b198b09882a7b297b19771949174b1938193978391838173807387a1b7814081847197318731903192a084909840b184a9749174b1938193b78397839183b0838173807387a1a08184718741403184909840b39891748193a9839783a27321739843914387a184a14371403184a084903270983043a784a591748173a073807387a1a4715471a37143717031 box27686_9_gram643_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x70b2b072b781b281b0817081827187418490b198b09882a7b297b19771949174b1938193978391838173807387a1b7814081847197318731903192a084909840b184a9749174b1938193b78397839183b0838173807387a1a08184718741 box27686_9_gram643_run32_eq (box27686_9_gram643_run64_eq))

def box27686_9_gram643 : Tree 12 := .close 79 0x70b2b072b781b281b0817081827187418490b198b09882a7b297b19771949174b1938193978391838173807387a1b7814081847197318731903192a084909840b184a9749174b1938193b78397839183b0838173807387a1a08184718741403184909840b39891748193a9839783a27321739843914387a184a14371403184a084903270983043a784a591748173a073807387a1a4715471a37143717031
private theorem box27686_9_gram643_checked : box27686_9_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram642_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram643_run (by decide +kernel)

private def box27686_9_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram642_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_9_gram644_run0 : Option (Grid 12) := box27686_9_gram644_run0Rows.map Grid.ofRows
private theorem box27686_9_gram644_run0_eq : (box27686_9_gram642_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_9_gram644_run0 := by decide +kernel

private theorem box27686_9_gram644_run : box27686_9_gram642_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_9_gram644_run0 :=
  box27686_9_gram644_run0_eq

private def box27686_9_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram644_run0 0 0 1 10 (76941210275700) false).map Grid.toRows)
private def box27686_9_gram644_left : Option (Grid 12) := box27686_9_gram644_leftRows.map Grid.ofRows
private theorem box27686_9_gram644_left_eq : splitChild? row27686Orientation.signs box27686_9_gram644_run0 0 0 1 10 (76941210275700) false = box27686_9_gram644_left := by decide +kernel

private def box27686_9_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram644_run0 0 0 1 10 (76941210275700) true).map Grid.toRows)
private def box27686_9_gram644_right : Option (Grid 12) := box27686_9_gram644_rightRows.map Grid.ofRows
private theorem box27686_9_gram644_right_eq : splitChild? row27686Orientation.signs box27686_9_gram644_run0 0 0 1 10 (76941210275700) true = box27686_9_gram644_right := by decide +kernel

private def box27686_9_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram644_left.bind (run row27686Orientation.signs 12 0x8173607287a17653632060727653632060725273537175a1))).map Grid.toRows)
private def box27686_9_gram645_run0 : Option (Grid 12) := box27686_9_gram645_run0Rows.map Grid.ofRows
private theorem box27686_9_gram645_run0_eq : (box27686_9_gram644_left.bind (run row27686Orientation.signs 12 0x8173607287a17653632060727653632060725273537175a1)) = box27686_9_gram645_run0 := by decide +kernel

private theorem box27686_9_gram645_run : box27686_9_gram644_left.bind (run row27686Orientation.signs 12 0x8173607287a17653632060727653632060725273537175a1) = box27686_9_gram645_run0 :=
  box27686_9_gram645_run0_eq

private def box27686_9_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram645_run0 0 0 3 7 (91298003731872) false).map Grid.toRows)
private def box27686_9_gram645_left : Option (Grid 12) := box27686_9_gram645_leftRows.map Grid.ofRows
private theorem box27686_9_gram645_left_eq : splitChild? row27686Orientation.signs box27686_9_gram645_run0 0 0 3 7 (91298003731872) false = box27686_9_gram645_left := by decide +kernel

private def box27686_9_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram645_run0 0 0 3 7 (91298003731872) true).map Grid.toRows)
private def box27686_9_gram645_right : Option (Grid 12) := box27686_9_gram645_rightRows.map Grid.ofRows
private theorem box27686_9_gram645_right_eq : splitChild? row27686Orientation.signs box27686_9_gram645_run0 0 0 3 7 (91298003731872) true = box27686_9_gram645_right := by decide +kernel

private def box27686_9_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram645_left.bind (run row27686Orientation.signs 30 0x76527532768152868675617582658673857382736352763287a185a1327063a886a5a685857352738173a6537653635287a1a3715371703132706320))).map Grid.toRows)
private def box27686_9_gram646_run0 : Option (Grid 12) := box27686_9_gram646_run0Rows.map Grid.ofRows
private theorem box27686_9_gram646_run0_eq : (box27686_9_gram645_left.bind (run row27686Orientation.signs 30 0x76527532768152868675617582658673857382736352763287a185a1327063a886a5a685857352738173a6537653635287a1a3715371703132706320)) = box27686_9_gram646_run0 := by decide +kernel

private theorem box27686_9_gram646_run : box27686_9_gram645_left.bind (run row27686Orientation.signs 30 0x76527532768152868675617582658673857382736352763287a185a1327063a886a5a685857352738173a6537653635287a1a3715371703132706320) = box27686_9_gram646_run0 :=
  box27686_9_gram646_run0_eq

def box27686_9_gram646 : Tree 12 := .close 30 0x76527532768152868675617582658673857382736352763287a185a1327063a886a5a685857352738173a6537653635287a1a3715371703132706320
private theorem box27686_9_gram646_checked : box27686_9_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram645_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram646_run (by decide +kernel)

private def box27686_9_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram645_right.bind (run row27686Orientation.signs 32 0x218681768675617582658573827361735263763287a1867163a8a68586756175857381732173a653635287a1867185717621327061a5527381732173a6537653635287a1a3715371703132706320))).map Grid.toRows)
private def box27686_9_gram647_run0 : Option (Grid 12) := box27686_9_gram647_run0Rows.map Grid.ofRows
private theorem box27686_9_gram647_run0_eq : (box27686_9_gram645_right.bind (run row27686Orientation.signs 32 0x218681768675617582658573827361735263763287a1867163a8a68586756175857381732173a653635287a1867185717621327061a5527381732173a6537653635287a1a3715371703132706320)) = box27686_9_gram647_run0 := by decide +kernel

private def box27686_9_gram647_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram647_run0.bind (run row27686Orientation.signs 7 0x2186817686756175826585738273))).map Grid.toRows)
private def box27686_9_gram647_run32 : Option (Grid 12) := box27686_9_gram647_run32Rows.map Grid.ofRows
private theorem box27686_9_gram647_run32_eq : (box27686_9_gram647_run0.bind (run row27686Orientation.signs 7 0x2186817686756175826585738273)) = box27686_9_gram647_run32 := by decide +kernel

private theorem box27686_9_gram647_run : box27686_9_gram645_right.bind (run row27686Orientation.signs 39 0x218681768675617582658573827361735263763287a1867163a8a68586756175857381732173a653635287a1867185717621327061a5527381732173a6537653635287a1a3715371703132706320) = box27686_9_gram647_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x218681768675617582658573827361735263763287a1867163a8a68586756175857381732173a653635287a1867185717621327061a5527381732173a6537653635287a1a3715371703132706320 box27686_9_gram647_run0_eq (box27686_9_gram647_run32_eq)

def box27686_9_gram647 : Tree 12 := .close 39 0x218681768675617582658573827361735263763287a1867163a8a68586756175857381732173a653635287a1867185717621327061a5527381732173a6537653635287a1a3715371703132706320
private theorem box27686_9_gram647_checked : box27686_9_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram645_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram647_run (by decide +kernel)

def box27686_9_gram645 : Tree 12 := .split 12 0x8173607287a17653632060727653632060725273537175a1 3 7 (91298003731872) box27686_9_gram646 box27686_9_gram647
private theorem box27686_9_gram645_checked : box27686_9_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram644_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram645_run box27686_9_gram645_left_eq box27686_9_gram645_right_eq box27686_9_gram646_checked box27686_9_gram647_checked

private def box27686_9_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram644_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_9_gram648_run0 : Option (Grid 12) := box27686_9_gram648_run0Rows.map Grid.ofRows
private theorem box27686_9_gram648_run0_eq : (box27686_9_gram644_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_9_gram648_run0 := by decide +kernel

private theorem box27686_9_gram648_run : box27686_9_gram644_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_9_gram648_run0 :=
  box27686_9_gram648_run0_eq

private def box27686_9_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram648_run0 0 0 3 7 (91298003731872) false).map Grid.toRows)
private def box27686_9_gram648_left : Option (Grid 12) := box27686_9_gram648_leftRows.map Grid.ofRows
private theorem box27686_9_gram648_left_eq : splitChild? row27686Orientation.signs box27686_9_gram648_run0 0 0 3 7 (91298003731872) false = box27686_9_gram648_left := by decide +kernel

private def box27686_9_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram648_run0 0 0 3 7 (91298003731872) true).map Grid.toRows)
private def box27686_9_gram648_right : Option (Grid 12) := box27686_9_gram648_rightRows.map Grid.ofRows
private theorem box27686_9_gram648_right_eq : splitChild? row27686Orientation.signs box27686_9_gram648_run0 0 0 3 7 (91298003731872) true = box27686_9_gram648_right := by decide +kernel

private def box27686_9_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram648_left.bind (run row27686Orientation.signs 32 0x2186817661a5a68586756175826586738573827381735263763287a163a886a5a685857381732173a65386537653635287a1327063208573527381736072a371537170313270))).map Grid.toRows)
private def box27686_9_gram649_run0 : Option (Grid 12) := box27686_9_gram649_run0Rows.map Grid.ofRows
private theorem box27686_9_gram649_run0_eq : (box27686_9_gram648_left.bind (run row27686Orientation.signs 32 0x2186817661a5a68586756175826586738573827381735263763287a163a886a5a685857381732173a65386537653635287a1327063208573527381736072a371537170313270)) = box27686_9_gram649_run0 := by decide +kernel

private def box27686_9_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram649_run0.bind (run row27686Orientation.signs 3 0x2186817661a5))).map Grid.toRows)
private def box27686_9_gram649_run32 : Option (Grid 12) := box27686_9_gram649_run32Rows.map Grid.ofRows
private theorem box27686_9_gram649_run32_eq : (box27686_9_gram649_run0.bind (run row27686Orientation.signs 3 0x2186817661a5)) = box27686_9_gram649_run32 := by decide +kernel

private theorem box27686_9_gram649_run : box27686_9_gram648_left.bind (run row27686Orientation.signs 35 0x2186817661a5a68586756175826586738573827381735263763287a163a886a5a685857381732173a65386537653635287a1327063208573527381736072a371537170313270) = box27686_9_gram649_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x2186817661a5a68586756175826586738573827381735263763287a163a886a5a685857381732173a65386537653635287a1327063208573527381736072a371537170313270 box27686_9_gram649_run0_eq (box27686_9_gram649_run32_eq)

def box27686_9_gram649 : Tree 12 := .close 35 0x2186817661a5a68586756175826586738573827381735263763287a163a886a5a685857381732173a65386537653635287a1327063208573527381736072a371537170313270
private theorem box27686_9_gram649_checked : box27686_9_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram648_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram649_run (by decide +kernel)

private def box27686_9_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram648_right.bind (run row27686Orientation.signs 24 0x7062768160816187617587a1762161a5817321738073a6537653635287a132706320527381736072a371537170313270))).map Grid.toRows)
private def box27686_9_gram650_run0 : Option (Grid 12) := box27686_9_gram650_run0Rows.map Grid.ofRows
private theorem box27686_9_gram650_run0_eq : (box27686_9_gram648_right.bind (run row27686Orientation.signs 24 0x7062768160816187617587a1762161a5817321738073a6537653635287a132706320527381736072a371537170313270)) = box27686_9_gram650_run0 := by decide +kernel

private theorem box27686_9_gram650_run : box27686_9_gram648_right.bind (run row27686Orientation.signs 24 0x7062768160816187617587a1762161a5817321738073a6537653635287a132706320527381736072a371537170313270) = box27686_9_gram650_run0 :=
  box27686_9_gram650_run0_eq

def box27686_9_gram650 : Tree 12 := .close 24 0x7062768160816187617587a1762161a5817321738073a6537653635287a132706320527381736072a371537170313270
private theorem box27686_9_gram650_checked : box27686_9_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram648_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram650_run (by decide +kernel)

def box27686_9_gram648 : Tree 12 := .split 2 0x87a175a1 3 7 (91298003731872) box27686_9_gram649 box27686_9_gram650
private theorem box27686_9_gram648_checked : box27686_9_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram644_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram648_run box27686_9_gram648_left_eq box27686_9_gram648_right_eq box27686_9_gram649_checked box27686_9_gram650_checked

def box27686_9_gram644 : Tree 12 := .split 2 0x32707031 1 10 (76941210275700) box27686_9_gram645 box27686_9_gram648
private theorem box27686_9_gram644_checked : box27686_9_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram642_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram644_run box27686_9_gram644_left_eq box27686_9_gram644_right_eq box27686_9_gram645_checked box27686_9_gram648_checked

def box27686_9_gram642 : Tree 12 := .split 6 0x923097833270983080737031 1 7 (-30143445767528) box27686_9_gram643 box27686_9_gram644
private theorem box27686_9_gram642_checked : box27686_9_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram641_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram642_run box27686_9_gram642_left_eq box27686_9_gram642_right_eq box27686_9_gram643_checked box27686_9_gram644_checked

private def box27686_9_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram641_right.bind (run row27686Orientation.signs 7 0xa08198309230a0738073a3717031))).map Grid.toRows)
private def box27686_9_gram651_run0 : Option (Grid 12) := box27686_9_gram651_run0Rows.map Grid.ofRows
private theorem box27686_9_gram651_run0_eq : (box27686_9_gram641_right.bind (run row27686Orientation.signs 7 0xa08198309230a0738073a3717031)) = box27686_9_gram651_run0 := by decide +kernel

private theorem box27686_9_gram651_run : box27686_9_gram641_right.bind (run row27686Orientation.signs 7 0xa08198309230a0738073a3717031) = box27686_9_gram651_run0 :=
  box27686_9_gram651_run0_eq

private def box27686_9_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram651_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram651_left : Option (Grid 12) := box27686_9_gram651_leftRows.map Grid.ofRows
private theorem box27686_9_gram651_left_eq : splitChild? row27686Orientation.signs box27686_9_gram651_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram651_left := by decide +kernel

private def box27686_9_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram651_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram651_right : Option (Grid 12) := box27686_9_gram651_rightRows.map Grid.ofRows
private theorem box27686_9_gram651_right_eq : splitChild? row27686Orientation.signs box27686_9_gram651_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram651_right := by decide +kernel

private def box27686_9_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram651_left.bind (run row27686Orientation.signs 32 0x70b2b072b781b2817081827187418490b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a08490b1809840b098b184a97491748193b78397838073984387a140818471a2718741903184909840b0a89174978391838173217380739843914387a184a14081437184a08490327043a784a5a983a2738173a073807387a1a4715471a3717031))).map Grid.toRows)
private def box27686_9_gram652_run0 : Option (Grid 12) := box27686_9_gram652_run0Rows.map Grid.ofRows
private theorem box27686_9_gram652_run0_eq : (box27686_9_gram651_left.bind (run row27686Orientation.signs 32 0x70b2b072b781b2817081827187418490b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a08490b1809840b098b184a97491748193b78397838073984387a140818471a2718741903184909840b0a89174978391838173217380739843914387a184a14081437184a08490327043a784a5a983a2738173a073807387a1a4715471a3717031)) = box27686_9_gram652_run0 := by decide +kernel

private def box27686_9_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram652_run0.bind (run row27686Orientation.signs 32 0x70b2b072b781b2817081827187418490b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a08490b1809840b098b184a97491748193b78397838073984387a140818471a271))).map Grid.toRows)
private def box27686_9_gram652_run32 : Option (Grid 12) := box27686_9_gram652_run32Rows.map Grid.ofRows
private theorem box27686_9_gram652_run32_eq : (box27686_9_gram652_run0.bind (run row27686Orientation.signs 32 0x70b2b072b781b2817081827187418490b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a08490b1809840b098b184a97491748193b78397838073984387a140818471a271)) = box27686_9_gram652_run32 := by decide +kernel

private def box27686_9_gram652_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram652_run32.bind (run row27686Orientation.signs 11 0x70b2b072b781b2817081827187418490b198b098b297))).map Grid.toRows)
private def box27686_9_gram652_run64 : Option (Grid 12) := box27686_9_gram652_run64Rows.map Grid.ofRows
private theorem box27686_9_gram652_run64_eq : (box27686_9_gram652_run32.bind (run row27686Orientation.signs 11 0x70b2b072b781b2817081827187418490b198b098b297)) = box27686_9_gram652_run64 := by decide +kernel

private theorem box27686_9_gram652_run : box27686_9_gram651_left.bind (run row27686Orientation.signs 75 0x70b2b072b781b2817081827187418490b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a08490b1809840b098b184a97491748193b78397838073984387a140818471a2718741903184909840b0a89174978391838173217380739843914387a184a14081437184a08490327043a784a5a983a2738173a073807387a1a4715471a3717031) = box27686_9_gram652_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x70b2b072b781b2817081827187418490b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a08490b1809840b098b184a97491748193b78397838073984387a140818471a2718741903184909840b0a89174978391838173217380739843914387a184a14081437184a08490327043a784a5a983a2738173a073807387a1a4715471a3717031 box27686_9_gram652_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x70b2b072b781b2817081827187418490b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a08490b1809840b098b184a97491748193b78397838073984387a140818471a271 box27686_9_gram652_run32_eq (box27686_9_gram652_run64_eq))

def box27686_9_gram652 : Tree 12 := .close 75 0x70b2b072b781b2817081827187418490b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a08490b1809840b098b184a97491748193b78397838073984387a140818471a2718741903184909840b0a89174978391838173217380739843914387a184a14081437184a08490327043a784a5a983a2738173a073807387a1a4715471a3717031
private theorem box27686_9_gram652_checked : box27686_9_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram651_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram652_run (by decide +kernel)

private def box27686_9_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram651_right.bind (run row27686Orientation.signs 4 0x9143327043717031))).map Grid.toRows)
private def box27686_9_gram653_run0 : Option (Grid 12) := box27686_9_gram653_run0Rows.map Grid.ofRows
private theorem box27686_9_gram653_run0_eq : (box27686_9_gram651_right.bind (run row27686Orientation.signs 4 0x9143327043717031)) = box27686_9_gram653_run0 := by decide +kernel

private theorem box27686_9_gram653_run : box27686_9_gram651_right.bind (run row27686Orientation.signs 4 0x9143327043717031) = box27686_9_gram653_run0 :=
  box27686_9_gram653_run0_eq

private def box27686_9_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram653_run0 0 0 1 10 (76941210275700) false).map Grid.toRows)
private def box27686_9_gram653_left : Option (Grid 12) := box27686_9_gram653_leftRows.map Grid.ofRows
private theorem box27686_9_gram653_left_eq : splitChild? row27686Orientation.signs box27686_9_gram653_run0 0 0 1 10 (76941210275700) false = box27686_9_gram653_left := by decide +kernel

private def box27686_9_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram653_run0 0 0 1 10 (76941210275700) true).map Grid.toRows)
private def box27686_9_gram653_right : Option (Grid 12) := box27686_9_gram653_rightRows.map Grid.ofRows
private theorem box27686_9_gram653_right_eq : splitChild? row27686Orientation.signs box27686_9_gram653_run0 0 0 1 10 (76941210275700) true = box27686_9_gram653_right := by decide +kernel

private def box27686_9_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram653_left.bind (run row27686Orientation.signs 16 0x76536320607276536320607287a184a18571547153718473817387a175a1a471))).map Grid.toRows)
private def box27686_9_gram654_run0 : Option (Grid 12) := box27686_9_gram654_run0Rows.map Grid.ofRows
private theorem box27686_9_gram654_run0_eq : (box27686_9_gram653_left.bind (run row27686Orientation.signs 16 0x76536320607276536320607287a184a18571547153718473817387a175a1a471)) = box27686_9_gram654_run0 := by decide +kernel

private theorem box27686_9_gram654_run : box27686_9_gram653_left.bind (run row27686Orientation.signs 16 0x76536320607276536320607287a184a18571547153718473817387a175a1a471) = box27686_9_gram654_run0 :=
  box27686_9_gram654_run0_eq

private def box27686_9_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram654_run0 0 0 3 7 (103333483620430) false).map Grid.toRows)
private def box27686_9_gram654_left : Option (Grid 12) := box27686_9_gram654_leftRows.map Grid.ofRows
private theorem box27686_9_gram654_left_eq : splitChild? row27686Orientation.signs box27686_9_gram654_run0 0 0 3 7 (103333483620430) false = box27686_9_gram654_left := by decide +kernel

private def box27686_9_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram654_run0 0 0 3 7 (103333483620430) true).map Grid.toRows)
private def box27686_9_gram654_right : Option (Grid 12) := box27686_9_gram654_rightRows.map Grid.ofRows
private theorem box27686_9_gram654_right_eq : splitChild? row27686Orientation.signs box27686_9_gram654_run0 0 0 3 7 (103333483620430) true = box27686_9_gram654_right := by decide +kernel

private def box27686_9_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram654_left.bind (run row27686Orientation.signs 26 0x98b69675978386719541762196b8617586717621984061a58073a6537653635284a1632052738173217384903270a37153717031))).map Grid.toRows)
private def box27686_9_gram655_run0 : Option (Grid 12) := box27686_9_gram655_run0Rows.map Grid.ofRows
private theorem box27686_9_gram655_run0_eq : (box27686_9_gram654_left.bind (run row27686Orientation.signs 26 0x98b69675978386719541762196b8617586717621984061a58073a6537653635284a1632052738173217384903270a37153717031)) = box27686_9_gram655_run0 := by decide +kernel

private theorem box27686_9_gram655_run : box27686_9_gram654_left.bind (run row27686Orientation.signs 26 0x98b69675978386719541762196b8617586717621984061a58073a6537653635284a1632052738173217384903270a37153717031) = box27686_9_gram655_run0 :=
  box27686_9_gram655_run0_eq

def box27686_9_gram655 : Tree 12 := .close 26 0x98b69675978386719541762196b8617586717621984061a58073a6537653635284a1632052738173217384903270a37153717031
private theorem box27686_9_gram655_checked : box27686_9_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram654_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram655_run (by decide +kernel)

private def box27686_9_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram654_right.bind (run row27686Orientation.signs 32 0x4098908798b6967586757632637086b960a996b863a8a6857653967260729541983192a0a6906370864086b996b8a974978381738073765364539672607287a185a184a163719831903192a043908640632061a5a685a97497839183857381738073765364536472607287a185a184a1a0816371a2714051983190315031849032709830632061a5a685a98391838573427381732173a0738073507376536072a3715371437170313270))).map Grid.toRows)
private def box27686_9_gram656_run0 : Option (Grid 12) := box27686_9_gram656_run0Rows.map Grid.ofRows
private theorem box27686_9_gram656_run0_eq : (box27686_9_gram654_right.bind (run row27686Orientation.signs 32 0x4098908798b6967586757632637086b960a996b863a8a6857653967260729541983192a0a6906370864086b996b8a974978381738073765364539672607287a185a184a163719831903192a043908640632061a5a685a97497839183857381738073765364536472607287a185a184a1a0816371a2714051983190315031849032709830632061a5a685a98391838573427381732173a0738073507376536072a3715371437170313270)) = box27686_9_gram656_run0 := by decide +kernel

private def box27686_9_gram656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram656_run0.bind (run row27686Orientation.signs 32 0x4098908798b6967586757632637086b960a996b863a8a6857653967260729541983192a0a6906370864086b996b8a974978381738073765364539672607287a185a184a163719831903192a043908640632061a5a685a974978391838573817380737653645364726072))).map Grid.toRows)
private def box27686_9_gram656_run32 : Option (Grid 12) := box27686_9_gram656_run32Rows.map Grid.ofRows
private theorem box27686_9_gram656_run32_eq : (box27686_9_gram656_run0.bind (run row27686Orientation.signs 32 0x4098908798b6967586757632637086b960a996b863a8a6857653967260729541983192a0a6906370864086b996b8a974978381738073765364539672607287a185a184a163719831903192a043908640632061a5a685a974978391838573817380737653645364726072)) = box27686_9_gram656_run32 := by decide +kernel

private def box27686_9_gram656_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram656_run32.bind (run row27686Orientation.signs 21 0x4098908798b6967586757632637086b960a996b863a8a6857653967260729541983192a0a69063708640))).map Grid.toRows)
private def box27686_9_gram656_run64 : Option (Grid 12) := box27686_9_gram656_run64Rows.map Grid.ofRows
private theorem box27686_9_gram656_run64_eq : (box27686_9_gram656_run32.bind (run row27686Orientation.signs 21 0x4098908798b6967586757632637086b960a996b863a8a6857653967260729541983192a0a69063708640)) = box27686_9_gram656_run64 := by decide +kernel

private theorem box27686_9_gram656_run : box27686_9_gram654_right.bind (run row27686Orientation.signs 85 0x4098908798b6967586757632637086b960a996b863a8a6857653967260729541983192a0a6906370864086b996b8a974978381738073765364539672607287a185a184a163719831903192a043908640632061a5a685a97497839183857381738073765364536472607287a185a184a1a0816371a2714051983190315031849032709830632061a5a685a98391838573427381732173a0738073507376536072a3715371437170313270) = box27686_9_gram656_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x4098908798b6967586757632637086b960a996b863a8a6857653967260729541983192a0a6906370864086b996b8a974978381738073765364539672607287a185a184a163719831903192a043908640632061a5a685a97497839183857381738073765364536472607287a185a184a1a0816371a2714051983190315031849032709830632061a5a685a98391838573427381732173a0738073507376536072a3715371437170313270 box27686_9_gram656_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x4098908798b6967586757632637086b960a996b863a8a6857653967260729541983192a0a6906370864086b996b8a974978381738073765364539672607287a185a184a163719831903192a043908640632061a5a685a974978391838573817380737653645364726072 box27686_9_gram656_run32_eq (box27686_9_gram656_run64_eq))

def box27686_9_gram656 : Tree 12 := .close 85 0x4098908798b6967586757632637086b960a996b863a8a6857653967260729541983192a0a6906370864086b996b8a974978381738073765364539672607287a185a184a163719831903192a043908640632061a5a685a97497839183857381738073765364536472607287a185a184a1a0816371a2714051983190315031849032709830632061a5a685a98391838573427381732173a0738073507376536072a3715371437170313270
private theorem box27686_9_gram656_checked : box27686_9_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram654_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram656_run (by decide +kernel)

def box27686_9_gram654 : Tree 12 := .split 16 0x76536320607276536320607287a184a18571547153718473817387a175a1a471 3 7 (103333483620430) box27686_9_gram655 box27686_9_gram656
private theorem box27686_9_gram654_checked : box27686_9_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram653_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram654_run box27686_9_gram654_left_eq box27686_9_gram654_right_eq box27686_9_gram655_checked box27686_9_gram656_checked

private def box27686_9_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram653_right.bind (run row27686Orientation.signs 17 0x7653607287a184a043906320817376536072547153714051507375a154a1a4716320))).map Grid.toRows)
private def box27686_9_gram657_run0 : Option (Grid 12) := box27686_9_gram657_run0Rows.map Grid.ofRows
private theorem box27686_9_gram657_run0_eq : (box27686_9_gram653_right.bind (run row27686Orientation.signs 17 0x7653607287a184a043906320817376536072547153714051507375a154a1a4716320)) = box27686_9_gram657_run0 := by decide +kernel

private theorem box27686_9_gram657_run : box27686_9_gram653_right.bind (run row27686Orientation.signs 17 0x7653607287a184a043906320817376536072547153714051507375a154a1a4716320) = box27686_9_gram657_run0 :=
  box27686_9_gram657_run0_eq

private def box27686_9_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram657_run0 0 0 3 7 (103333483620430) false).map Grid.toRows)
private def box27686_9_gram657_left : Option (Grid 12) := box27686_9_gram657_leftRows.map Grid.ofRows
private theorem box27686_9_gram657_left_eq : splitChild? row27686Orientation.signs box27686_9_gram657_run0 0 0 3 7 (103333483620430) false = box27686_9_gram657_left := by decide +kernel

private def box27686_9_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram657_run0 0 0 3 7 (103333483620430) true).map Grid.toRows)
private def box27686_9_gram657_right : Option (Grid 12) := box27686_9_gram657_rightRows.map Grid.ofRows
private theorem box27686_9_gram657_right_eq : splitChild? row27686Orientation.signs box27686_9_gram657_run0 0 0 3 7 (103333483620430) true = box27686_9_gram657_right := by decide +kernel

private def box27686_9_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram657_left.bind (run row27686Orientation.signs 32 0x826186b996b89675867561759541762186a561a5857382739173a65376539672635292a06320a9749783a27352732173a072607287a132709830a983a2738173a0738073a37153717031))).map Grid.toRows)
private def box27686_9_gram658_run0 : Option (Grid 12) := box27686_9_gram658_run0Rows.map Grid.ofRows
private theorem box27686_9_gram658_run0_eq : (box27686_9_gram657_left.bind (run row27686Orientation.signs 32 0x826186b996b89675867561759541762186a561a5857382739173a65376539672635292a06320a9749783a27352732173a072607287a132709830a983a2738173a0738073a37153717031)) = box27686_9_gram658_run0 := by decide +kernel

private def box27686_9_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram658_run0.bind (run row27686Orientation.signs 5 0x826186b996b896758675))).map Grid.toRows)
private def box27686_9_gram658_run32 : Option (Grid 12) := box27686_9_gram658_run32Rows.map Grid.ofRows
private theorem box27686_9_gram658_run32_eq : (box27686_9_gram658_run0.bind (run row27686Orientation.signs 5 0x826186b996b896758675)) = box27686_9_gram658_run32 := by decide +kernel

private theorem box27686_9_gram658_run : box27686_9_gram657_left.bind (run row27686Orientation.signs 37 0x826186b996b89675867561759541762186a561a5857382739173a65376539672635292a06320a9749783a27352732173a072607287a132709830a983a2738173a0738073a37153717031) = box27686_9_gram658_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b996b89675867561759541762186a561a5857382739173a65376539672635292a06320a9749783a27352732173a072607287a132709830a983a2738173a0738073a37153717031 box27686_9_gram658_run0_eq (box27686_9_gram658_run32_eq)

def box27686_9_gram658 : Tree 12 := .close 37 0x826186b996b89675867561759541762186a561a5857382739173a65376539672635292a06320a9749783a27352732173a072607287a132709830a983a2738173a0738073a37153717031
private theorem box27686_9_gram658_checked : box27686_9_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram657_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram658_run (by decide +kernel)

private def box27686_9_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram657_right.bind (run row27686Orientation.signs 32 0x96b886406453607263526370769296726472607292a096b8a974978342737692864096b880736453607287a184a14051439086409830632081738073645376929672607284a150a1405192a04390632096b8a97497837653a072607287a150a1a271864098306320527381732173807376536453a072607287a184a1a2714051503184a084903270632043a7a98381732173a0738073507376536072a37163715371703132706320))).map Grid.toRows)
private def box27686_9_gram659_run0 : Option (Grid 12) := box27686_9_gram659_run0Rows.map Grid.ofRows
private theorem box27686_9_gram659_run0_eq : (box27686_9_gram657_right.bind (run row27686Orientation.signs 32 0x96b886406453607263526370769296726472607292a096b8a974978342737692864096b880736453607287a184a14051439086409830632081738073645376929672607284a150a1405192a04390632096b8a97497837653a072607287a150a1a271864098306320527381732173807376536453a072607287a184a1a2714051503184a084903270632043a7a98381732173a0738073507376536072a37163715371703132706320)) = box27686_9_gram659_run0 := by decide +kernel

private def box27686_9_gram659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram659_run0.bind (run row27686Orientation.signs 32 0x96b886406453607263526370769296726472607292a096b8a974978342737692864096b880736453607287a184a14051439086409830632081738073645376929672607284a150a1405192a04390632096b8a97497837653a072607287a150a1a271864098306320))).map Grid.toRows)
private def box27686_9_gram659_run32 : Option (Grid 12) := box27686_9_gram659_run32Rows.map Grid.ofRows
private theorem box27686_9_gram659_run32_eq : (box27686_9_gram659_run0.bind (run row27686Orientation.signs 32 0x96b886406453607263526370769296726472607292a096b8a974978342737692864096b880736453607287a184a14051439086409830632081738073645376929672607284a150a1405192a04390632096b8a97497837653a072607287a150a1a271864098306320)) = box27686_9_gram659_run32 := by decide +kernel

private def box27686_9_gram659_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram659_run32.bind (run row27686Orientation.signs 20 0x96b886406453607263526370769296726472607292a096b8a974978342737692864096b880736453))).map Grid.toRows)
private def box27686_9_gram659_run64 : Option (Grid 12) := box27686_9_gram659_run64Rows.map Grid.ofRows
private theorem box27686_9_gram659_run64_eq : (box27686_9_gram659_run32.bind (run row27686Orientation.signs 20 0x96b886406453607263526370769296726472607292a096b8a974978342737692864096b880736453)) = box27686_9_gram659_run64 := by decide +kernel

private theorem box27686_9_gram659_run : box27686_9_gram657_right.bind (run row27686Orientation.signs 84 0x96b886406453607263526370769296726472607292a096b8a974978342737692864096b880736453607287a184a14051439086409830632081738073645376929672607284a150a1405192a04390632096b8a97497837653a072607287a150a1a271864098306320527381732173807376536453a072607287a184a1a2714051503184a084903270632043a7a98381732173a0738073507376536072a37163715371703132706320) = box27686_9_gram659_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x96b886406453607263526370769296726472607292a096b8a974978342737692864096b880736453607287a184a14051439086409830632081738073645376929672607284a150a1405192a04390632096b8a97497837653a072607287a150a1a271864098306320527381732173807376536453a072607287a184a1a2714051503184a084903270632043a7a98381732173a0738073507376536072a37163715371703132706320 box27686_9_gram659_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x96b886406453607263526370769296726472607292a096b8a974978342737692864096b880736453607287a184a14051439086409830632081738073645376929672607284a150a1405192a04390632096b8a97497837653a072607287a150a1a271864098306320 box27686_9_gram659_run32_eq (box27686_9_gram659_run64_eq))

private def box27686_9_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram659_run64 0 0 1 7 (-24293725204006) false).map Grid.toRows)
private def box27686_9_gram659_left : Option (Grid 12) := box27686_9_gram659_leftRows.map Grid.ofRows
private theorem box27686_9_gram659_left_eq : splitChild? row27686Orientation.signs box27686_9_gram659_run64 0 0 1 7 (-24293725204006) false = box27686_9_gram659_left := by decide +kernel

private def box27686_9_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram659_run64 0 0 1 7 (-24293725204006) true).map Grid.toRows)
private def box27686_9_gram659_right : Option (Grid 12) := box27686_9_gram659_rightRows.map Grid.ofRows
private theorem box27686_9_gram659_right_eq : splitChild? row27686Orientation.signs box27686_9_gram659_run64 0 0 1 7 (-24293725204006) true = box27686_9_gram659_right := by decide +kernel

private def box27686_9_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram659_left.bind (run row27686Orientation.signs 22 0x98b69675867597839753857195418541762121a0983061a5917491838173a0738073a6535471a37153717031))).map Grid.toRows)
private def box27686_9_gram660_run0 : Option (Grid 12) := box27686_9_gram660_run0Rows.map Grid.ofRows
private theorem box27686_9_gram660_run0_eq : (box27686_9_gram659_left.bind (run row27686Orientation.signs 22 0x98b69675867597839753857195418541762121a0983061a5917491838173a0738073a6535471a37153717031)) = box27686_9_gram660_run0 := by decide +kernel

private theorem box27686_9_gram660_run : box27686_9_gram659_left.bind (run row27686Orientation.signs 22 0x98b69675867597839753857195418541762121a0983061a5917491838173a0738073a6535471a37153717031) = box27686_9_gram660_run0 :=
  box27686_9_gram660_run0_eq

def box27686_9_gram660 : Tree 12 := .close 22 0x98b69675867597839753857195418541762121a0983061a5917491838173a0738073a6535471a37153717031
private theorem box27686_9_gram660_checked : box27686_9_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram659_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram660_run (by decide +kernel)

private def box27686_9_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram659_right.bind (run row27686Orientation.signs 32 0x4098908798b696758675978385738073975387a185715371405195415031762184a021a0983021a761a58173a0738073a6539143a072635287a175a1a4715471a37153714371a2717031))).map Grid.toRows)
private def box27686_9_gram661_run0 : Option (Grid 12) := box27686_9_gram661_run0Rows.map Grid.ofRows
private theorem box27686_9_gram661_run0_eq : (box27686_9_gram659_right.bind (run row27686Orientation.signs 32 0x4098908798b696758675978385738073975387a185715371405195415031762184a021a0983021a761a58173a0738073a6539143a072635287a175a1a4715471a37153714371a2717031)) = box27686_9_gram661_run0 := by decide +kernel

private def box27686_9_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram661_run0.bind (run row27686Orientation.signs 5 0x4098908798b696758675))).map Grid.toRows)
private def box27686_9_gram661_run32 : Option (Grid 12) := box27686_9_gram661_run32Rows.map Grid.ofRows
private theorem box27686_9_gram661_run32_eq : (box27686_9_gram661_run0.bind (run row27686Orientation.signs 5 0x4098908798b696758675)) = box27686_9_gram661_run32 := by decide +kernel

private theorem box27686_9_gram661_run : box27686_9_gram659_right.bind (run row27686Orientation.signs 37 0x4098908798b696758675978385738073975387a185715371405195415031762184a021a0983021a761a58173a0738073a6539143a072635287a175a1a4715471a37153714371a2717031) = box27686_9_gram661_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x4098908798b696758675978385738073975387a185715371405195415031762184a021a0983021a761a58173a0738073a6539143a072635287a175a1a4715471a37153714371a2717031 box27686_9_gram661_run0_eq (box27686_9_gram661_run32_eq)

def box27686_9_gram661 : Tree 12 := .close 37 0x4098908798b696758675978385738073975387a185715371405195415031762184a021a0983021a761a58173a0738073a6539143a072635287a175a1a4715471a37153714371a2717031
private theorem box27686_9_gram661_checked : box27686_9_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram659_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram661_run (by decide +kernel)

def box27686_9_gram659 : Tree 12 := .split 84 0x96b886406453607263526370769296726472607292a096b8a974978342737692864096b880736453607287a184a14051439086409830632081738073645376929672607284a150a1405192a04390632096b8a97497837653a072607287a150a1a271864098306320527381732173807376536453a072607287a184a1a2714051503184a084903270632043a7a98381732173a0738073507376536072a37163715371703132706320 1 7 (-24293725204006) box27686_9_gram660 box27686_9_gram661
private theorem box27686_9_gram659_checked : box27686_9_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram657_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram659_run box27686_9_gram659_left_eq box27686_9_gram659_right_eq box27686_9_gram660_checked box27686_9_gram661_checked

def box27686_9_gram657 : Tree 12 := .split 17 0x7653607287a184a043906320817376536072547153714051507375a154a1a4716320 3 7 (103333483620430) box27686_9_gram658 box27686_9_gram659
private theorem box27686_9_gram657_checked : box27686_9_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram653_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram657_run box27686_9_gram657_left_eq box27686_9_gram657_right_eq box27686_9_gram658_checked box27686_9_gram659_checked

def box27686_9_gram653 : Tree 12 := .split 4 0x9143327043717031 1 10 (76941210275700) box27686_9_gram654 box27686_9_gram657
private theorem box27686_9_gram653_checked : box27686_9_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram651_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram653_run box27686_9_gram653_left_eq box27686_9_gram653_right_eq box27686_9_gram654_checked box27686_9_gram657_checked

def box27686_9_gram651 : Tree 12 := .split 7 0xa08198309230a0738073a3717031 1 7 (-30143445767528) box27686_9_gram652 box27686_9_gram653
private theorem box27686_9_gram651_checked : box27686_9_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram641_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram651_run box27686_9_gram651_left_eq box27686_9_gram651_right_eq box27686_9_gram652_checked box27686_9_gram653_checked

def box27686_9_gram641 : Tree 12 := .split 2 0x87a175a1 3 7 (97315743676151) box27686_9_gram642 box27686_9_gram651
theorem box27686_9_gram641_checked : box27686_9_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram640_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram641_run box27686_9_gram641_left_eq box27686_9_gram641_right_eq box27686_9_gram642_checked box27686_9_gram651_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
