module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box11.Bounds

/-! # Gram checks for row 11138 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11138_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram0_right.bind (run row11138Orientation.signs 1 0x72a4))).map Grid.toRows)
private def box11138_11_gram24_run0 : Option (Grid 12) := box11138_11_gram24_run0Rows.map Grid.ofRows
private theorem box11138_11_gram24_run0_eq : (box11138_11_gram0_right.bind (run row11138Orientation.signs 1 0x72a4)) = box11138_11_gram24_run0 := by decide +kernel

private theorem box11138_11_gram24_run : box11138_11_gram0_right.bind (run row11138Orientation.signs 1 0x72a4) = box11138_11_gram24_run0 :=
  box11138_11_gram24_run0_eq

private def box11138_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram24_run0 0 0 3 4 (104143206257738) false).map Grid.toRows)
private def box11138_11_gram24_left : Option (Grid 12) := box11138_11_gram24_leftRows.map Grid.ofRows
private theorem box11138_11_gram24_left_eq : splitChild? row11138Orientation.signs box11138_11_gram24_run0 0 0 3 4 (104143206257738) false = box11138_11_gram24_left := by decide +kernel

private def box11138_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram24_run0 0 0 3 4 (104143206257738) true).map Grid.toRows)
private def box11138_11_gram24_right : Option (Grid 12) := box11138_11_gram24_rightRows.map Grid.ofRows
private theorem box11138_11_gram24_right_eq : splitChild? row11138Orientation.signs box11138_11_gram24_run0 0 0 3 4 (104143206257738) true = box11138_11_gram24_right := by decide +kernel

private theorem box11138_11_gram25_run : box11138_11_gram24_left.bind (run row11138Orientation.signs 0 0x0) = box11138_11_gram24_left :=
  run_from_zero row11138Orientation.signs 0 box11138_11_gram24_left

private def box11138_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram24_left 0 0 4 7 (-88858824052807) false).map Grid.toRows)
private def box11138_11_gram25_left : Option (Grid 12) := box11138_11_gram25_leftRows.map Grid.ofRows
private theorem box11138_11_gram25_left_eq : splitChild? row11138Orientation.signs box11138_11_gram24_left 0 0 4 7 (-88858824052807) false = box11138_11_gram25_left := by decide +kernel

private def box11138_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram24_left 0 0 4 7 (-88858824052807) true).map Grid.toRows)
private def box11138_11_gram25_right : Option (Grid 12) := box11138_11_gram25_rightRows.map Grid.ofRows
private theorem box11138_11_gram25_right_eq : splitChild? row11138Orientation.signs box11138_11_gram24_left 0 0 4 7 (-88858824052807) true = box11138_11_gram25_right := by decide +kernel

private theorem box11138_11_gram26_run : box11138_11_gram25_left.bind (run row11138Orientation.signs 0 0x0) = box11138_11_gram25_left :=
  run_from_zero row11138Orientation.signs 0 box11138_11_gram25_left

private def box11138_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram25_left 0 0 3 4 (64819588331418) false).map Grid.toRows)
private def box11138_11_gram26_left : Option (Grid 12) := box11138_11_gram26_leftRows.map Grid.ofRows
private theorem box11138_11_gram26_left_eq : splitChild? row11138Orientation.signs box11138_11_gram25_left 0 0 3 4 (64819588331418) false = box11138_11_gram26_left := by decide +kernel

private def box11138_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram25_left 0 0 3 4 (64819588331418) true).map Grid.toRows)
private def box11138_11_gram26_right : Option (Grid 12) := box11138_11_gram26_rightRows.map Grid.ofRows
private theorem box11138_11_gram26_right_eq : splitChild? row11138Orientation.signs box11138_11_gram25_left 0 0 3 4 (64819588331418) true = box11138_11_gram26_right := by decide +kernel

private def box11138_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram26_left.bind (run row11138Orientation.signs 1 0x2140))).map Grid.toRows)
private def box11138_11_gram27_run0 : Option (Grid 12) := box11138_11_gram27_run0Rows.map Grid.ofRows
private theorem box11138_11_gram27_run0_eq : (box11138_11_gram26_left.bind (run row11138Orientation.signs 1 0x2140)) = box11138_11_gram27_run0 := by decide +kernel

private theorem box11138_11_gram27_run : box11138_11_gram26_left.bind (run row11138Orientation.signs 1 0x2140) = box11138_11_gram27_run0 :=
  box11138_11_gram27_run0_eq

private def box11138_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram27_run0 0 0 4 7 (-108752539047624) false).map Grid.toRows)
private def box11138_11_gram27_left : Option (Grid 12) := box11138_11_gram27_leftRows.map Grid.ofRows
private theorem box11138_11_gram27_left_eq : splitChild? row11138Orientation.signs box11138_11_gram27_run0 0 0 4 7 (-108752539047624) false = box11138_11_gram27_left := by decide +kernel

private def box11138_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram27_run0 0 0 4 7 (-108752539047624) true).map Grid.toRows)
private def box11138_11_gram27_right : Option (Grid 12) := box11138_11_gram27_rightRows.map Grid.ofRows
private theorem box11138_11_gram27_right_eq : splitChild? row11138Orientation.signs box11138_11_gram27_run0 0 0 4 7 (-108752539047624) true = box11138_11_gram27_right := by decide +kernel

private def box11138_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram27_left.bind (run row11138Orientation.signs 7 0xb4a993a7a296a964a67497647264))).map Grid.toRows)
private def box11138_11_gram28_run0 : Option (Grid 12) := box11138_11_gram28_run0Rows.map Grid.ofRows
private theorem box11138_11_gram28_run0_eq : (box11138_11_gram27_left.bind (run row11138Orientation.signs 7 0xb4a993a7a296a964a67497647264)) = box11138_11_gram28_run0 := by decide +kernel

private theorem box11138_11_gram28_run : box11138_11_gram27_left.bind (run row11138Orientation.signs 7 0xb4a993a7a296a964a67497647264) = box11138_11_gram28_run0 :=
  box11138_11_gram28_run0_eq

private def box11138_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram28_run0 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11138_11_gram28_left : Option (Grid 12) := box11138_11_gram28_leftRows.map Grid.ofRows
private theorem box11138_11_gram28_left_eq : splitChild? row11138Orientation.signs box11138_11_gram28_run0 0 0 3 4 (45157779368258) false = box11138_11_gram28_left := by decide +kernel

private def box11138_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram28_run0 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11138_11_gram28_right : Option (Grid 12) := box11138_11_gram28_rightRows.map Grid.ofRows
private theorem box11138_11_gram28_right_eq : splitChild? row11138Orientation.signs box11138_11_gram28_run0 0 0 3 4 (45157779368258) true = box11138_11_gram28_right := by decide +kernel

private def box11138_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram28_left.bind (run row11138Orientation.signs 16 0x427672433210327472a3a2432130321032a9a3979374213093763276637463a4))).map Grid.toRows)
private def box11138_11_gram29_run0 : Option (Grid 12) := box11138_11_gram29_run0Rows.map Grid.ofRows
private theorem box11138_11_gram29_run0_eq : (box11138_11_gram28_left.bind (run row11138Orientation.signs 16 0x427672433210327472a3a2432130321032a9a3979374213093763276637463a4)) = box11138_11_gram29_run0 := by decide +kernel

private theorem box11138_11_gram29_run : box11138_11_gram28_left.bind (run row11138Orientation.signs 16 0x427672433210327472a3a2432130321032a9a3979374213093763276637463a4) = box11138_11_gram29_run0 :=
  box11138_11_gram29_run0_eq

def box11138_11_gram29 : Tree 12 := .close 16 0x427672433210327472a3a2432130321032a9a3979374213093763276637463a4
private theorem box11138_11_gram29_checked : box11138_11_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box11138_11_gram29_run (by decide +kernel)

private def box11138_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram28_right.bind (run row11138Orientation.signs 25 0x73b8b794b394b48284629342824042868264b254847382438043937286a784a7927472a38273a8636342324063a493744031))).map Grid.toRows)
private def box11138_11_gram30_run0 : Option (Grid 12) := box11138_11_gram30_run0Rows.map Grid.ofRows
private theorem box11138_11_gram30_run0_eq : (box11138_11_gram28_right.bind (run row11138Orientation.signs 25 0x73b8b794b394b48284629342824042868264b254847382438043937286a784a7927472a38273a8636342324063a493744031)) = box11138_11_gram30_run0 := by decide +kernel

private theorem box11138_11_gram30_run : box11138_11_gram28_right.bind (run row11138Orientation.signs 25 0x73b8b794b394b48284629342824042868264b254847382438043937286a784a7927472a38273a8636342324063a493744031) = box11138_11_gram30_run0 :=
  box11138_11_gram30_run0_eq

def box11138_11_gram30 : Tree 12 := .close 25 0x73b8b794b394b48284629342824042868264b254847382438043937286a784a7927472a38273a8636342324063a493744031
private theorem box11138_11_gram30_checked : box11138_11_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box11138_11_gram30_run (by decide +kernel)

def box11138_11_gram28 : Tree 12 := .split 7 0xb4a993a7a296a964a67497647264 3 4 (45157779368258) box11138_11_gram29 box11138_11_gram30
private theorem box11138_11_gram28_checked : box11138_11_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box11138_11_gram28_run box11138_11_gram28_left_eq box11138_11_gram28_right_eq box11138_11_gram29_checked box11138_11_gram30_checked

private def box11138_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram27_right.bind (run row11138Orientation.signs 15 0x32a4a27432744273724332102196327663a472a4a6749274917497647264))).map Grid.toRows)
private def box11138_11_gram31_run0 : Option (Grid 12) := box11138_11_gram31_run0Rows.map Grid.ofRows
private theorem box11138_11_gram31_run0_eq : (box11138_11_gram27_right.bind (run row11138Orientation.signs 15 0x32a4a27432744273724332102196327663a472a4a6749274917497647264)) = box11138_11_gram31_run0 := by decide +kernel

private theorem box11138_11_gram31_run : box11138_11_gram27_right.bind (run row11138Orientation.signs 15 0x32a4a27432744273724332102196327663a472a4a6749274917497647264) = box11138_11_gram31_run0 :=
  box11138_11_gram31_run0_eq

def box11138_11_gram31 : Tree 12 := .close 15 0x32a4a27432744273724332102196327663a472a4a6749274917497647264
private theorem box11138_11_gram31_checked : box11138_11_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box11138_11_gram31_run (by decide +kernel)

def box11138_11_gram27 : Tree 12 := .split 1 0x2140 4 7 (-108752539047624) box11138_11_gram28 box11138_11_gram31
private theorem box11138_11_gram27_checked : box11138_11_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box11138_11_gram27_run box11138_11_gram27_left_eq box11138_11_gram27_right_eq box11138_11_gram28_checked box11138_11_gram31_checked

private def box11138_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram26_right.bind (run row11138Orientation.signs 6 0xa043a042427672a332404031))).map Grid.toRows)
private def box11138_11_gram32_run0 : Option (Grid 12) := box11138_11_gram32_run0Rows.map Grid.ofRows
private theorem box11138_11_gram32_run0_eq : (box11138_11_gram26_right.bind (run row11138Orientation.signs 6 0xa043a042427672a332404031)) = box11138_11_gram32_run0 := by decide +kernel

private theorem box11138_11_gram32_run : box11138_11_gram26_right.bind (run row11138Orientation.signs 6 0xa043a042427672a332404031) = box11138_11_gram32_run0 :=
  box11138_11_gram32_run0_eq

private def box11138_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram32_run0 0 0 4 7 (-108752539047624) false).map Grid.toRows)
private def box11138_11_gram32_left : Option (Grid 12) := box11138_11_gram32_leftRows.map Grid.ofRows
private theorem box11138_11_gram32_left_eq : splitChild? row11138Orientation.signs box11138_11_gram32_run0 0 0 4 7 (-108752539047624) false = box11138_11_gram32_left := by decide +kernel

private def box11138_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram32_run0 0 0 4 7 (-108752539047624) true).map Grid.toRows)
private def box11138_11_gram32_right : Option (Grid 12) := box11138_11_gram32_rightRows.map Grid.ofRows
private theorem box11138_11_gram32_right_eq : splitChild? row11138Orientation.signs box11138_11_gram32_run0 0 0 4 7 (-108752539047624) true = box11138_11_gram32_right := by decide +kernel

private def box11138_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram32_left.bind (run row11138Orientation.signs 9 0x93a7a9649062b4a960a4a974a67492749764))).map Grid.toRows)
private def box11138_11_gram33_run0 : Option (Grid 12) := box11138_11_gram33_run0Rows.map Grid.ofRows
private theorem box11138_11_gram33_run0_eq : (box11138_11_gram32_left.bind (run row11138Orientation.signs 9 0x93a7a9649062b4a960a4a974a67492749764)) = box11138_11_gram33_run0 := by decide +kernel

private theorem box11138_11_gram33_run : box11138_11_gram32_left.bind (run row11138Orientation.signs 9 0x93a7a9649062b4a960a4a974a67492749764) = box11138_11_gram33_run0 :=
  box11138_11_gram33_run0_eq

private def box11138_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram33_run0 0 0 3 4 (84481397294578) false).map Grid.toRows)
private def box11138_11_gram33_left : Option (Grid 12) := box11138_11_gram33_leftRows.map Grid.ofRows
private theorem box11138_11_gram33_left_eq : splitChild? row11138Orientation.signs box11138_11_gram33_run0 0 0 3 4 (84481397294578) false = box11138_11_gram33_left := by decide +kernel

private def box11138_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram33_run0 0 0 3 4 (84481397294578) true).map Grid.toRows)
private def box11138_11_gram33_right : Option (Grid 12) := box11138_11_gram33_rightRows.map Grid.ofRows
private theorem box11138_11_gram33_right_eq : splitChild? row11138Orientation.signs box11138_11_gram33_run0 0 0 3 4 (84481397294578) true = box11138_11_gram33_right := by decide +kernel

private def box11138_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram33_left.bind (run row11138Orientation.signs 32 0x42b8b4974286b493b783b2438462b34282403240b398427672a3b4938273b243804384629340824084b9b39898a772648273a863904380438462906263429340324084b998a786a760a490748273a8639243a04393626342704240313240))).map Grid.toRows)
private def box11138_11_gram34_run0 : Option (Grid 12) := box11138_11_gram34_run0Rows.map Grid.ofRows
private theorem box11138_11_gram34_run0_eq : (box11138_11_gram33_left.bind (run row11138Orientation.signs 32 0x42b8b4974286b493b783b2438462b34282403240b398427672a3b4938273b243804384629340824084b9b39898a772648273a863904380438462906263429340324084b998a786a760a490748273a8639243a04393626342704240313240)) = box11138_11_gram34_run0 := by decide +kernel

private def box11138_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram34_run0.bind (run row11138Orientation.signs 15 0x42b8b4974286b493b783b2438462b34282403240b398427672a3b4938273))).map Grid.toRows)
private def box11138_11_gram34_run32 : Option (Grid 12) := box11138_11_gram34_run32Rows.map Grid.ofRows
private theorem box11138_11_gram34_run32_eq : (box11138_11_gram34_run0.bind (run row11138Orientation.signs 15 0x42b8b4974286b493b783b2438462b34282403240b398427672a3b4938273)) = box11138_11_gram34_run32 := by decide +kernel

private theorem box11138_11_gram34_run : box11138_11_gram33_left.bind (run row11138Orientation.signs 47 0x42b8b4974286b493b783b2438462b34282403240b398427672a3b4938273b243804384629340824084b9b39898a772648273a863904380438462906263429340324084b998a786a760a490748273a8639243a04393626342704240313240) = box11138_11_gram34_run32 :=
  run_from_eq row11138Orientation.signs 32 15 0x42b8b4974286b493b783b2438462b34282403240b398427672a3b4938273b243804384629340824084b9b39898a772648273a863904380438462906263429340324084b998a786a760a490748273a8639243a04393626342704240313240 box11138_11_gram34_run0_eq (box11138_11_gram34_run32_eq)

def box11138_11_gram34 : Tree 12 := .close 47 0x42b8b4974286b493b783b2438462b34282403240b398427672a3b4938273b243804384629340824084b9b39898a772648273a863904380438462906263429340324084b998a786a760a490748273a8639243a04393626342704240313240
private theorem box11138_11_gram34_checked : box11138_11_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box11138_11_gram34_run (by decide +kernel)

private def box11138_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram33_right.bind (run row11138Orientation.signs 30 0x42b8b4974286b493b7838273b243b34272613240b3984286b493b243214393408240324084b9b39898a786a79374907484738273a863634240313240))).map Grid.toRows)
private def box11138_11_gram35_run0 : Option (Grid 12) := box11138_11_gram35_run0Rows.map Grid.ofRows
private theorem box11138_11_gram35_run0_eq : (box11138_11_gram33_right.bind (run row11138Orientation.signs 30 0x42b8b4974286b493b7838273b243b34272613240b3984286b493b243214393408240324084b9b39898a786a79374907484738273a863634240313240)) = box11138_11_gram35_run0 := by decide +kernel

private theorem box11138_11_gram35_run : box11138_11_gram33_right.bind (run row11138Orientation.signs 30 0x42b8b4974286b493b7838273b243b34272613240b3984286b493b243214393408240324084b9b39898a786a79374907484738273a863634240313240) = box11138_11_gram35_run0 :=
  box11138_11_gram35_run0_eq

def box11138_11_gram35 : Tree 12 := .close 30 0x42b8b4974286b493b7838273b243b34272613240b3984286b493b243214393408240324084b9b39898a786a79374907484738273a863634240313240
private theorem box11138_11_gram35_checked : box11138_11_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box11138_11_gram35_run (by decide +kernel)

def box11138_11_gram33 : Tree 12 := .split 9 0x93a7a9649062b4a960a4a974a67492749764 3 4 (84481397294578) box11138_11_gram34 box11138_11_gram35
private theorem box11138_11_gram33_checked : box11138_11_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box11138_11_gram33_run box11138_11_gram33_left_eq box11138_11_gram33_right_eq box11138_11_gram34_checked box11138_11_gram35_checked

private def box11138_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram32_right.bind (run row11138Orientation.signs 22 0x84a7a872824084a7a8728462824084a7a8728462824084a7a87284628273936263424276a674927497647264))).map Grid.toRows)
private def box11138_11_gram36_run0 : Option (Grid 12) := box11138_11_gram36_run0Rows.map Grid.ofRows
private theorem box11138_11_gram36_run0_eq : (box11138_11_gram32_right.bind (run row11138Orientation.signs 22 0x84a7a872824084a7a8728462824084a7a8728462824084a7a87284628273936263424276a674927497647264)) = box11138_11_gram36_run0 := by decide +kernel

private theorem box11138_11_gram36_run : box11138_11_gram32_right.bind (run row11138Orientation.signs 22 0x84a7a872824084a7a8728462824084a7a8728462824084a7a87284628273936263424276a674927497647264) = box11138_11_gram36_run0 :=
  box11138_11_gram36_run0_eq

private def box11138_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram36_run0 0 0 3 4 (84481397294578) false).map Grid.toRows)
private def box11138_11_gram36_left : Option (Grid 12) := box11138_11_gram36_leftRows.map Grid.ofRows
private theorem box11138_11_gram36_left_eq : splitChild? row11138Orientation.signs box11138_11_gram36_run0 0 0 3 4 (84481397294578) false = box11138_11_gram36_left := by decide +kernel

private def box11138_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram36_run0 0 0 3 4 (84481397294578) true).map Grid.toRows)
private def box11138_11_gram36_right : Option (Grid 12) := box11138_11_gram36_rightRows.map Grid.ofRows
private theorem box11138_11_gram36_right_eq : splitChild? row11138Orientation.signs box11138_11_gram36_run0 0 0 3 4 (84481397294578) true = box11138_11_gram36_right := by decide +kernel

private def box11138_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram36_left.bind (run row11138Orientation.signs 10 0x3284327482647264428384738273724384323240))).map Grid.toRows)
private def box11138_11_gram37_run0 : Option (Grid 12) := box11138_11_gram37_run0Rows.map Grid.ofRows
private theorem box11138_11_gram37_run0_eq : (box11138_11_gram36_left.bind (run row11138Orientation.signs 10 0x3284327482647264428384738273724384323240)) = box11138_11_gram37_run0 := by decide +kernel

private theorem box11138_11_gram37_run : box11138_11_gram36_left.bind (run row11138Orientation.signs 10 0x3284327482647264428384738273724384323240) = box11138_11_gram37_run0 :=
  box11138_11_gram37_run0_eq

def box11138_11_gram37 : Tree 12 := .close 10 0x3284327482647264428384738273724384323240
private theorem box11138_11_gram37_checked : box11138_11_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box11138_11_gram37_run (by decide +kernel)

private def box11138_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram36_right.bind (run row11138Orientation.signs 32 0xb39898a793a7508660a4a9648273807365a254a250a2a872a372a0427042a63284329340824084b9b4a998a786a7a964a26472648273a87290626342843282403240427660a4726472404276907472a37042904140313240))).map Grid.toRows)
private def box11138_11_gram38_run0 : Option (Grid 12) := box11138_11_gram38_run0Rows.map Grid.ofRows
private theorem box11138_11_gram38_run0_eq : (box11138_11_gram36_right.bind (run row11138Orientation.signs 32 0xb39898a793a7508660a4a9648273807365a254a250a2a872a372a0427042a63284329340824084b9b4a998a786a7a964a26472648273a87290626342843282403240427660a4726472404276907472a37042904140313240)) = box11138_11_gram38_run0 := by decide +kernel

private def box11138_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram38_run0.bind (run row11138Orientation.signs 12 0xb39898a793a7508660a4a9648273807365a254a250a2a872))).map Grid.toRows)
private def box11138_11_gram38_run32 : Option (Grid 12) := box11138_11_gram38_run32Rows.map Grid.ofRows
private theorem box11138_11_gram38_run32_eq : (box11138_11_gram38_run0.bind (run row11138Orientation.signs 12 0xb39898a793a7508660a4a9648273807365a254a250a2a872)) = box11138_11_gram38_run32 := by decide +kernel

private theorem box11138_11_gram38_run : box11138_11_gram36_right.bind (run row11138Orientation.signs 44 0xb39898a793a7508660a4a9648273807365a254a250a2a872a372a0427042a63284329340824084b9b4a998a786a7a964a26472648273a87290626342843282403240427660a4726472404276907472a37042904140313240) = box11138_11_gram38_run32 :=
  run_from_eq row11138Orientation.signs 32 12 0xb39898a793a7508660a4a9648273807365a254a250a2a872a372a0427042a63284329340824084b9b4a998a786a7a964a26472648273a87290626342843282403240427660a4726472404276907472a37042904140313240 box11138_11_gram38_run0_eq (box11138_11_gram38_run32_eq)

private def box11138_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram38_run32 0 0 4 7 (-98805681550216) false).map Grid.toRows)
private def box11138_11_gram38_left : Option (Grid 12) := box11138_11_gram38_leftRows.map Grid.ofRows
private theorem box11138_11_gram38_left_eq : splitChild? row11138Orientation.signs box11138_11_gram38_run32 0 0 4 7 (-98805681550216) false = box11138_11_gram38_left := by decide +kernel

private def box11138_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram38_run32 0 0 4 7 (-98805681550216) true).map Grid.toRows)
private def box11138_11_gram38_right : Option (Grid 12) := box11138_11_gram38_rightRows.map Grid.ofRows
private theorem box11138_11_gram38_right_eq : splitChild? row11138Orientation.signs box11138_11_gram38_run32 0 0 4 7 (-98805681550216) true = box11138_11_gram38_right := by decide +kernel

private def box11138_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram38_left.bind (run row11138Orientation.signs 23 0x842084b998a782b5a964b243b4828540824084b9b4a9b39898a793a7508660a4a974a6749764b243a87284328240))).map Grid.toRows)
private def box11138_11_gram39_run0 : Option (Grid 12) := box11138_11_gram39_run0Rows.map Grid.ofRows
private theorem box11138_11_gram39_run0_eq : (box11138_11_gram38_left.bind (run row11138Orientation.signs 23 0x842084b998a782b5a964b243b4828540824084b9b4a9b39898a793a7508660a4a974a6749764b243a87284328240)) = box11138_11_gram39_run0 := by decide +kernel

private theorem box11138_11_gram39_run : box11138_11_gram38_left.bind (run row11138Orientation.signs 23 0x842084b998a782b5a964b243b4828540824084b9b4a9b39898a793a7508660a4a974a6749764b243a87284328240) = box11138_11_gram39_run0 :=
  box11138_11_gram39_run0_eq

def box11138_11_gram39 : Tree 12 := .close 23 0x842084b998a782b5a964b243b4828540824084b9b4a9b39898a793a7508660a4a974a6749764b243a87284328240
private theorem box11138_11_gram39_checked : box11138_11_gram39.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box11138_11_gram39_run (by decide +kernel)

private def box11138_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram38_right.bind (run row11138Orientation.signs 29 0x6583865365a253626342534254808450324085b995b898a786a795a65086a276427660a4a974a674976472648073a87270428432854082407240))).map Grid.toRows)
private def box11138_11_gram40_run0 : Option (Grid 12) := box11138_11_gram40_run0Rows.map Grid.ofRows
private theorem box11138_11_gram40_run0_eq : (box11138_11_gram38_right.bind (run row11138Orientation.signs 29 0x6583865365a253626342534254808450324085b995b898a786a795a65086a276427660a4a974a674976472648073a87270428432854082407240)) = box11138_11_gram40_run0 := by decide +kernel

private theorem box11138_11_gram40_run : box11138_11_gram38_right.bind (run row11138Orientation.signs 29 0x6583865365a253626342534254808450324085b995b898a786a795a65086a276427660a4a974a674976472648073a87270428432854082407240) = box11138_11_gram40_run0 :=
  box11138_11_gram40_run0_eq

def box11138_11_gram40 : Tree 12 := .close 29 0x6583865365a253626342534254808450324085b995b898a786a795a65086a276427660a4a974a674976472648073a87270428432854082407240
private theorem box11138_11_gram40_checked : box11138_11_gram40.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box11138_11_gram40_run (by decide +kernel)

def box11138_11_gram38 : Tree 12 := .split 44 0xb39898a793a7508660a4a9648273807365a254a250a2a872a372a0427042a63284329340824084b9b4a998a786a7a964a26472648273a87290626342843282403240427660a4726472404276907472a37042904140313240 4 7 (-98805681550216) box11138_11_gram39 box11138_11_gram40
private theorem box11138_11_gram38_checked : box11138_11_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box11138_11_gram38_run box11138_11_gram38_left_eq box11138_11_gram38_right_eq box11138_11_gram39_checked box11138_11_gram40_checked

def box11138_11_gram36 : Tree 12 := .split 22 0x84a7a872824084a7a8728462824084a7a8728462824084a7a87284628273936263424276a674927497647264 3 4 (84481397294578) box11138_11_gram37 box11138_11_gram38
private theorem box11138_11_gram36_checked : box11138_11_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box11138_11_gram36_run box11138_11_gram36_left_eq box11138_11_gram36_right_eq box11138_11_gram37_checked box11138_11_gram38_checked

def box11138_11_gram32 : Tree 12 := .split 6 0xa043a042427672a332404031 4 7 (-108752539047624) box11138_11_gram33 box11138_11_gram36
private theorem box11138_11_gram32_checked : box11138_11_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box11138_11_gram32_run box11138_11_gram32_left_eq box11138_11_gram32_right_eq box11138_11_gram33_checked box11138_11_gram36_checked

def box11138_11_gram26 : Tree 12 := .split 0 0x0 3 4 (64819588331418) box11138_11_gram27 box11138_11_gram32
private theorem box11138_11_gram26_checked : box11138_11_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box11138_11_gram26_run box11138_11_gram26_left_eq box11138_11_gram26_right_eq box11138_11_gram27_checked box11138_11_gram32_checked

private def box11138_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram25_right.bind (run row11138Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11138_11_gram41_run0 : Option (Grid 12) := box11138_11_gram41_run0Rows.map Grid.ofRows
private theorem box11138_11_gram41_run0_eq : (box11138_11_gram25_right.bind (run row11138Orientation.signs 2 0xa065a674)) = box11138_11_gram41_run0 := by decide +kernel

private theorem box11138_11_gram41_run : box11138_11_gram25_right.bind (run row11138Orientation.signs 2 0xa065a674) = box11138_11_gram41_run0 :=
  box11138_11_gram41_run0_eq

def box11138_11_gram41 : Tree 12 := .close 2 0xa065a674
private theorem box11138_11_gram41_checked : box11138_11_gram41.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box11138_11_gram41_run (by decide +kernel)

def box11138_11_gram25 : Tree 12 := .split 0 0x0 4 7 (-88858824052807) box11138_11_gram26 box11138_11_gram41
private theorem box11138_11_gram25_checked : box11138_11_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box11138_11_gram25_run box11138_11_gram25_left_eq box11138_11_gram25_right_eq box11138_11_gram26_checked box11138_11_gram41_checked

private def box11138_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram24_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_11_gram42_run0 : Option (Grid 12) := box11138_11_gram42_run0Rows.map Grid.ofRows
private theorem box11138_11_gram42_run0_eq : (box11138_11_gram24_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_11_gram42_run0 := by decide +kernel

private theorem box11138_11_gram42_run : box11138_11_gram24_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_11_gram42_run0 :=
  box11138_11_gram42_run0_eq

def box11138_11_gram42 : Tree 12 := .close 1 0x3041
private theorem box11138_11_gram42_checked : box11138_11_gram42.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box11138_11_gram42_run (by decide +kernel)

def box11138_11_gram24 : Tree 12 := .split 1 0x72a4 3 4 (104143206257738) box11138_11_gram25 box11138_11_gram42
theorem box11138_11_gram24_checked : box11138_11_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11138_11_gram24_run box11138_11_gram24_left_eq box11138_11_gram24_right_eq box11138_11_gram25_checked box11138_11_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
