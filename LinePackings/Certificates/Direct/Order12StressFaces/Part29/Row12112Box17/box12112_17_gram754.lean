module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_17_gram754_run : box12112_17_gram454_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram454_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram454_right

private def box12112_17_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram454_right 0 0 2 8 (-114943392244299) false).map Grid.toRows)
private def box12112_17_gram754_left : Option (Grid 12) := box12112_17_gram754_leftRows.map Grid.ofRows
private theorem box12112_17_gram754_left_eq : splitChild? row12112Orientation.signs box12112_17_gram454_right 0 0 2 8 (-114943392244299) false = box12112_17_gram754_left := by decide +kernel

private def box12112_17_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram454_right 0 0 2 8 (-114943392244299) true).map Grid.toRows)
private def box12112_17_gram754_right : Option (Grid 12) := box12112_17_gram754_rightRows.map Grid.ofRows
private theorem box12112_17_gram754_right_eq : splitChild? row12112Orientation.signs box12112_17_gram454_right 0 0 2 8 (-114943392244299) true = box12112_17_gram754_right := by decide +kernel

private theorem box12112_17_gram755_run : box12112_17_gram754_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram754_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram754_left

private def box12112_17_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram754_left 0 0 2 3 (77757263839666) false).map Grid.toRows)
private def box12112_17_gram755_left : Option (Grid 12) := box12112_17_gram755_leftRows.map Grid.ofRows
private theorem box12112_17_gram755_left_eq : splitChild? row12112Orientation.signs box12112_17_gram754_left 0 0 2 3 (77757263839666) false = box12112_17_gram755_left := by decide +kernel

private def box12112_17_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram754_left 0 0 2 3 (77757263839666) true).map Grid.toRows)
private def box12112_17_gram755_right : Option (Grid 12) := box12112_17_gram755_rightRows.map Grid.ofRows
private theorem box12112_17_gram755_right_eq : splitChild? row12112Orientation.signs box12112_17_gram754_left 0 0 2 3 (77757263839666) true = box12112_17_gram755_right := by decide +kernel

private def box12112_17_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram755_left.bind (run row12112Orientation.signs 1 0xb362))).map Grid.toRows)
private def box12112_17_gram756_run0 : Option (Grid 12) := box12112_17_gram756_run0Rows.map Grid.ofRows
private theorem box12112_17_gram756_run0_eq : (box12112_17_gram755_left.bind (run row12112Orientation.signs 1 0xb362)) = box12112_17_gram756_run0 := by decide +kernel

private theorem box12112_17_gram756_run : box12112_17_gram755_left.bind (run row12112Orientation.signs 1 0xb362) = box12112_17_gram756_run0 :=
  box12112_17_gram756_run0_eq

private def box12112_17_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram756_run0 0 0 3 6 (159420029128343) false).map Grid.toRows)
private def box12112_17_gram756_left : Option (Grid 12) := box12112_17_gram756_leftRows.map Grid.ofRows
private theorem box12112_17_gram756_left_eq : splitChild? row12112Orientation.signs box12112_17_gram756_run0 0 0 3 6 (159420029128343) false = box12112_17_gram756_left := by decide +kernel

private def box12112_17_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram756_run0 0 0 3 6 (159420029128343) true).map Grid.toRows)
private def box12112_17_gram756_right : Option (Grid 12) := box12112_17_gram756_rightRows.map Grid.ofRows
private theorem box12112_17_gram756_right_eq : splitChild? row12112Orientation.signs box12112_17_gram756_run0 0 0 3 6 (159420029128343) true = box12112_17_gram756_right := by decide +kernel

private def box12112_17_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram756_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263))).map Grid.toRows)
private def box12112_17_gram757_run0 : Option (Grid 12) := box12112_17_gram757_run0Rows.map Grid.ofRows
private theorem box12112_17_gram757_run0_eq : (box12112_17_gram756_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263)) = box12112_17_gram757_run0 := by decide +kernel

private def box12112_17_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram757_run0.bind (run row12112Orientation.signs 22 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6))).map Grid.toRows)
private def box12112_17_gram757_run32 : Option (Grid 12) := box12112_17_gram757_run32Rows.map Grid.ofRows
private theorem box12112_17_gram757_run32_eq : (box12112_17_gram757_run0.bind (run row12112Orientation.signs 22 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6)) = box12112_17_gram757_run32 := by decide +kernel

private theorem box12112_17_gram757_run : box12112_17_gram756_left.bind (run row12112Orientation.signs 54 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263) = box12112_17_gram757_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263 box12112_17_gram757_run0_eq (box12112_17_gram757_run32_eq)

private def box12112_17_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram757_run32 0 0 2 8 (-161028099272604) false).map Grid.toRows)
private def box12112_17_gram757_left : Option (Grid 12) := box12112_17_gram757_leftRows.map Grid.ofRows
private theorem box12112_17_gram757_left_eq : splitChild? row12112Orientation.signs box12112_17_gram757_run32 0 0 2 8 (-161028099272604) false = box12112_17_gram757_left := by decide +kernel

private def box12112_17_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram757_run32 0 0 2 8 (-161028099272604) true).map Grid.toRows)
private def box12112_17_gram757_right : Option (Grid 12) := box12112_17_gram757_rightRows.map Grid.ofRows
private theorem box12112_17_gram757_right_eq : splitChild? row12112Orientation.signs box12112_17_gram757_run32 0 0 2 8 (-161028099272604) true = box12112_17_gram757_right := by decide +kernel

private def box12112_17_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram757_left.bind (run row12112Orientation.signs 11 0x803232b6b387b873b362b38732b63285b873b263b362))).map Grid.toRows)
private def box12112_17_gram758_run0 : Option (Grid 12) := box12112_17_gram758_run0Rows.map Grid.ofRows
private theorem box12112_17_gram758_run0_eq : (box12112_17_gram757_left.bind (run row12112Orientation.signs 11 0x803232b6b387b873b362b38732b63285b873b263b362)) = box12112_17_gram758_run0 := by decide +kernel

private theorem box12112_17_gram758_run : box12112_17_gram757_left.bind (run row12112Orientation.signs 11 0x803232b6b387b873b362b38732b63285b873b263b362) = box12112_17_gram758_run0 :=
  box12112_17_gram758_run0_eq

def box12112_17_gram758 : Tree 12 := .close 11 0x803232b6b387b873b362b38732b63285b873b263b362
private theorem box12112_17_gram758_checked : box12112_17_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram757_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram758_run (by decide +kernel)

private def box12112_17_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram757_right.bind (run row12112Orientation.signs 19 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b8736582b362))).map Grid.toRows)
private def box12112_17_gram759_run0 : Option (Grid 12) := box12112_17_gram759_run0Rows.map Grid.ofRows
private theorem box12112_17_gram759_run0_eq : (box12112_17_gram757_right.bind (run row12112Orientation.signs 19 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b8736582b362)) = box12112_17_gram759_run0 := by decide +kernel

private theorem box12112_17_gram759_run : box12112_17_gram757_right.bind (run row12112Orientation.signs 19 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b8736582b362) = box12112_17_gram759_run0 :=
  box12112_17_gram759_run0_eq

private def box12112_17_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram759_run0 0 0 3 6 (135573640542060) false).map Grid.toRows)
private def box12112_17_gram759_left : Option (Grid 12) := box12112_17_gram759_leftRows.map Grid.ofRows
private theorem box12112_17_gram759_left_eq : splitChild? row12112Orientation.signs box12112_17_gram759_run0 0 0 3 6 (135573640542060) false = box12112_17_gram759_left := by decide +kernel

private def box12112_17_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram759_run0 0 0 3 6 (135573640542060) true).map Grid.toRows)
private def box12112_17_gram759_right : Option (Grid 12) := box12112_17_gram759_rightRows.map Grid.ofRows
private theorem box12112_17_gram759_right_eq : splitChild? row12112Orientation.signs box12112_17_gram759_run0 0 0 3 6 (135573640542060) true = box12112_17_gram759_right := by decide +kernel

private def box12112_17_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram759_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13251324321213053b8a2b832b6a8b542a572b3b873b263b372b362b5324391421053b8a2b893b632b6a8b57285b583b873b5637563b263b3729172b362653253b832b6728576b3b873b5637563b263b372b3626532213053b832b6728576b3b873b5637563b263b372b362653232b6728576b372b37563b263b36265325120b38732b676b3b873b2635063b36265326032b38732b6b873b263b362b38732b6b873b2637263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_17_gram760_run0 : Option (Grid 12) := box12112_17_gram760_run0Rows.map Grid.ofRows
private theorem box12112_17_gram760_run0_eq : (box12112_17_gram759_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13251324321213053b8a2b832b6a8b542a572b3b873b263b372b362b5324391421053b8a2b893b632b6a8b57285b583b873b5637563b263b3729172b362653253b832b6728576b3b873b5637563b263b372b3626532213053b832b6728576b3b873b5637563b263b372b362653232b6728576b372b37563b263b36265325120b38732b676b3b873b2635063b36265326032b38732b6b873b263b362b38732b6b873b2637263b362b38732b6b873b263b362)) = box12112_17_gram760_run0 := by decide +kernel

private def box12112_17_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram760_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13251324321213053b8a2b832b6a8b542a572b3b873b263b372b362b5324391421053b8a2b893b632b6a8b57285b583b873b5637563b263b3729172b362653253b832b6728576b3b873b5637563b263b372b3626532213053b832b6728576b3b873b5637563b263b372b362653232b67285))).map Grid.toRows)
private def box12112_17_gram760_run32 : Option (Grid 12) := box12112_17_gram760_run32Rows.map Grid.ofRows
private theorem box12112_17_gram760_run32_eq : (box12112_17_gram760_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13251324321213053b8a2b832b6a8b542a572b3b873b263b372b362b5324391421053b8a2b893b632b6a8b57285b583b873b5637563b263b3729172b362653253b832b6728576b3b873b5637563b263b372b3626532213053b832b6728576b3b873b5637563b263b372b362653232b67285)) = box12112_17_gram760_run32 := by decide +kernel

private def box12112_17_gram760_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram760_run32.bind (run row12112Orientation.signs 31 0xb1a4a194b1729172a152b432b13251324321213053b8a2b832b6a8b542a572b3b873b263b372b362b5324391421053b8a2b893b632b6a8b57285b583b873))).map Grid.toRows)
private def box12112_17_gram760_run64 : Option (Grid 12) := box12112_17_gram760_run64Rows.map Grid.ofRows
private theorem box12112_17_gram760_run64_eq : (box12112_17_gram760_run32.bind (run row12112Orientation.signs 31 0xb1a4a194b1729172a152b432b13251324321213053b8a2b832b6a8b542a572b3b873b263b372b362b5324391421053b8a2b893b632b6a8b57285b583b873)) = box12112_17_gram760_run64 := by decide +kernel

private theorem box12112_17_gram760_run : box12112_17_gram759_left.bind (run row12112Orientation.signs 95 0xb1a4a194b1729172a152b432b13251324321213053b8a2b832b6a8b542a572b3b873b263b372b362b5324391421053b8a2b893b632b6a8b57285b583b873b5637563b263b3729172b362653253b832b6728576b3b873b5637563b263b372b3626532213053b832b6728576b3b873b5637563b263b372b362653232b6728576b372b37563b263b36265325120b38732b676b3b873b2635063b36265326032b38732b6b873b263b362b38732b6b873b2637263b362b38732b6b873b263b362) = box12112_17_gram760_run64 :=
  run_from_eq row12112Orientation.signs 32 63 0xb1a4a194b1729172a152b432b13251324321213053b8a2b832b6a8b542a572b3b873b263b372b362b5324391421053b8a2b893b632b6a8b57285b583b873b5637563b263b3729172b362653253b832b6728576b3b873b5637563b263b372b3626532213053b832b6728576b3b873b5637563b263b372b362653232b6728576b372b37563b263b36265325120b38732b676b3b873b2635063b36265326032b38732b6b873b263b362b38732b6b873b2637263b362b38732b6b873b263b362 box12112_17_gram760_run0_eq (run_from_eq row12112Orientation.signs 32 31 0xb1a4a194b1729172a152b432b13251324321213053b8a2b832b6a8b542a572b3b873b263b372b362b5324391421053b8a2b893b632b6a8b57285b583b873b5637563b263b3729172b362653253b832b6728576b3b873b5637563b263b372b3626532213053b832b6728576b3b873b5637563b263b372b362653232b67285 box12112_17_gram760_run32_eq (box12112_17_gram760_run64_eq))

def box12112_17_gram760 : Tree 12 := .close 95 0xb1a4a194b1729172a152b432b13251324321213053b8a2b832b6a8b542a572b3b873b263b372b362b5324391421053b8a2b893b632b6a8b57285b583b873b5637563b263b3729172b362653253b832b6728576b3b873b5637563b263b372b3626532213053b832b6728576b3b873b5637563b263b372b362653232b6728576b372b37563b263b36265325120b38732b676b3b873b2635063b36265326032b38732b6b873b263b362b38732b6b873b2637263b362b38732b6b873b263b362
private theorem box12112_17_gram760_checked : box12112_17_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram759_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram760_run (by decide +kernel)

private def box12112_17_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram759_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_17_gram761_run0 : Option (Grid 12) := box12112_17_gram761_run0Rows.map Grid.ofRows
private theorem box12112_17_gram761_run0_eq : (box12112_17_gram759_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_17_gram761_run0 := by decide +kernel

private theorem box12112_17_gram761_run : box12112_17_gram759_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_17_gram761_run0 :=
  box12112_17_gram761_run0_eq

def box12112_17_gram761 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_17_gram761_checked : box12112_17_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram759_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram761_run (by decide +kernel)

def box12112_17_gram759 : Tree 12 := .split 19 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b8736582b362 3 6 (135573640542060) box12112_17_gram760 box12112_17_gram761
private theorem box12112_17_gram759_checked : box12112_17_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram757_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram759_run box12112_17_gram759_left_eq box12112_17_gram759_right_eq box12112_17_gram760_checked box12112_17_gram761_checked

def box12112_17_gram757 : Tree 12 := .split 54 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263 2 8 (-161028099272604) box12112_17_gram758 box12112_17_gram759
private theorem box12112_17_gram757_checked : box12112_17_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram756_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram757_run box12112_17_gram757_left_eq box12112_17_gram757_right_eq box12112_17_gram758_checked box12112_17_gram759_checked

private def box12112_17_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram756_right.bind (run row12112Orientation.signs 3 0x83b7b3868673))).map Grid.toRows)
private def box12112_17_gram762_run0 : Option (Grid 12) := box12112_17_gram762_run0Rows.map Grid.ofRows
private theorem box12112_17_gram762_run0_eq : (box12112_17_gram756_right.bind (run row12112Orientation.signs 3 0x83b7b3868673)) = box12112_17_gram762_run0 := by decide +kernel

private theorem box12112_17_gram762_run : box12112_17_gram756_right.bind (run row12112Orientation.signs 3 0x83b7b3868673) = box12112_17_gram762_run0 :=
  box12112_17_gram762_run0_eq

def box12112_17_gram762 : Tree 12 := .close 3 0x83b7b3868673
private theorem box12112_17_gram762_checked : box12112_17_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram756_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram762_run (by decide +kernel)

def box12112_17_gram756 : Tree 12 := .split 1 0xb362 3 6 (159420029128343) box12112_17_gram757 box12112_17_gram762
private theorem box12112_17_gram756_checked : box12112_17_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram755_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram756_run box12112_17_gram756_left_eq box12112_17_gram756_right_eq box12112_17_gram757_checked box12112_17_gram762_checked

private def box12112_17_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram755_right.bind (run row12112Orientation.signs 20 0x32108231213032102130321072836582863281326132213061203210213032104253823172302130))).map Grid.toRows)
private def box12112_17_gram763_run0 : Option (Grid 12) := box12112_17_gram763_run0Rows.map Grid.ofRows
private theorem box12112_17_gram763_run0_eq : (box12112_17_gram755_right.bind (run row12112Orientation.signs 20 0x32108231213032102130321072836582863281326132213061203210213032104253823172302130)) = box12112_17_gram763_run0 := by decide +kernel

private theorem box12112_17_gram763_run : box12112_17_gram755_right.bind (run row12112Orientation.signs 20 0x32108231213032102130321072836582863281326132213061203210213032104253823172302130) = box12112_17_gram763_run0 :=
  box12112_17_gram763_run0_eq

private def box12112_17_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram763_run0 0 0 3 6 (159420029128343) false).map Grid.toRows)
private def box12112_17_gram763_left : Option (Grid 12) := box12112_17_gram763_leftRows.map Grid.ofRows
private theorem box12112_17_gram763_left_eq : splitChild? row12112Orientation.signs box12112_17_gram763_run0 0 0 3 6 (159420029128343) false = box12112_17_gram763_left := by decide +kernel

private def box12112_17_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram763_run0 0 0 3 6 (159420029128343) true).map Grid.toRows)
private def box12112_17_gram763_right : Option (Grid 12) := box12112_17_gram763_rightRows.map Grid.ofRows
private theorem box12112_17_gram763_right_eq : splitChild? row12112Orientation.signs box12112_17_gram763_run0 0 0 3 6 (159420029128343) true = box12112_17_gram763_right := by decide +kernel

private def box12112_17_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram763_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b36295829271b173b263))).map Grid.toRows)
private def box12112_17_gram764_run0 : Option (Grid 12) := box12112_17_gram764_run0Rows.map Grid.ofRows
private theorem box12112_17_gram764_run0_eq : (box12112_17_gram763_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b36295829271b173b263)) = box12112_17_gram764_run0 := by decide +kernel

private def box12112_17_gram764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram764_run0.bind (run row12112Orientation.signs 2 0xb387b873))).map Grid.toRows)
private def box12112_17_gram764_run32 : Option (Grid 12) := box12112_17_gram764_run32Rows.map Grid.ofRows
private theorem box12112_17_gram764_run32_eq : (box12112_17_gram764_run0.bind (run row12112Orientation.signs 2 0xb387b873)) = box12112_17_gram764_run32 := by decide +kernel

private theorem box12112_17_gram764_run : box12112_17_gram763_left.bind (run row12112Orientation.signs 34 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b36295829271b173b263) = box12112_17_gram764_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b36295829271b173b263 box12112_17_gram764_run0_eq (box12112_17_gram764_run32_eq)

private def box12112_17_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram764_run32 0 0 3 6 (135573640542060) false).map Grid.toRows)
private def box12112_17_gram764_left : Option (Grid 12) := box12112_17_gram764_leftRows.map Grid.ofRows
private theorem box12112_17_gram764_left_eq : splitChild? row12112Orientation.signs box12112_17_gram764_run32 0 0 3 6 (135573640542060) false = box12112_17_gram764_left := by decide +kernel

private def box12112_17_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram764_run32 0 0 3 6 (135573640542060) true).map Grid.toRows)
private def box12112_17_gram764_right : Option (Grid 12) := box12112_17_gram764_rightRows.map Grid.ofRows
private theorem box12112_17_gram764_right_eq : splitChild? row12112Orientation.signs box12112_17_gram764_run32 0 0 3 6 (135573640542060) true = box12112_17_gram764_right := by decide +kernel

private def box12112_17_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram764_left.bind (run row12112Orientation.signs 13 0x4031439175217263936251325186768386739162516265326132))).map Grid.toRows)
private def box12112_17_gram765_run0 : Option (Grid 12) := box12112_17_gram765_run0Rows.map Grid.ofRows
private theorem box12112_17_gram765_run0_eq : (box12112_17_gram764_left.bind (run row12112Orientation.signs 13 0x4031439175217263936251325186768386739162516265326132)) = box12112_17_gram765_run0 := by decide +kernel

private theorem box12112_17_gram765_run : box12112_17_gram764_left.bind (run row12112Orientation.signs 13 0x4031439175217263936251325186768386739162516265326132) = box12112_17_gram765_run0 :=
  box12112_17_gram765_run0_eq

private def box12112_17_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram765_run0 0 0 2 8 (-133545209892516) false).map Grid.toRows)
private def box12112_17_gram765_left : Option (Grid 12) := box12112_17_gram765_leftRows.map Grid.ofRows
private theorem box12112_17_gram765_left_eq : splitChild? row12112Orientation.signs box12112_17_gram765_run0 0 0 2 8 (-133545209892516) false = box12112_17_gram765_left := by decide +kernel

private def box12112_17_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram765_run0 0 0 2 8 (-133545209892516) true).map Grid.toRows)
private def box12112_17_gram765_right : Option (Grid 12) := box12112_17_gram765_rightRows.map Grid.ofRows
private theorem box12112_17_gram765_right_eq : splitChild? row12112Orientation.signs box12112_17_gram765_run0 0 0 2 8 (-133545209892516) true = box12112_17_gram765_right := by decide +kernel

private def box12112_17_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram765_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram766_run0 : Option (Grid 12) := box12112_17_gram766_run0Rows.map Grid.ofRows
private theorem box12112_17_gram766_run0_eq : (box12112_17_gram765_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram766_run0 := by decide +kernel

private theorem box12112_17_gram766_run : box12112_17_gram765_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram766_run0 :=
  box12112_17_gram766_run0_eq

def box12112_17_gram766 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram766_checked : box12112_17_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram765_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram766_run (by decide +kernel)

private def box12112_17_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram765_right.bind (run row12112Orientation.signs 10 0xb263b372b362b263b372b362b263b3727285b263))).map Grid.toRows)
private def box12112_17_gram767_run0 : Option (Grid 12) := box12112_17_gram767_run0Rows.map Grid.ofRows
private theorem box12112_17_gram767_run0_eq : (box12112_17_gram765_right.bind (run row12112Orientation.signs 10 0xb263b372b362b263b372b362b263b3727285b263)) = box12112_17_gram767_run0 := by decide +kernel

private theorem box12112_17_gram767_run : box12112_17_gram765_right.bind (run row12112Orientation.signs 10 0xb263b372b362b263b372b362b263b3727285b263) = box12112_17_gram767_run0 :=
  box12112_17_gram767_run0_eq

private def box12112_17_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram767_run0 0 0 2 3 (90802524470974) false).map Grid.toRows)
private def box12112_17_gram767_left : Option (Grid 12) := box12112_17_gram767_leftRows.map Grid.ofRows
private theorem box12112_17_gram767_left_eq : splitChild? row12112Orientation.signs box12112_17_gram767_run0 0 0 2 3 (90802524470974) false = box12112_17_gram767_left := by decide +kernel

private def box12112_17_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram767_run0 0 0 2 3 (90802524470974) true).map Grid.toRows)
private def box12112_17_gram767_right : Option (Grid 12) := box12112_17_gram767_rightRows.map Grid.ofRows
private theorem box12112_17_gram767_right_eq : splitChild? row12112Orientation.signs box12112_17_gram767_run0 0 0 2 3 (90802524470974) true = box12112_17_gram767_right := by decide +kernel

private def box12112_17_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram767_left.bind (run row12112Orientation.signs 32 0x42b1b271b4514251b541b521b42154ba51bab1a4b583b873b563b263b372b172b362a152b432b132432153b8a2b8a8b572b3b873b563b263b372b362439165214210a194b2637263b372b3629162613251322130))).map Grid.toRows)
private def box12112_17_gram768_run0 : Option (Grid 12) := box12112_17_gram768_run0Rows.map Grid.ofRows
private theorem box12112_17_gram768_run0_eq : (box12112_17_gram767_left.bind (run row12112Orientation.signs 32 0x42b1b271b4514251b541b521b42154ba51bab1a4b583b873b563b263b372b172b362a152b432b132432153b8a2b8a8b572b3b873b563b263b372b362439165214210a194b2637263b372b3629162613251322130)) = box12112_17_gram768_run0 := by decide +kernel

private def box12112_17_gram768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram768_run0.bind (run row12112Orientation.signs 10 0x42b1b271b4514251b541b521b42154ba51bab1a4))).map Grid.toRows)
private def box12112_17_gram768_run32 : Option (Grid 12) := box12112_17_gram768_run32Rows.map Grid.ofRows
private theorem box12112_17_gram768_run32_eq : (box12112_17_gram768_run0.bind (run row12112Orientation.signs 10 0x42b1b271b4514251b541b521b42154ba51bab1a4)) = box12112_17_gram768_run32 := by decide +kernel

private theorem box12112_17_gram768_run : box12112_17_gram767_left.bind (run row12112Orientation.signs 42 0x42b1b271b4514251b541b521b42154ba51bab1a4b583b873b563b263b372b172b362a152b432b132432153b8a2b8a8b572b3b873b563b263b372b362439165214210a194b2637263b372b3629162613251322130) = box12112_17_gram768_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x42b1b271b4514251b541b521b42154ba51bab1a4b583b873b563b263b372b172b362a152b432b132432153b8a2b8a8b572b3b873b563b263b372b362439165214210a194b2637263b372b3629162613251322130 box12112_17_gram768_run0_eq (box12112_17_gram768_run32_eq)

def box12112_17_gram768 : Tree 12 := .close 42 0x42b1b271b4514251b541b521b42154ba51bab1a4b583b873b563b263b372b172b362a152b432b132432153b8a2b8a8b572b3b873b563b263b372b362439165214210a194b2637263b372b3629162613251322130
private theorem box12112_17_gram768_checked : box12112_17_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram767_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram768_run (by decide +kernel)

private def box12112_17_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram767_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram769_run0 : Option (Grid 12) := box12112_17_gram769_run0Rows.map Grid.ofRows
private theorem box12112_17_gram769_run0_eq : (box12112_17_gram767_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram769_run0 := by decide +kernel

private theorem box12112_17_gram769_run : box12112_17_gram767_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram769_run0 :=
  box12112_17_gram769_run0_eq

def box12112_17_gram769 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram769_checked : box12112_17_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram767_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram769_run (by decide +kernel)

def box12112_17_gram767 : Tree 12 := .split 10 0xb263b372b362b263b372b362b263b3727285b263 2 3 (90802524470974) box12112_17_gram768 box12112_17_gram769
private theorem box12112_17_gram767_checked : box12112_17_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram765_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram767_run box12112_17_gram767_left_eq box12112_17_gram767_right_eq box12112_17_gram768_checked box12112_17_gram769_checked

def box12112_17_gram765 : Tree 12 := .split 13 0x4031439175217263936251325186768386739162516265326132 2 8 (-133545209892516) box12112_17_gram766 box12112_17_gram767
private theorem box12112_17_gram765_checked : box12112_17_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram764_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram765_run box12112_17_gram765_left_eq box12112_17_gram765_right_eq box12112_17_gram766_checked box12112_17_gram767_checked

private def box12112_17_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram764_right.bind (run row12112Orientation.signs 32 0x321021b732b6b2867285b1a4a194b8738673a953b453b3629162a152b13261325132823176214321213042103210a3b8a2b8b38732b6b5865386b286a8b572855493b5839583b873867381634253b3626132439182314031762165212130b38793b632b6b986b5865386b286b8738673b3625132439176216521b980b38793b65386b2867285b873867375637263b063b3629062513282317621b38751867285759376839583b873b2638163b362936291625162b0628632653261326032))).map Grid.toRows)
private def box12112_17_gram770_run0 : Option (Grid 12) := box12112_17_gram770_run0Rows.map Grid.ofRows
private theorem box12112_17_gram770_run0_eq : (box12112_17_gram764_right.bind (run row12112Orientation.signs 32 0x321021b732b6b2867285b1a4a194b8738673a953b453b3629162a152b13261325132823176214321213042103210a3b8a2b8b38732b6b5865386b286a8b572855493b5839583b873867381634253b3626132439182314031762165212130b38793b632b6b986b5865386b286b8738673b3625132439176216521b980b38793b65386b2867285b873867375637263b063b3629062513282317621b38751867285759376839583b873b2638163b362936291625162b0628632653261326032)) = box12112_17_gram770_run0 := by decide +kernel

private def box12112_17_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram770_run0.bind (run row12112Orientation.signs 32 0x321021b732b6b2867285b1a4a194b8738673a953b453b3629162a152b13261325132823176214321213042103210a3b8a2b8b38732b6b5865386b286a8b572855493b5839583b873867381634253b3626132439182314031762165212130b38793b632b6b986b5865386b286b8738673b3625132439176216521b980b387))).map Grid.toRows)
private def box12112_17_gram770_run32 : Option (Grid 12) := box12112_17_gram770_run32Rows.map Grid.ofRows
private theorem box12112_17_gram770_run32_eq : (box12112_17_gram770_run0.bind (run row12112Orientation.signs 32 0x321021b732b6b2867285b1a4a194b8738673a953b453b3629162a152b13261325132823176214321213042103210a3b8a2b8b38732b6b5865386b286a8b572855493b5839583b873867381634253b3626132439182314031762165212130b38793b632b6b986b5865386b286b8738673b3625132439176216521b980b387)) = box12112_17_gram770_run32 := by decide +kernel

private def box12112_17_gram770_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram770_run32.bind (run row12112Orientation.signs 31 0x321021b732b6b2867285b1a4a194b8738673a953b453b3629162a152b13261325132823176214321213042103210a3b8a2b8b38732b6b5865386b286a8b5))).map Grid.toRows)
private def box12112_17_gram770_run64 : Option (Grid 12) := box12112_17_gram770_run64Rows.map Grid.ofRows
private theorem box12112_17_gram770_run64_eq : (box12112_17_gram770_run32.bind (run row12112Orientation.signs 31 0x321021b732b6b2867285b1a4a194b8738673a953b453b3629162a152b13261325132823176214321213042103210a3b8a2b8b38732b6b5865386b286a8b5)) = box12112_17_gram770_run64 := by decide +kernel

private theorem box12112_17_gram770_run : box12112_17_gram764_right.bind (run row12112Orientation.signs 95 0x321021b732b6b2867285b1a4a194b8738673a953b453b3629162a152b13261325132823176214321213042103210a3b8a2b8b38732b6b5865386b286a8b572855493b5839583b873867381634253b3626132439182314031762165212130b38793b632b6b986b5865386b286b8738673b3625132439176216521b980b38793b65386b2867285b873867375637263b063b3629062513282317621b38751867285759376839583b873b2638163b362936291625162b0628632653261326032) = box12112_17_gram770_run64 :=
  run_from_eq row12112Orientation.signs 32 63 0x321021b732b6b2867285b1a4a194b8738673a953b453b3629162a152b13261325132823176214321213042103210a3b8a2b8b38732b6b5865386b286a8b572855493b5839583b873867381634253b3626132439182314031762165212130b38793b632b6b986b5865386b286b8738673b3625132439176216521b980b38793b65386b2867285b873867375637263b063b3629062513282317621b38751867285759376839583b873b2638163b362936291625162b0628632653261326032 box12112_17_gram770_run0_eq (run_from_eq row12112Orientation.signs 32 31 0x321021b732b6b2867285b1a4a194b8738673a953b453b3629162a152b13261325132823176214321213042103210a3b8a2b8b38732b6b5865386b286a8b572855493b5839583b873867381634253b3626132439182314031762165212130b38793b632b6b986b5865386b286b8738673b3625132439176216521b980b387 box12112_17_gram770_run32_eq (box12112_17_gram770_run64_eq))

def box12112_17_gram770 : Tree 12 := .close 95 0x321021b732b6b2867285b1a4a194b8738673a953b453b3629162a152b13261325132823176214321213042103210a3b8a2b8b38732b6b5865386b286a8b572855493b5839583b873867381634253b3626132439182314031762165212130b38793b632b6b986b5865386b286b8738673b3625132439176216521b980b38793b65386b2867285b873867375637263b063b3629062513282317621b38751867285759376839583b873b2638163b362936291625162b0628632653261326032
private theorem box12112_17_gram770_checked : box12112_17_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram764_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram770_run (by decide +kernel)

def box12112_17_gram764 : Tree 12 := .split 34 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b36295829271b173b263 3 6 (135573640542060) box12112_17_gram765 box12112_17_gram770
private theorem box12112_17_gram764_checked : box12112_17_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram763_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram764_run box12112_17_gram764_left_eq box12112_17_gram764_right_eq box12112_17_gram765_checked box12112_17_gram770_checked

private def box12112_17_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram763_right.bind (run row12112Orientation.signs 6 0x826565838673658286327621))).map Grid.toRows)
private def box12112_17_gram771_run0 : Option (Grid 12) := box12112_17_gram771_run0Rows.map Grid.ofRows
private theorem box12112_17_gram771_run0_eq : (box12112_17_gram763_right.bind (run row12112Orientation.signs 6 0x826565838673658286327621)) = box12112_17_gram771_run0 := by decide +kernel

private theorem box12112_17_gram771_run : box12112_17_gram763_right.bind (run row12112Orientation.signs 6 0x826565838673658286327621) = box12112_17_gram771_run0 :=
  box12112_17_gram771_run0_eq

def box12112_17_gram771 : Tree 12 := .close 6 0x826565838673658286327621
private theorem box12112_17_gram771_checked : box12112_17_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram763_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram771_run (by decide +kernel)

def box12112_17_gram763 : Tree 12 := .split 20 0x32108231213032102130321072836582863281326132213061203210213032104253823172302130 3 6 (159420029128343) box12112_17_gram764 box12112_17_gram771
private theorem box12112_17_gram763_checked : box12112_17_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram755_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram763_run box12112_17_gram763_left_eq box12112_17_gram763_right_eq box12112_17_gram764_checked box12112_17_gram771_checked

def box12112_17_gram755 : Tree 12 := .split 0 0x0 2 3 (77757263839666) box12112_17_gram756 box12112_17_gram763
private theorem box12112_17_gram755_checked : box12112_17_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram754_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram755_run box12112_17_gram755_left_eq box12112_17_gram755_right_eq box12112_17_gram756_checked box12112_17_gram763_checked

private theorem box12112_17_gram772_run : box12112_17_gram754_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram754_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram754_right

private def box12112_17_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram754_right 0 0 2 3 (87685915679608) false).map Grid.toRows)
private def box12112_17_gram772_left : Option (Grid 12) := box12112_17_gram772_leftRows.map Grid.ofRows
private theorem box12112_17_gram772_left_eq : splitChild? row12112Orientation.signs box12112_17_gram754_right 0 0 2 3 (87685915679608) false = box12112_17_gram772_left := by decide +kernel

private def box12112_17_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram754_right 0 0 2 3 (87685915679608) true).map Grid.toRows)
private def box12112_17_gram772_right : Option (Grid 12) := box12112_17_gram772_rightRows.map Grid.ofRows
private theorem box12112_17_gram772_right_eq : splitChild? row12112Orientation.signs box12112_17_gram754_right 0 0 2 3 (87685915679608) true = box12112_17_gram772_right := by decide +kernel

private def box12112_17_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram772_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_17_gram773_run0 : Option (Grid 12) := box12112_17_gram773_run0Rows.map Grid.ofRows
private theorem box12112_17_gram773_run0_eq : (box12112_17_gram772_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_17_gram773_run0 := by decide +kernel

private theorem box12112_17_gram773_run : box12112_17_gram772_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_17_gram773_run0 :=
  box12112_17_gram773_run0_eq

private def box12112_17_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram773_run0 0 0 3 6 (159420029128343) false).map Grid.toRows)
private def box12112_17_gram773_left : Option (Grid 12) := box12112_17_gram773_leftRows.map Grid.ofRows
private theorem box12112_17_gram773_left_eq : splitChild? row12112Orientation.signs box12112_17_gram773_run0 0 0 3 6 (159420029128343) false = box12112_17_gram773_left := by decide +kernel

private def box12112_17_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram773_run0 0 0 3 6 (159420029128343) true).map Grid.toRows)
private def box12112_17_gram773_right : Option (Grid 12) := box12112_17_gram773_rightRows.map Grid.ofRows
private theorem box12112_17_gram773_right_eq : splitChild? row12112Orientation.signs box12112_17_gram773_run0 0 0 3 6 (159420029128343) true = box12112_17_gram773_right := by decide +kernel

private def box12112_17_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram773_left.bind (run row12112Orientation.signs 8 0xb387b873b387b873b3628673b2636130))).map Grid.toRows)
private def box12112_17_gram774_run0 : Option (Grid 12) := box12112_17_gram774_run0Rows.map Grid.ofRows
private theorem box12112_17_gram774_run0_eq : (box12112_17_gram773_left.bind (run row12112Orientation.signs 8 0xb387b873b387b873b3628673b2636130)) = box12112_17_gram774_run0 := by decide +kernel

private theorem box12112_17_gram774_run : box12112_17_gram773_left.bind (run row12112Orientation.signs 8 0xb387b873b387b873b3628673b2636130) = box12112_17_gram774_run0 :=
  box12112_17_gram774_run0_eq

private def box12112_17_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram774_run0 0 0 2 8 (-68858685215995) false).map Grid.toRows)
private def box12112_17_gram774_left : Option (Grid 12) := box12112_17_gram774_leftRows.map Grid.ofRows
private theorem box12112_17_gram774_left_eq : splitChild? row12112Orientation.signs box12112_17_gram774_run0 0 0 2 8 (-68858685215995) false = box12112_17_gram774_left := by decide +kernel

private def box12112_17_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram774_run0 0 0 2 8 (-68858685215995) true).map Grid.toRows)
private def box12112_17_gram774_right : Option (Grid 12) := box12112_17_gram774_rightRows.map Grid.ofRows
private theorem box12112_17_gram774_right_eq : splitChild? row12112Orientation.signs box12112_17_gram774_run0 0 0 2 8 (-68858685215995) true = box12112_17_gram774_right := by decide +kernel

private def box12112_17_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram774_left.bind (run row12112Orientation.signs 12 0xb387b873b263b362b387b873b263b387b873b362b2636582))).map Grid.toRows)
private def box12112_17_gram775_run0 : Option (Grid 12) := box12112_17_gram775_run0Rows.map Grid.ofRows
private theorem box12112_17_gram775_run0_eq : (box12112_17_gram774_left.bind (run row12112Orientation.signs 12 0xb387b873b263b362b387b873b263b387b873b362b2636582)) = box12112_17_gram775_run0 := by decide +kernel

private theorem box12112_17_gram775_run : box12112_17_gram774_left.bind (run row12112Orientation.signs 12 0xb387b873b263b362b387b873b263b387b873b362b2636582) = box12112_17_gram775_run0 :=
  box12112_17_gram775_run0_eq

private def box12112_17_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram775_run0 0 0 2 3 (55229946933649) false).map Grid.toRows)
private def box12112_17_gram775_left : Option (Grid 12) := box12112_17_gram775_leftRows.map Grid.ofRows
private theorem box12112_17_gram775_left_eq : splitChild? row12112Orientation.signs box12112_17_gram775_run0 0 0 2 3 (55229946933649) false = box12112_17_gram775_left := by decide +kernel

private def box12112_17_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram775_run0 0 0 2 3 (55229946933649) true).map Grid.toRows)
private def box12112_17_gram775_right : Option (Grid 12) := box12112_17_gram775_rightRows.map Grid.ofRows
private theorem box12112_17_gram775_right_eq : splitChild? row12112Orientation.signs box12112_17_gram775_run0 0 0 2 3 (55229946933649) true = box12112_17_gram775_right := by decide +kernel

private def box12112_17_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram775_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362))).map Grid.toRows)
private def box12112_17_gram776_run0 : Option (Grid 12) := box12112_17_gram776_run0Rows.map Grid.ofRows
private theorem box12112_17_gram776_run0_eq : (box12112_17_gram775_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362)) = box12112_17_gram776_run0 := by decide +kernel

private theorem box12112_17_gram776_run : box12112_17_gram775_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362) = box12112_17_gram776_run0 :=
  box12112_17_gram776_run0_eq

def box12112_17_gram776 : Tree 12 := .close 4 0x32b6b283b873b362
private theorem box12112_17_gram776_checked : box12112_17_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram775_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram776_run (by decide +kernel)

private def box12112_17_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram775_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2638130b387b873b173b3628062b2638653b36281626532613260322130))).map Grid.toRows)
private def box12112_17_gram777_run0 : Option (Grid 12) := box12112_17_gram777_run0Rows.map Grid.ofRows
private theorem box12112_17_gram777_run0_eq : (box12112_17_gram775_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2638130b387b873b173b3628062b2638653b36281626532613260322130)) = box12112_17_gram777_run0 := by decide +kernel

private def box12112_17_gram777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram777_run0.bind (run row12112Orientation.signs 7 0xb387b873b263b362b387b873b263))).map Grid.toRows)
private def box12112_17_gram777_run32 : Option (Grid 12) := box12112_17_gram777_run32Rows.map Grid.ofRows
private theorem box12112_17_gram777_run32_eq : (box12112_17_gram777_run0.bind (run row12112Orientation.signs 7 0xb387b873b263b362b387b873b263)) = box12112_17_gram777_run32 := by decide +kernel

private theorem box12112_17_gram777_run : box12112_17_gram775_right.bind (run row12112Orientation.signs 39 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2638130b387b873b173b3628062b2638653b36281626532613260322130) = box12112_17_gram777_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2638130b387b873b173b3628062b2638653b36281626532613260322130 box12112_17_gram777_run0_eq (box12112_17_gram777_run32_eq)

private def box12112_17_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram777_run32 0 0 3 6 (135573640542060) false).map Grid.toRows)
private def box12112_17_gram777_left : Option (Grid 12) := box12112_17_gram777_leftRows.map Grid.ofRows
private theorem box12112_17_gram777_left_eq : splitChild? row12112Orientation.signs box12112_17_gram777_run32 0 0 3 6 (135573640542060) false = box12112_17_gram777_left := by decide +kernel

private def box12112_17_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram777_run32 0 0 3 6 (135573640542060) true).map Grid.toRows)
private def box12112_17_gram777_right : Option (Grid 12) := box12112_17_gram777_rightRows.map Grid.ofRows
private theorem box12112_17_gram777_right_eq : splitChild? row12112Orientation.signs box12112_17_gram777_run32 0 0 3 6 (135573640542060) true = box12112_17_gram777_right := by decide +kernel

private def box12112_17_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram777_left.bind (run row12112Orientation.signs 18 0xb387b873b263b362b387b8737563b2637263b362513251867683b2638653516265326132))).map Grid.toRows)
private def box12112_17_gram778_run0 : Option (Grid 12) := box12112_17_gram778_run0Rows.map Grid.ofRows
private theorem box12112_17_gram778_run0_eq : (box12112_17_gram777_left.bind (run row12112Orientation.signs 18 0xb387b873b263b362b387b8737563b2637263b362513251867683b2638653516265326132)) = box12112_17_gram778_run0 := by decide +kernel

private theorem box12112_17_gram778_run : box12112_17_gram777_left.bind (run row12112Orientation.signs 18 0xb387b873b263b362b387b8737563b2637263b362513251867683b2638653516265326132) = box12112_17_gram778_run0 :=
  box12112_17_gram778_run0_eq

private def box12112_17_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram778_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram778_left : Option (Grid 12) := box12112_17_gram778_leftRows.map Grid.ofRows
private theorem box12112_17_gram778_left_eq : splitChild? row12112Orientation.signs box12112_17_gram778_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram778_left := by decide +kernel

private def box12112_17_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram778_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram778_right : Option (Grid 12) := box12112_17_gram778_rightRows.map Grid.ofRows
private theorem box12112_17_gram778_right_eq : splitChild? row12112Orientation.signs box12112_17_gram778_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram778_right := by decide +kernel

private def box12112_17_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram778_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b43271325132a94143212130421053b8a2b832b6a8b542a57285a19482b372b3b873b263b3729172b362a15243912130a2b893b632b6a8b572b3b873b563b263b582b3729172b362653232b672b3b873b263b372b362728572b3b263b372b36275217285b2635182b362))).map Grid.toRows)
private def box12112_17_gram779_run0 : Option (Grid 12) := box12112_17_gram779_run0Rows.map Grid.ofRows
private theorem box12112_17_gram779_run0_eq : (box12112_17_gram778_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b43271325132a94143212130421053b8a2b832b6a8b542a57285a19482b372b3b873b263b3729172b362a15243912130a2b893b632b6a8b572b3b873b563b263b582b3729172b362653232b672b3b873b263b372b362728572b3b263b372b36275217285b2635182b362)) = box12112_17_gram779_run0 := by decide +kernel

private def box12112_17_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram779_run0.bind (run row12112Orientation.signs 26 0xb1a4a194b1729172a152b43271325132a94143212130421053b8a2b832b6a8b542a57285a19482b372b3b873b263b3729172b362))).map Grid.toRows)
private def box12112_17_gram779_run32 : Option (Grid 12) := box12112_17_gram779_run32Rows.map Grid.ofRows
private theorem box12112_17_gram779_run32_eq : (box12112_17_gram779_run0.bind (run row12112Orientation.signs 26 0xb1a4a194b1729172a152b43271325132a94143212130421053b8a2b832b6a8b542a57285a19482b372b3b873b263b3729172b362)) = box12112_17_gram779_run32 := by decide +kernel

private theorem box12112_17_gram779_run : box12112_17_gram778_left.bind (run row12112Orientation.signs 58 0xb1a4a194b1729172a152b43271325132a94143212130421053b8a2b832b6a8b542a57285a19482b372b3b873b263b3729172b362a15243912130a2b893b632b6a8b572b3b873b563b263b582b3729172b362653232b672b3b873b263b372b362728572b3b263b372b36275217285b2635182b362) = box12112_17_gram779_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb1a4a194b1729172a152b43271325132a94143212130421053b8a2b832b6a8b542a57285a19482b372b3b873b263b3729172b362a15243912130a2b893b632b6a8b572b3b873b563b263b582b3729172b362653232b672b3b873b263b372b362728572b3b263b372b36275217285b2635182b362 box12112_17_gram779_run0_eq (box12112_17_gram779_run32_eq)

def box12112_17_gram779 : Tree 12 := .close 58 0xb1a4a194b1729172a152b43271325132a94143212130421053b8a2b832b6a8b542a57285a19482b372b3b873b263b3729172b362a15243912130a2b893b632b6a8b572b3b873b563b263b582b3729172b362653232b672b3b873b263b372b362728572b3b263b372b36275217285b2635182b362
private theorem box12112_17_gram779_checked : box12112_17_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram778_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram779_run (by decide +kernel)

private def box12112_17_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram778_right.bind (run row12112Orientation.signs 1 0xb832))).map Grid.toRows)
private def box12112_17_gram780_run0 : Option (Grid 12) := box12112_17_gram780_run0Rows.map Grid.ofRows
private theorem box12112_17_gram780_run0_eq : (box12112_17_gram778_right.bind (run row12112Orientation.signs 1 0xb832)) = box12112_17_gram780_run0 := by decide +kernel

private theorem box12112_17_gram780_run : box12112_17_gram778_right.bind (run row12112Orientation.signs 1 0xb832) = box12112_17_gram780_run0 :=
  box12112_17_gram780_run0_eq

def box12112_17_gram780 : Tree 12 := .close 1 0xb832
private theorem box12112_17_gram780_checked : box12112_17_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram778_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram780_run (by decide +kernel)

def box12112_17_gram778 : Tree 12 := .split 18 0xb387b873b263b362b387b8737563b2637263b362513251867683b2638653516265326132 2 8 (-91901038730147) box12112_17_gram779 box12112_17_gram780
private theorem box12112_17_gram778_checked : box12112_17_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram777_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram778_run box12112_17_gram778_left_eq box12112_17_gram778_right_eq box12112_17_gram779_checked box12112_17_gram780_checked

private def box12112_17_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram777_right.bind (run row12112Orientation.signs 32 0xb362b270b38732b6b286728575b3b5837083b8738673b5637563b362b06280626032823176217280723081302130b38732b6b2867083b873b06370638653b3628062653261326032))).map Grid.toRows)
private def box12112_17_gram781_run0 : Option (Grid 12) := box12112_17_gram781_run0Rows.map Grid.ofRows
private theorem box12112_17_gram781_run0_eq : (box12112_17_gram777_right.bind (run row12112Orientation.signs 32 0xb362b270b38732b6b286728575b3b5837083b8738673b5637563b362b06280626032823176217280723081302130b38732b6b2867083b873b06370638653b3628062653261326032)) = box12112_17_gram781_run0 := by decide +kernel

private def box12112_17_gram781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram781_run0.bind (run row12112Orientation.signs 4 0xb362b270b38732b6))).map Grid.toRows)
private def box12112_17_gram781_run32 : Option (Grid 12) := box12112_17_gram781_run32Rows.map Grid.ofRows
private theorem box12112_17_gram781_run32_eq : (box12112_17_gram781_run0.bind (run row12112Orientation.signs 4 0xb362b270b38732b6)) = box12112_17_gram781_run32 := by decide +kernel

private theorem box12112_17_gram781_run : box12112_17_gram777_right.bind (run row12112Orientation.signs 36 0xb362b270b38732b6b286728575b3b5837083b8738673b5637563b362b06280626032823176217280723081302130b38732b6b2867083b873b06370638653b3628062653261326032) = box12112_17_gram781_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb362b270b38732b6b286728575b3b5837083b8738673b5637563b362b06280626032823176217280723081302130b38732b6b2867083b873b06370638653b3628062653261326032 box12112_17_gram781_run0_eq (box12112_17_gram781_run32_eq)

def box12112_17_gram781 : Tree 12 := .close 36 0xb362b270b38732b6b286728575b3b5837083b8738673b5637563b362b06280626032823176217280723081302130b38732b6b2867083b873b06370638653b3628062653261326032
private theorem box12112_17_gram781_checked : box12112_17_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram777_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram781_run (by decide +kernel)

def box12112_17_gram777 : Tree 12 := .split 39 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2638130b387b873b173b3628062b2638653b36281626532613260322130 3 6 (135573640542060) box12112_17_gram778 box12112_17_gram781
private theorem box12112_17_gram777_checked : box12112_17_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram775_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram777_run box12112_17_gram777_left_eq box12112_17_gram777_right_eq box12112_17_gram778_checked box12112_17_gram781_checked

def box12112_17_gram775 : Tree 12 := .split 12 0xb387b873b263b362b387b873b263b387b873b362b2636582 2 3 (55229946933649) box12112_17_gram776 box12112_17_gram777
private theorem box12112_17_gram775_checked : box12112_17_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram774_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram775_run box12112_17_gram775_left_eq box12112_17_gram775_right_eq box12112_17_gram776_checked box12112_17_gram777_checked

private def box12112_17_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram774_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620))).map Grid.toRows)
private def box12112_17_gram782_run0 : Option (Grid 12) := box12112_17_gram782_run0Rows.map Grid.ofRows
private theorem box12112_17_gram782_run0_eq : (box12112_17_gram774_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620)) = box12112_17_gram782_run0 := by decide +kernel

private theorem box12112_17_gram782_run : box12112_17_gram774_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620) = box12112_17_gram782_run0 :=
  box12112_17_gram782_run0_eq

def box12112_17_gram782 : Tree 12 := .close 4 0x32b6b283b8638620
private theorem box12112_17_gram782_checked : box12112_17_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram774_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram782_run (by decide +kernel)

def box12112_17_gram774 : Tree 12 := .split 8 0xb387b873b387b873b3628673b2636130 2 8 (-68858685215995) box12112_17_gram775 box12112_17_gram782
private theorem box12112_17_gram774_checked : box12112_17_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram773_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram774_run box12112_17_gram774_left_eq box12112_17_gram774_right_eq box12112_17_gram775_checked box12112_17_gram782_checked

private def box12112_17_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram773_right.bind (run row12112Orientation.signs 3 0x83b7b3868673))).map Grid.toRows)
private def box12112_17_gram783_run0 : Option (Grid 12) := box12112_17_gram783_run0Rows.map Grid.ofRows
private theorem box12112_17_gram783_run0_eq : (box12112_17_gram773_right.bind (run row12112Orientation.signs 3 0x83b7b3868673)) = box12112_17_gram783_run0 := by decide +kernel

private theorem box12112_17_gram783_run : box12112_17_gram773_right.bind (run row12112Orientation.signs 3 0x83b7b3868673) = box12112_17_gram783_run0 :=
  box12112_17_gram783_run0_eq

def box12112_17_gram783 : Tree 12 := .close 3 0x83b7b3868673
private theorem box12112_17_gram783_checked : box12112_17_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram773_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram783_run (by decide +kernel)

def box12112_17_gram773 : Tree 12 := .split 1 0x6032 3 6 (159420029128343) box12112_17_gram774 box12112_17_gram783
private theorem box12112_17_gram773_checked : box12112_17_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram772_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram773_run box12112_17_gram773_left_eq box12112_17_gram773_right_eq box12112_17_gram774_checked box12112_17_gram783_checked

private def box12112_17_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram772_right.bind (run row12112Orientation.signs 27 0x867381628231762121303210728386738162823121303210816276326132213032107283867321306120321021303210425372302130))).map Grid.toRows)
private def box12112_17_gram784_run0 : Option (Grid 12) := box12112_17_gram784_run0Rows.map Grid.ofRows
private theorem box12112_17_gram784_run0_eq : (box12112_17_gram772_right.bind (run row12112Orientation.signs 27 0x867381628231762121303210728386738162823121303210816276326132213032107283867321306120321021303210425372302130)) = box12112_17_gram784_run0 := by decide +kernel

private theorem box12112_17_gram784_run : box12112_17_gram772_right.bind (run row12112Orientation.signs 27 0x867381628231762121303210728386738162823121303210816276326132213032107283867321306120321021303210425372302130) = box12112_17_gram784_run0 :=
  box12112_17_gram784_run0_eq

private def box12112_17_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram784_run0 0 0 3 6 (159420029128343) false).map Grid.toRows)
private def box12112_17_gram784_left : Option (Grid 12) := box12112_17_gram784_leftRows.map Grid.ofRows
private theorem box12112_17_gram784_left_eq : splitChild? row12112Orientation.signs box12112_17_gram784_run0 0 0 3 6 (159420029128343) false = box12112_17_gram784_left := by decide +kernel

private def box12112_17_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram784_run0 0 0 3 6 (159420029128343) true).map Grid.toRows)
private def box12112_17_gram784_right : Option (Grid 12) := box12112_17_gram784_rightRows.map Grid.ofRows
private theorem box12112_17_gram784_right_eq : splitChild? row12112Orientation.signs box12112_17_gram784_run0 0 0 3 6 (159420029128343) true = box12112_17_gram784_right := by decide +kernel

private def box12112_17_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram784_left.bind (run row12112Orientation.signs 32 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b387b873b2638453b362403143214230b263b1324031432142304210b387b8738673403176214321421061826082b3624391823172314031b120b387a1947183b873b263b063b362936291628162439192717231b387768371838673b863b26372639362916281626132603292718231))).map Grid.toRows)
private def box12112_17_gram785_run0 : Option (Grid 12) := box12112_17_gram785_run0Rows.map Grid.ofRows
private theorem box12112_17_gram785_run0_eq : (box12112_17_gram784_left.bind (run row12112Orientation.signs 32 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b387b873b2638453b362403143214230b263b1324031432142304210b387b8738673403176214321421061826082b3624391823172314031b120b387a1947183b873b263b063b362936291628162439192717231b387768371838673b863b26372639362916281626132603292718231)) = box12112_17_gram785_run0 := by decide +kernel

private def box12112_17_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram785_run0.bind (run row12112Orientation.signs 32 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b387b873b2638453b362403143214230b263b1324031432142304210b387b8738673403176214321421061826082b362))).map Grid.toRows)
private def box12112_17_gram785_run32 : Option (Grid 12) := box12112_17_gram785_run32Rows.map Grid.ofRows
private theorem box12112_17_gram785_run32_eq : (box12112_17_gram785_run0.bind (run row12112Orientation.signs 32 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b387b873b2638453b362403143214230b263b1324031432142304210b387b8738673403176214321421061826082b362)) = box12112_17_gram785_run32 := by decide +kernel

private def box12112_17_gram785_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram785_run32.bind (run row12112Orientation.signs 32 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4a142b4326432b261403143214230b3874296b1a4b873))).map Grid.toRows)
private def box12112_17_gram785_run64 : Option (Grid 12) := box12112_17_gram785_run64Rows.map Grid.ofRows
private theorem box12112_17_gram785_run64_eq : (box12112_17_gram785_run32.bind (run row12112Orientation.signs 32 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4a142b4326432b261403143214230b3874296b1a4b873)) = box12112_17_gram785_run64 := by decide +kernel

private def box12112_17_gram785_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram785_run64.bind (run row12112Orientation.signs 11 0xb271b261723161b771b2b172b142b261b42142304296))).map Grid.toRows)
private def box12112_17_gram785_run96 : Option (Grid 12) := box12112_17_gram785_run96Rows.map Grid.ofRows
private theorem box12112_17_gram785_run96_eq : (box12112_17_gram785_run64.bind (run row12112Orientation.signs 11 0xb271b261723161b771b2b172b142b261b42142304296)) = box12112_17_gram785_run96 := by decide +kernel

private theorem box12112_17_gram785_run : box12112_17_gram784_left.bind (run row12112Orientation.signs 107 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b387b873b2638453b362403143214230b263b1324031432142304210b387b8738673403176214321421061826082b3624391823172314031b120b387a1947183b873b263b063b362936291628162439192717231b387768371838673b863b26372639362916281626132603292718231) = box12112_17_gram785_run96 :=
  run_from_eq row12112Orientation.signs 32 75 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b387b873b2638453b362403143214230b263b1324031432142304210b387b8738673403176214321421061826082b3624391823172314031b120b387a1947183b873b263b063b362936291628162439192717231b387768371838673b863b26372639362916281626132603292718231 box12112_17_gram785_run0_eq (run_from_eq row12112Orientation.signs 32 43 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b387b873b2638453b362403143214230b263b1324031432142304210b387b8738673403176214321421061826082b362 box12112_17_gram785_run32_eq (run_from_eq row12112Orientation.signs 32 11 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4a142b4326432b261403143214230b3874296b1a4b873 box12112_17_gram785_run64_eq (box12112_17_gram785_run96_eq)))

def box12112_17_gram785 : Tree 12 := .close 107 0xb271b261723161b771b2b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4a142b4326432b261403143214230b3874296b1a4b873b172b362a142b4324031432164804230b387b873b2638453b362403143214230b263b1324031432142304210b387b8738673403176214321421061826082b3624391823172314031b120b387a1947183b873b263b063b362936291628162439192717231b387768371838673b863b26372639362916281626132603292718231
private theorem box12112_17_gram785_checked : box12112_17_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram784_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram785_run (by decide +kernel)

private def box12112_17_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram784_right.bind (run row12112Orientation.signs 3 0x83b7b3868673))).map Grid.toRows)
private def box12112_17_gram786_run0 : Option (Grid 12) := box12112_17_gram786_run0Rows.map Grid.ofRows
private theorem box12112_17_gram786_run0_eq : (box12112_17_gram784_right.bind (run row12112Orientation.signs 3 0x83b7b3868673)) = box12112_17_gram786_run0 := by decide +kernel

private theorem box12112_17_gram786_run : box12112_17_gram784_right.bind (run row12112Orientation.signs 3 0x83b7b3868673) = box12112_17_gram786_run0 :=
  box12112_17_gram786_run0_eq

def box12112_17_gram786 : Tree 12 := .close 3 0x83b7b3868673
private theorem box12112_17_gram786_checked : box12112_17_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram784_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram786_run (by decide +kernel)

def box12112_17_gram784 : Tree 12 := .split 27 0x867381628231762121303210728386738162823121303210816276326132213032107283867321306120321021303210425372302130 3 6 (159420029128343) box12112_17_gram785 box12112_17_gram786
private theorem box12112_17_gram784_checked : box12112_17_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram772_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram784_run box12112_17_gram784_left_eq box12112_17_gram784_right_eq box12112_17_gram785_checked box12112_17_gram786_checked

def box12112_17_gram772 : Tree 12 := .split 0 0x0 2 3 (87685915679608) box12112_17_gram773 box12112_17_gram784
private theorem box12112_17_gram772_checked : box12112_17_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram754_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram772_run box12112_17_gram772_left_eq box12112_17_gram772_right_eq box12112_17_gram773_checked box12112_17_gram784_checked

def box12112_17_gram754 : Tree 12 := .split 0 0x0 2 8 (-114943392244299) box12112_17_gram755 box12112_17_gram772
theorem box12112_17_gram754_checked : box12112_17_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram454_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram754_run box12112_17_gram754_left_eq box12112_17_gram754_right_eq box12112_17_gram755_checked box12112_17_gram772_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
