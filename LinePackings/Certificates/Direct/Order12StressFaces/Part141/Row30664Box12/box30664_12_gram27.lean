module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.Bounds

/-! # Gram checks for row 30664 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30664_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram5_right.bind (run row30664Orientation.signs 2 0xb2765276))).map Grid.toRows)
private def box30664_12_gram27_run0 : Option (Grid 12) := box30664_12_gram27_run0Rows.map Grid.ofRows
private theorem box30664_12_gram27_run0_eq : (box30664_12_gram5_right.bind (run row30664Orientation.signs 2 0xb2765276)) = box30664_12_gram27_run0 := by decide +kernel

private theorem box30664_12_gram27_run : box30664_12_gram5_right.bind (run row30664Orientation.signs 2 0xb2765276) = box30664_12_gram27_run0 :=
  box30664_12_gram27_run0_eq

private def box30664_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram27_run0 0 0 9 11 (-190007882113390) false).map Grid.toRows)
private def box30664_12_gram27_left : Option (Grid 12) := box30664_12_gram27_leftRows.map Grid.ofRows
private theorem box30664_12_gram27_left_eq : splitChild? row30664Orientation.signs box30664_12_gram27_run0 0 0 9 11 (-190007882113390) false = box30664_12_gram27_left := by decide +kernel

private def box30664_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram27_run0 0 0 9 11 (-190007882113390) true).map Grid.toRows)
private def box30664_12_gram27_right : Option (Grid 12) := box30664_12_gram27_rightRows.map Grid.ofRows
private theorem box30664_12_gram27_right_eq : splitChild? row30664Orientation.signs box30664_12_gram27_run0 0 0 9 11 (-190007882113390) true = box30664_12_gram27_right := by decide +kernel

private def box30664_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram27_left.bind (run row30664Orientation.signs 4 0xa6b3a6b9b3a9b596))).map Grid.toRows)
private def box30664_12_gram28_run0 : Option (Grid 12) := box30664_12_gram28_run0Rows.map Grid.ofRows
private theorem box30664_12_gram28_run0_eq : (box30664_12_gram27_left.bind (run row30664Orientation.signs 4 0xa6b3a6b9b3a9b596)) = box30664_12_gram28_run0 := by decide +kernel

private theorem box30664_12_gram28_run : box30664_12_gram27_left.bind (run row30664Orientation.signs 4 0xa6b3a6b9b3a9b596) = box30664_12_gram28_run0 :=
  box30664_12_gram28_run0_eq

private def box30664_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram28_run0 0 0 6 7 (108548709445530) false).map Grid.toRows)
private def box30664_12_gram28_left : Option (Grid 12) := box30664_12_gram28_leftRows.map Grid.ofRows
private theorem box30664_12_gram28_left_eq : splitChild? row30664Orientation.signs box30664_12_gram28_run0 0 0 6 7 (108548709445530) false = box30664_12_gram28_left := by decide +kernel

private def box30664_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram28_run0 0 0 6 7 (108548709445530) true).map Grid.toRows)
private def box30664_12_gram28_right : Option (Grid 12) := box30664_12_gram28_rightRows.map Grid.ofRows
private theorem box30664_12_gram28_right_eq : splitChild? row30664Orientation.signs box30664_12_gram28_run0 0 0 6 7 (108548709445530) true = box30664_12_gram28_right := by decide +kernel

private def box30664_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram28_left.bind (run row30664Orientation.signs 10 0x98b5987282a597b673b6a2b692b652b6b2768276))).map Grid.toRows)
private def box30664_12_gram29_run0 : Option (Grid 12) := box30664_12_gram29_run0Rows.map Grid.ofRows
private theorem box30664_12_gram29_run0_eq : (box30664_12_gram28_left.bind (run row30664Orientation.signs 10 0x98b5987282a597b673b6a2b692b652b6b2768276)) = box30664_12_gram29_run0 := by decide +kernel

private theorem box30664_12_gram29_run : box30664_12_gram28_left.bind (run row30664Orientation.signs 10 0x98b5987282a597b673b6a2b692b652b6b2768276) = box30664_12_gram29_run0 :=
  box30664_12_gram29_run0_eq

private def box30664_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram29_run0 0 0 9 11 (-199853369881415) false).map Grid.toRows)
private def box30664_12_gram29_left : Option (Grid 12) := box30664_12_gram29_leftRows.map Grid.ofRows
private theorem box30664_12_gram29_left_eq : splitChild? row30664Orientation.signs box30664_12_gram29_run0 0 0 9 11 (-199853369881415) false = box30664_12_gram29_left := by decide +kernel

private def box30664_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram29_run0 0 0 9 11 (-199853369881415) true).map Grid.toRows)
private def box30664_12_gram29_right : Option (Grid 12) := box30664_12_gram29_rightRows.map Grid.ofRows
private theorem box30664_12_gram29_right_eq : splitChild? row30664Orientation.signs box30664_12_gram29_run0 0 0 9 11 (-199853369881415) true = box30664_12_gram29_right := by decide +kernel

private def box30664_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram29_left.bind (run row30664Orientation.signs 32 0xb287b863867263b782b7b2877386b276827686a58695829576b3a5939873b863a86353b863b773b6738686a5869576b3a593b8739873a86353b863b773b6738686a58695a593b8739873a86353b863b773b6738686a58695a593b8739873b863a86353b863b773b67386b87686a586959873a86363b773b6738686a586959873a86363b773b6738686a586959873a86363b773b6738686a5a86363a953b6a6b586a5a863a6b9a5b963b9b3a9b596869598b3))).map Grid.toRows)
private def box30664_12_gram30_run0 : Option (Grid 12) := box30664_12_gram30_run0Rows.map Grid.ofRows
private theorem box30664_12_gram30_run0_eq : (box30664_12_gram29_left.bind (run row30664Orientation.signs 32 0xb287b863867263b782b7b2877386b276827686a58695829576b3a5939873b863a86353b863b773b6738686a5869576b3a593b8739873a86353b863b773b6738686a58695a593b8739873a86353b863b773b6738686a58695a593b8739873b863a86353b863b773b67386b87686a586959873a86363b773b6738686a586959873a86363b773b6738686a586959873a86363b773b6738686a5a86363a953b6a6b586a5a863a6b9a5b963b9b3a9b596869598b3)) = box30664_12_gram30_run0 := by decide +kernel

private def box30664_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram30_run0.bind (run row30664Orientation.signs 32 0xb287b863867263b782b7b2877386b276827686a58695829576b3a5939873b863a86353b863b773b6738686a5869576b3a593b8739873a86353b863b773b6738686a58695a593b8739873a86353b863b773b6738686a58695a593b8739873b863a86353b863b773b67386b87686a586959873))).map Grid.toRows)
private def box30664_12_gram30_run32 : Option (Grid 12) := box30664_12_gram30_run32Rows.map Grid.ofRows
private theorem box30664_12_gram30_run32_eq : (box30664_12_gram30_run0.bind (run row30664Orientation.signs 32 0xb287b863867263b782b7b2877386b276827686a58695829576b3a5939873b863a86353b863b773b6738686a5869576b3a593b8739873a86353b863b773b6738686a58695a593b8739873a86353b863b773b6738686a58695a593b8739873b863a86353b863b773b67386b87686a586959873)) = box30664_12_gram30_run32 := by decide +kernel

private def box30664_12_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram30_run32.bind (run row30664Orientation.signs 25 0xb287b863867263b782b7b2877386b276827686a58695829576b3a5939873b863a86353b863b773b6738686a5869576b3a593))).map Grid.toRows)
private def box30664_12_gram30_run64 : Option (Grid 12) := box30664_12_gram30_run64Rows.map Grid.ofRows
private theorem box30664_12_gram30_run64_eq : (box30664_12_gram30_run32.bind (run row30664Orientation.signs 25 0xb287b863867263b782b7b2877386b276827686a58695829576b3a5939873b863a86353b863b773b6738686a5869576b3a593)) = box30664_12_gram30_run64 := by decide +kernel

private theorem box30664_12_gram30_run : box30664_12_gram29_left.bind (run row30664Orientation.signs 89 0xb287b863867263b782b7b2877386b276827686a58695829576b3a5939873b863a86353b863b773b6738686a5869576b3a593b8739873a86353b863b773b6738686a58695a593b8739873a86353b863b773b6738686a58695a593b8739873b863a86353b863b773b67386b87686a586959873a86363b773b6738686a586959873a86363b773b6738686a586959873a86363b773b6738686a5a86363a953b6a6b586a5a863a6b9a5b963b9b3a9b596869598b3) = box30664_12_gram30_run64 :=
  run_from_eq row30664Orientation.signs 32 57 0xb287b863867263b782b7b2877386b276827686a58695829576b3a5939873b863a86353b863b773b6738686a5869576b3a593b8739873a86353b863b773b6738686a58695a593b8739873a86353b863b773b6738686a58695a593b8739873b863a86353b863b773b67386b87686a586959873a86363b773b6738686a586959873a86363b773b6738686a586959873a86363b773b6738686a5a86363a953b6a6b586a5a863a6b9a5b963b9b3a9b596869598b3 box30664_12_gram30_run0_eq (run_from_eq row30664Orientation.signs 32 25 0xb287b863867263b782b7b2877386b276827686a58695829576b3a5939873b863a86353b863b773b6738686a5869576b3a593b8739873a86353b863b773b6738686a58695a593b8739873a86353b863b773b6738686a58695a593b8739873b863a86353b863b773b67386b87686a586959873 box30664_12_gram30_run32_eq (box30664_12_gram30_run64_eq))

def box30664_12_gram30 : Tree 12 := .close 89 0xb287b863867263b782b7b2877386b276827686a58695829576b3a5939873b863a86353b863b773b6738686a5869576b3a593b8739873a86353b863b773b6738686a58695a593b8739873a86353b863b773b6738686a58695a593b8739873b863a86353b863b773b67386b87686a586959873a86363b773b6738686a586959873a86363b773b6738686a586959873a86363b773b6738686a5a86363a953b6a6b586a5a863a6b9a5b963b9b3a9b596869598b3
private theorem box30664_12_gram30_checked : box30664_12_gram30.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box30664_12_gram30_run (by decide +kernel)

private def box30664_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram29_right.bind (run row30664Orientation.signs 32 0x805282b7b2878276b8a586a5a86386b763b77386b87686a5a86386b763b773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b652b6b596869598b3))).map Grid.toRows)
private def box30664_12_gram31_run0 : Option (Grid 12) := box30664_12_gram31_run0Rows.map Grid.ofRows
private theorem box30664_12_gram31_run0_eq : (box30664_12_gram29_right.bind (run row30664Orientation.signs 32 0x805282b7b2878276b8a586a5a86386b763b77386b87686a5a86386b763b773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b652b6b596869598b3)) = box30664_12_gram31_run0 := by decide +kernel

private def box30664_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram31_run0.bind (run row30664Orientation.signs 5 0x805282b7b2878276b8a5))).map Grid.toRows)
private def box30664_12_gram31_run32 : Option (Grid 12) := box30664_12_gram31_run32Rows.map Grid.ofRows
private theorem box30664_12_gram31_run32_eq : (box30664_12_gram31_run0.bind (run row30664Orientation.signs 5 0x805282b7b2878276b8a5)) = box30664_12_gram31_run32 := by decide +kernel

private theorem box30664_12_gram31_run : box30664_12_gram29_right.bind (run row30664Orientation.signs 37 0x805282b7b2878276b8a586a5a86386b763b77386b87686a5a86386b763b773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b652b6b596869598b3) = box30664_12_gram31_run32 :=
  run_from_eq row30664Orientation.signs 32 5 0x805282b7b2878276b8a586a5a86386b763b77386b87686a5a86386b763b773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b652b6b596869598b3 box30664_12_gram31_run0_eq (box30664_12_gram31_run32_eq)

def box30664_12_gram31 : Tree 12 := .close 37 0x805282b7b2878276b8a586a5a86386b763b77386b87686a5a86386b763b773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b652b6b596869598b3
private theorem box30664_12_gram31_checked : box30664_12_gram31.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram31_run (by decide +kernel)

def box30664_12_gram29 : Tree 12 := .split 10 0x98b5987282a597b673b6a2b692b652b6b2768276 9 11 (-199853369881415) box30664_12_gram30 box30664_12_gram31
private theorem box30664_12_gram29_checked : box30664_12_gram29.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram29_run box30664_12_gram29_left_eq box30664_12_gram29_right_eq box30664_12_gram30_checked box30664_12_gram31_checked

private def box30664_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram28_right.bind (run row30664Orientation.signs 21 0x98b5a2b5a5929870a230a2b5a0b580b3b052504142b7b492549270924092429797b692b652b632b6b276))).map Grid.toRows)
private def box30664_12_gram32_run0 : Option (Grid 12) := box30664_12_gram32_run0Rows.map Grid.ofRows
private theorem box30664_12_gram32_run0_eq : (box30664_12_gram28_right.bind (run row30664Orientation.signs 21 0x98b5a2b5a5929870a230a2b5a0b580b3b052504142b7b492549270924092429797b692b652b632b6b276)) = box30664_12_gram32_run0 := by decide +kernel

private theorem box30664_12_gram32_run : box30664_12_gram28_right.bind (run row30664Orientation.signs 21 0x98b5a2b5a5929870a230a2b5a0b580b3b052504142b7b492549270924092429797b692b652b632b6b276) = box30664_12_gram32_run0 :=
  box30664_12_gram32_run0_eq

private def box30664_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram32_run0 0 0 9 11 (-199853369881415) false).map Grid.toRows)
private def box30664_12_gram32_left : Option (Grid 12) := box30664_12_gram32_leftRows.map Grid.ofRows
private theorem box30664_12_gram32_left_eq : splitChild? row30664Orientation.signs box30664_12_gram32_run0 0 0 9 11 (-199853369881415) false = box30664_12_gram32_left := by decide +kernel

private def box30664_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram32_run0 0 0 9 11 (-199853369881415) true).map Grid.toRows)
private def box30664_12_gram32_right : Option (Grid 12) := box30664_12_gram32_rightRows.map Grid.ofRows
private theorem box30664_12_gram32_right_eq : splitChild? row30664Orientation.signs box30664_12_gram32_run0 0 0 9 11 (-199853369881415) true = box30664_12_gram32_right := by decide +kernel

private def box30664_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram32_left.bind (run row30664Orientation.signs 30 0xa0b390a3b863b052504186a5a86398b586a5a0b3a863409286a5a86363a973b653b6a6b586a5b0a3a863b052a6b9a5b963b9b3a952b6b596869598b3))).map Grid.toRows)
private def box30664_12_gram33_run0 : Option (Grid 12) := box30664_12_gram33_run0Rows.map Grid.ofRows
private theorem box30664_12_gram33_run0_eq : (box30664_12_gram32_left.bind (run row30664Orientation.signs 30 0xa0b390a3b863b052504186a5a86398b586a5a0b3a863409286a5a86363a973b653b6a6b586a5b0a3a863b052a6b9a5b963b9b3a952b6b596869598b3)) = box30664_12_gram33_run0 := by decide +kernel

private theorem box30664_12_gram33_run : box30664_12_gram32_left.bind (run row30664Orientation.signs 30 0xa0b390a3b863b052504186a5a86398b586a5a0b3a863409286a5a86363a973b653b6a6b586a5b0a3a863b052a6b9a5b963b9b3a952b6b596869598b3) = box30664_12_gram33_run0 :=
  box30664_12_gram33_run0_eq

private def box30664_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram33_run0 0 0 6 7 (114168162123525) false).map Grid.toRows)
private def box30664_12_gram33_left : Option (Grid 12) := box30664_12_gram33_leftRows.map Grid.ofRows
private theorem box30664_12_gram33_left_eq : splitChild? row30664Orientation.signs box30664_12_gram33_run0 0 0 6 7 (114168162123525) false = box30664_12_gram33_left := by decide +kernel

private def box30664_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram33_run0 0 0 6 7 (114168162123525) true).map Grid.toRows)
private def box30664_12_gram33_right : Option (Grid 12) := box30664_12_gram33_rightRows.map Grid.ofRows
private theorem box30664_12_gram33_right_eq : splitChild? row30664Orientation.signs box30664_12_gram33_run0 0 0 6 7 (114168162123525) true = box30664_12_gram33_right := by decide +kernel

private def box30664_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram33_left.bind (run row30664Orientation.signs 25 0xb872b85252a882b7b287b876a2b5b8a586a58695829598a3a893a5939873a86353b863b797b673b692b652b67386b876b276))).map Grid.toRows)
private def box30664_12_gram34_run0 : Option (Grid 12) := box30664_12_gram34_run0Rows.map Grid.ofRows
private theorem box30664_12_gram34_run0_eq : (box30664_12_gram33_left.bind (run row30664Orientation.signs 25 0xb872b85252a882b7b287b876a2b5b8a586a58695829598a3a893a5939873a86353b863b797b673b692b652b67386b876b276)) = box30664_12_gram34_run0 := by decide +kernel

private theorem box30664_12_gram34_run : box30664_12_gram33_left.bind (run row30664Orientation.signs 25 0xb872b85252a882b7b287b876a2b5b8a586a58695829598a3a893a5939873a86353b863b797b673b692b652b67386b876b276) = box30664_12_gram34_run0 :=
  box30664_12_gram34_run0_eq

def box30664_12_gram34 : Tree 12 := .close 25 0xb872b85252a882b7b287b876a2b5b8a586a58695829598a3a893a5939873a86353b863b797b673b692b652b67386b876b276
private theorem box30664_12_gram34_checked : box30664_12_gram34.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box30664_12_gram34_run (by decide +kernel)

private def box30664_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram33_right.bind (run row30664Orientation.signs 32 0x9385986598538672532053b852a882b732b6b876b8a586a5829598a3a893a863a592987286725041a23063b782b773b632b67386a2b5b8a586a586958295a0b39873a863a592549250924092b052a230a2b963b742b797b673b692b652b632b67386b276))).map Grid.toRows)
private def box30664_12_gram35_run0 : Option (Grid 12) := box30664_12_gram35_run0Rows.map Grid.ofRows
private theorem box30664_12_gram35_run0_eq : (box30664_12_gram33_right.bind (run row30664Orientation.signs 32 0x9385986598538672532053b852a882b732b6b876b8a586a5829598a3a893a863a592987286725041a23063b782b773b632b67386a2b5b8a586a586958295a0b39873a863a592549250924092b052a230a2b963b742b797b673b692b652b632b67386b276)) = box30664_12_gram35_run0 := by decide +kernel

private def box30664_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram35_run0.bind (run row30664Orientation.signs 18 0x9385986598538672532053b852a882b732b6b876b8a586a5829598a3a893a863a5929872))).map Grid.toRows)
private def box30664_12_gram35_run32 : Option (Grid 12) := box30664_12_gram35_run32Rows.map Grid.ofRows
private theorem box30664_12_gram35_run32_eq : (box30664_12_gram35_run0.bind (run row30664Orientation.signs 18 0x9385986598538672532053b852a882b732b6b876b8a586a5829598a3a893a863a5929872)) = box30664_12_gram35_run32 := by decide +kernel

private theorem box30664_12_gram35_run : box30664_12_gram33_right.bind (run row30664Orientation.signs 50 0x9385986598538672532053b852a882b732b6b876b8a586a5829598a3a893a863a592987286725041a23063b782b773b632b67386a2b5b8a586a586958295a0b39873a863a592549250924092b052a230a2b963b742b797b673b692b652b632b67386b276) = box30664_12_gram35_run32 :=
  run_from_eq row30664Orientation.signs 32 18 0x9385986598538672532053b852a882b732b6b876b8a586a5829598a3a893a863a592987286725041a23063b782b773b632b67386a2b5b8a586a586958295a0b39873a863a592549250924092b052a230a2b963b742b797b673b692b652b632b67386b276 box30664_12_gram35_run0_eq (box30664_12_gram35_run32_eq)

def box30664_12_gram35 : Tree 12 := .close 50 0x9385986598538672532053b852a882b732b6b876b8a586a5829598a3a893a863a592987286725041a23063b782b773b632b67386a2b5b8a586a586958295a0b39873a863a592549250924092b052a230a2b963b742b797b673b692b652b632b67386b276
private theorem box30664_12_gram35_checked : box30664_12_gram35.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram35_run (by decide +kernel)

def box30664_12_gram33 : Tree 12 := .split 30 0xa0b390a3b863b052504186a5a86398b586a5a0b3a863409286a5a86363a973b653b6a6b586a5b0a3a863b052a6b9a5b963b9b3a952b6b596869598b3 6 7 (114168162123525) box30664_12_gram34 box30664_12_gram35
private theorem box30664_12_gram33_checked : box30664_12_gram33.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram33_run box30664_12_gram33_left_eq box30664_12_gram33_right_eq box30664_12_gram34_checked box30664_12_gram35_checked

private def box30664_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram32_right.bind (run row30664Orientation.signs 32 0xb687b876b8a58695a893a59398538672532053b852a882b7b287b876b8a586a58295a8939873a86398535092867250415290a230532053b852a882b773b632b67386b8768276b8a586a586958295a893a0939873a863409290525041a23063a973b632b67386a6b586a5a0b3a093a86394a2549250924092b0529052504194ba54baa6b9a5b963b9b3a997b673b692b652b6b596a2b5869598b394a2a5924092))).map Grid.toRows)
private def box30664_12_gram36_run0 : Option (Grid 12) := box30664_12_gram36_run0Rows.map Grid.ofRows
private theorem box30664_12_gram36_run0_eq : (box30664_12_gram32_right.bind (run row30664Orientation.signs 32 0xb687b876b8a58695a893a59398538672532053b852a882b7b287b876b8a586a58295a8939873a86398535092867250415290a230532053b852a882b773b632b67386b8768276b8a586a586958295a893a0939873a863409290525041a23063a973b632b67386a6b586a5a0b3a093a86394a2549250924092b0529052504194ba54baa6b9a5b963b9b3a997b673b692b652b6b596a2b5869598b394a2a5924092)) = box30664_12_gram36_run0 := by decide +kernel

private def box30664_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram36_run0.bind (run row30664Orientation.signs 32 0xb687b876b8a58695a893a59398538672532053b852a882b7b287b876b8a586a58295a8939873a86398535092867250415290a230532053b852a882b773b632b67386b8768276b8a586a586958295a893a0939873a863409290525041a23063a9))).map Grid.toRows)
private def box30664_12_gram36_run32 : Option (Grid 12) := box30664_12_gram36_run32Rows.map Grid.ofRows
private theorem box30664_12_gram36_run32_eq : (box30664_12_gram36_run0.bind (run row30664Orientation.signs 32 0xb687b876b8a58695a893a59398538672532053b852a882b7b287b876b8a586a58295a8939873a86398535092867250415290a230532053b852a882b773b632b67386b8768276b8a586a586958295a893a0939873a863409290525041a23063a9)) = box30664_12_gram36_run32 := by decide +kernel

private def box30664_12_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram36_run32.bind (run row30664Orientation.signs 16 0xb687b876b8a58695a893a59398538672532053b852a882b7b287b876b8a586a5))).map Grid.toRows)
private def box30664_12_gram36_run64 : Option (Grid 12) := box30664_12_gram36_run64Rows.map Grid.ofRows
private theorem box30664_12_gram36_run64_eq : (box30664_12_gram36_run32.bind (run row30664Orientation.signs 16 0xb687b876b8a58695a893a59398538672532053b852a882b7b287b876b8a586a5)) = box30664_12_gram36_run64 := by decide +kernel

private theorem box30664_12_gram36_run : box30664_12_gram32_right.bind (run row30664Orientation.signs 80 0xb687b876b8a58695a893a59398538672532053b852a882b7b287b876b8a586a58295a8939873a86398535092867250415290a230532053b852a882b773b632b67386b8768276b8a586a586958295a893a0939873a863409290525041a23063a973b632b67386a6b586a5a0b3a093a86394a2549250924092b0529052504194ba54baa6b9a5b963b9b3a997b673b692b652b6b596a2b5869598b394a2a5924092) = box30664_12_gram36_run64 :=
  run_from_eq row30664Orientation.signs 32 48 0xb687b876b8a58695a893a59398538672532053b852a882b7b287b876b8a586a58295a8939873a86398535092867250415290a230532053b852a882b773b632b67386b8768276b8a586a586958295a893a0939873a863409290525041a23063a973b632b67386a6b586a5a0b3a093a86394a2549250924092b0529052504194ba54baa6b9a5b963b9b3a997b673b692b652b6b596a2b5869598b394a2a5924092 box30664_12_gram36_run0_eq (run_from_eq row30664Orientation.signs 32 16 0xb687b876b8a58695a893a59398538672532053b852a882b7b287b876b8a586a58295a8939873a86398535092867250415290a230532053b852a882b773b632b67386b8768276b8a586a586958295a893a0939873a863409290525041a23063a9 box30664_12_gram36_run32_eq (box30664_12_gram36_run64_eq))

def box30664_12_gram36 : Tree 12 := .close 80 0xb687b876b8a58695a893a59398538672532053b852a882b7b287b876b8a586a58295a8939873a86398535092867250415290a230532053b852a882b773b632b67386b8768276b8a586a586958295a893a0939873a863409290525041a23063a973b632b67386a6b586a5a0b3a093a86394a2549250924092b0529052504194ba54baa6b9a5b963b9b3a997b673b692b652b6b596a2b5869598b394a2a5924092
private theorem box30664_12_gram36_checked : box30664_12_gram36.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram36_run (by decide +kernel)

def box30664_12_gram32 : Tree 12 := .split 21 0x98b5a2b5a5929870a230a2b5a0b580b3b052504142b7b492549270924092429797b692b652b632b6b276 9 11 (-199853369881415) box30664_12_gram33 box30664_12_gram36
private theorem box30664_12_gram32_checked : box30664_12_gram32.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box30664_12_gram32_run box30664_12_gram32_left_eq box30664_12_gram32_right_eq box30664_12_gram33_checked box30664_12_gram36_checked

def box30664_12_gram28 : Tree 12 := .split 4 0xa6b3a6b9b3a9b596 6 7 (108548709445530) box30664_12_gram29 box30664_12_gram32
private theorem box30664_12_gram28_checked : box30664_12_gram28.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram28_run box30664_12_gram28_left_eq box30664_12_gram28_right_eq box30664_12_gram29_checked box30664_12_gram32_checked

private def box30664_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram27_right.bind (run row30664Orientation.signs 5 0x63a994baa6b9b596b492))).map Grid.toRows)
private def box30664_12_gram37_run0 : Option (Grid 12) := box30664_12_gram37_run0Rows.map Grid.ofRows
private theorem box30664_12_gram37_run0_eq : (box30664_12_gram27_right.bind (run row30664Orientation.signs 5 0x63a994baa6b9b596b492)) = box30664_12_gram37_run0 := by decide +kernel

private theorem box30664_12_gram37_run : box30664_12_gram27_right.bind (run row30664Orientation.signs 5 0x63a994baa6b9b596b492) = box30664_12_gram37_run0 :=
  box30664_12_gram37_run0_eq

private def box30664_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram37_run0 0 0 6 7 (108548709445530) false).map Grid.toRows)
private def box30664_12_gram37_left : Option (Grid 12) := box30664_12_gram37_leftRows.map Grid.ofRows
private theorem box30664_12_gram37_left_eq : splitChild? row30664Orientation.signs box30664_12_gram37_run0 0 0 6 7 (108548709445530) false = box30664_12_gram37_left := by decide +kernel

private def box30664_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram37_run0 0 0 6 7 (108548709445530) true).map Grid.toRows)
private def box30664_12_gram37_right : Option (Grid 12) := box30664_12_gram37_rightRows.map Grid.ofRows
private theorem box30664_12_gram37_right_eq : splitChild? row30664Orientation.signs box30664_12_gram37_run0 0 0 6 7 (108548709445530) true = box30664_12_gram37_right := by decide +kernel

private def box30664_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram37_left.bind (run row30664Orientation.signs 5 0x409242b773b692b6b276))).map Grid.toRows)
private def box30664_12_gram38_run0 : Option (Grid 12) := box30664_12_gram38_run0Rows.map Grid.ofRows
private theorem box30664_12_gram38_run0_eq : (box30664_12_gram37_left.bind (run row30664Orientation.signs 5 0x409242b773b692b6b276)) = box30664_12_gram38_run0 := by decide +kernel

private theorem box30664_12_gram38_run : box30664_12_gram37_left.bind (run row30664Orientation.signs 5 0x409242b773b692b6b276) = box30664_12_gram38_run0 :=
  box30664_12_gram38_run0_eq

private def box30664_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram38_run0 0 0 9 11 (-180162394345365) false).map Grid.toRows)
private def box30664_12_gram38_left : Option (Grid 12) := box30664_12_gram38_leftRows.map Grid.ofRows
private theorem box30664_12_gram38_left_eq : splitChild? row30664Orientation.signs box30664_12_gram38_run0 0 0 9 11 (-180162394345365) false = box30664_12_gram38_left := by decide +kernel

private def box30664_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram38_run0 0 0 9 11 (-180162394345365) true).map Grid.toRows)
private def box30664_12_gram38_right : Option (Grid 12) := box30664_12_gram38_rightRows.map Grid.ofRows
private theorem box30664_12_gram38_right_eq : splitChild? row30664Orientation.signs box30664_12_gram38_run0 0 0 9 11 (-180162394345365) true = box30664_12_gram38_right := by decide +kernel

private def box30664_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram38_left.bind (run row30664Orientation.signs 32 0x976576b375b3978375839853532053b873b632b67386b876b8a586a586959873a8639853504163a973b67386a6b586a5a86340929052504154baa6b9a5b963b953b9b3a997b652b6b596))).map Grid.toRows)
private def box30664_12_gram39_run0 : Option (Grid 12) := box30664_12_gram39_run0Rows.map Grid.ofRows
private theorem box30664_12_gram39_run0_eq : (box30664_12_gram38_left.bind (run row30664Orientation.signs 32 0x976576b375b3978375839853532053b873b632b67386b876b8a586a586959873a8639853504163a973b67386a6b586a5a86340929052504154baa6b9a5b963b953b9b3a997b652b6b596)) = box30664_12_gram39_run0 := by decide +kernel

private def box30664_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram39_run0.bind (run row30664Orientation.signs 5 0x976576b375b397837583))).map Grid.toRows)
private def box30664_12_gram39_run32 : Option (Grid 12) := box30664_12_gram39_run32Rows.map Grid.ofRows
private theorem box30664_12_gram39_run32_eq : (box30664_12_gram39_run0.bind (run row30664Orientation.signs 5 0x976576b375b397837583)) = box30664_12_gram39_run32 := by decide +kernel

private theorem box30664_12_gram39_run : box30664_12_gram38_left.bind (run row30664Orientation.signs 37 0x976576b375b3978375839853532053b873b632b67386b876b8a586a586959873a8639853504163a973b67386a6b586a5a86340929052504154baa6b9a5b963b953b9b3a997b652b6b596) = box30664_12_gram39_run32 :=
  run_from_eq row30664Orientation.signs 32 5 0x976576b375b3978375839853532053b873b632b67386b876b8a586a586959873a8639853504163a973b67386a6b586a5a86340929052504154baa6b9a5b963b953b9b3a997b652b6b596 box30664_12_gram39_run0_eq (box30664_12_gram39_run32_eq)

def box30664_12_gram39 : Tree 12 := .close 37 0x976576b375b3978375839853532053b873b632b67386b876b8a586a586959873a8639853504163a973b67386a6b586a5a86340929052504154baa6b9a5b963b953b9b3a997b652b6b596
private theorem box30664_12_gram39_checked : box30664_12_gram39.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box30664_12_gram39_run (by decide +kernel)

private def box30664_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram38_right.bind (run row30664Orientation.signs 32 0x50747093758390524051504152905320541073b632b6738686a550b3a86340927062b052905260524091504194ba54baa6b9a5b963b953b9b3a997b675b692b652b6b596))).map Grid.toRows)
private def box30664_12_gram40_run0 : Option (Grid 12) := box30664_12_gram40_run0Rows.map Grid.ofRows
private theorem box30664_12_gram40_run0_eq : (box30664_12_gram38_right.bind (run row30664Orientation.signs 32 0x50747093758390524051504152905320541073b632b6738686a550b3a86340927062b052905260524091504194ba54baa6b9a5b963b953b9b3a997b675b692b652b6b596)) = box30664_12_gram40_run0 := by decide +kernel

private def box30664_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram40_run0.bind (run row30664Orientation.signs 2 0x50747093))).map Grid.toRows)
private def box30664_12_gram40_run32 : Option (Grid 12) := box30664_12_gram40_run32Rows.map Grid.ofRows
private theorem box30664_12_gram40_run32_eq : (box30664_12_gram40_run0.bind (run row30664Orientation.signs 2 0x50747093)) = box30664_12_gram40_run32 := by decide +kernel

private theorem box30664_12_gram40_run : box30664_12_gram38_right.bind (run row30664Orientation.signs 34 0x50747093758390524051504152905320541073b632b6738686a550b3a86340927062b052905260524091504194ba54baa6b9a5b963b953b9b3a997b675b692b652b6b596) = box30664_12_gram40_run32 :=
  run_from_eq row30664Orientation.signs 32 2 0x50747093758390524051504152905320541073b632b6738686a550b3a86340927062b052905260524091504194ba54baa6b9a5b963b953b9b3a997b675b692b652b6b596 box30664_12_gram40_run0_eq (box30664_12_gram40_run32_eq)

def box30664_12_gram40 : Tree 12 := .close 34 0x50747093758390524051504152905320541073b632b6738686a550b3a86340927062b052905260524091504194ba54baa6b9a5b963b953b9b3a997b675b692b652b6b596
private theorem box30664_12_gram40_checked : box30664_12_gram40.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram40_run (by decide +kernel)

def box30664_12_gram38 : Tree 12 := .split 5 0x409242b773b692b6b276 9 11 (-180162394345365) box30664_12_gram39 box30664_12_gram40
private theorem box30664_12_gram38_checked : box30664_12_gram38.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram38_run box30664_12_gram38_left_eq box30664_12_gram38_right_eq box30664_12_gram39_checked box30664_12_gram40_checked

private def box30664_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram37_right.bind (run row30664Orientation.signs 31 0x10424251405121909165219461435492509291526152905243915290219031205041437621945492409264b742b76497429797b673b692b652b632b6b276))).map Grid.toRows)
private def box30664_12_gram41_run0 : Option (Grid 12) := box30664_12_gram41_run0Rows.map Grid.ofRows
private theorem box30664_12_gram41_run0_eq : (box30664_12_gram37_right.bind (run row30664Orientation.signs 31 0x10424251405121909165219461435492509291526152905243915290219031205041437621945492409264b742b76497429797b673b692b652b632b6b276)) = box30664_12_gram41_run0 := by decide +kernel

private theorem box30664_12_gram41_run : box30664_12_gram37_right.bind (run row30664Orientation.signs 31 0x10424251405121909165219461435492509291526152905243915290219031205041437621945492409264b742b76497429797b673b692b652b632b6b276) = box30664_12_gram41_run0 :=
  box30664_12_gram41_run0_eq

def box30664_12_gram41 : Tree 12 := .close 31 0x10424251405121909165219461435492509291526152905243915290219031205041437621945492409264b742b76497429797b673b692b652b632b6b276
private theorem box30664_12_gram41_checked : box30664_12_gram41.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram41_run (by decide +kernel)

def box30664_12_gram37 : Tree 12 := .split 5 0x63a994baa6b9b596b492 6 7 (108548709445530) box30664_12_gram38 box30664_12_gram41
private theorem box30664_12_gram37_checked : box30664_12_gram37.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box30664_12_gram37_run box30664_12_gram37_left_eq box30664_12_gram37_right_eq box30664_12_gram38_checked box30664_12_gram41_checked

def box30664_12_gram27 : Tree 12 := .split 2 0xb2765276 9 11 (-190007882113390) box30664_12_gram28 box30664_12_gram37
theorem box30664_12_gram27_checked : box30664_12_gram27.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box30664_12_gram27_run box30664_12_gram27_left_eq box30664_12_gram27_right_eq box30664_12_gram28_checked box30664_12_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
