module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram978_right.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_2_gram1024_run0 : Option (Grid 11) := box17503_2_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1024_run0_eq : (box17503_2_gram978_right.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_2_gram1024_run0 := by decide +kernel

private theorem box17503_2_gram1024_run : box17503_2_gram978_right.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_2_gram1024_run0 :=
  box17503_2_gram1024_run0_eq

private def box17503_2_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1024_run0 0 0 8 10 (-14746568900761) false).map Grid.toRows)
private def box17503_2_gram1024_left : Option (Grid 11) := box17503_2_gram1024_leftRows.map Grid.ofRows
private theorem box17503_2_gram1024_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1024_run0 0 0 8 10 (-14746568900761) false = box17503_2_gram1024_left := by decide +kernel

private def box17503_2_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1024_run0 0 0 8 10 (-14746568900761) true).map Grid.toRows)
private def box17503_2_gram1024_right : Option (Grid 11) := box17503_2_gram1024_rightRows.map Grid.ofRows
private theorem box17503_2_gram1024_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1024_run0 0 0 8 10 (-14746568900761) true = box17503_2_gram1024_right := by decide +kernel

private theorem box17503_2_gram1025_run : box17503_2_gram1024_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram1024_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram1024_left

private def box17503_2_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1024_left 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram1025_left : Option (Grid 11) := box17503_2_gram1025_leftRows.map Grid.ofRows
private theorem box17503_2_gram1025_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1024_left 0 0 1 8 (170531361739392) false = box17503_2_gram1025_left := by decide +kernel

private def box17503_2_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1024_left 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram1025_right : Option (Grid 11) := box17503_2_gram1025_rightRows.map Grid.ofRows
private theorem box17503_2_gram1025_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1024_left 0 0 1 8 (170531361739392) true = box17503_2_gram1025_right := by decide +kernel

private def box17503_2_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1025_left.bind (run row17503Orientation.signs 8 0x91a4918393814381a94184a551a4918354a1938151a4918354a191a451a451a88031))).map Grid.toRows)
private def box17503_2_gram1026_run0 : Option (Grid 11) := box17503_2_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1026_run0_eq : (box17503_2_gram1025_left.bind (run row17503Orientation.signs 8 0x91a4918393814381a94184a551a4918354a1938151a4918354a191a451a451a88031)) = box17503_2_gram1026_run0 := by decide +kernel

private def box17503_2_gram1026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1026_run0.bind (run row17503Orientation.signs 8 0x91a4918393814381a94184a551a4918354a1))).map Grid.toRows)
private def box17503_2_gram1026_run8 : Option (Grid 11) := box17503_2_gram1026_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1026_run8_eq : (box17503_2_gram1026_run0.bind (run row17503Orientation.signs 8 0x91a4918393814381a94184a551a4918354a1)) = box17503_2_gram1026_run8 := by decide +kernel

private def box17503_2_gram1026_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1026_run8.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_2_gram1026_run16 : Option (Grid 11) := box17503_2_gram1026_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1026_run16_eq : (box17503_2_gram1026_run8.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_2_gram1026_run16 := by decide +kernel

private theorem box17503_2_gram1026_run : box17503_2_gram1025_left.bind (run row17503Orientation.signs 17 0x91a4918393814381a94184a551a4918354a1938151a4918354a191a451a451a88031) = box17503_2_gram1026_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x91a4918393814381a94184a551a4918354a1938151a4918354a191a451a451a88031 box17503_2_gram1026_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x91a4918393814381a94184a551a4918354a1 box17503_2_gram1026_run8_eq (box17503_2_gram1026_run16_eq))

private def box17503_2_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1026_run16 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram1026_left : Option (Grid 11) := box17503_2_gram1026_leftRows.map Grid.ofRows
private theorem box17503_2_gram1026_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1026_run16 0 0 1 10 (182595846254938) false = box17503_2_gram1026_left := by decide +kernel

private def box17503_2_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1026_run16 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram1026_right : Option (Grid 11) := box17503_2_gram1026_rightRows.map Grid.ofRows
private theorem box17503_2_gram1026_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1026_run16 0 0 1 10 (182595846254938) true = box17503_2_gram1026_right := by decide +kernel

private def box17503_2_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1026_left.bind (run row17503Orientation.signs 8 0x438193a884a591a451a454a19381a941))).map Grid.toRows)
private def box17503_2_gram1027_run0 : Option (Grid 11) := box17503_2_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1027_run0_eq : (box17503_2_gram1026_left.bind (run row17503Orientation.signs 8 0x438193a884a591a451a454a19381a941)) = box17503_2_gram1027_run0 := by decide +kernel

private theorem box17503_2_gram1027_run : box17503_2_gram1026_left.bind (run row17503Orientation.signs 8 0x438193a884a591a451a454a19381a941) = box17503_2_gram1027_run0 :=
  box17503_2_gram1027_run0_eq

private def box17503_2_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1027_run0 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram1027_left : Option (Grid 11) := box17503_2_gram1027_leftRows.map Grid.ofRows
private theorem box17503_2_gram1027_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1027_run0 0 0 8 10 (-27658051774160) false = box17503_2_gram1027_left := by decide +kernel

private def box17503_2_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1027_run0 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram1027_right : Option (Grid 11) := box17503_2_gram1027_rightRows.map Grid.ofRows
private theorem box17503_2_gram1027_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1027_run0 0 0 8 10 (-27658051774160) true = box17503_2_gram1027_right := by decide +kernel

private def box17503_2_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1027_left.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a851a89183a941))).map Grid.toRows)
private def box17503_2_gram1028_run0 : Option (Grid 11) := box17503_2_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1028_run0_eq : (box17503_2_gram1027_left.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a851a89183a941)) = box17503_2_gram1028_run0 := by decide +kernel

private def box17503_2_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1028_run0.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a4918354a1a94193a891a4))).map Grid.toRows)
private def box17503_2_gram1028_run8 : Option (Grid 11) := box17503_2_gram1028_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1028_run8_eq : (box17503_2_gram1028_run0.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a4918354a1a94193a891a4)) = box17503_2_gram1028_run8 := by decide +kernel

private def box17503_2_gram1028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1028_run8.bind (run row17503Orientation.signs 2 0x93a8a251))).map Grid.toRows)
private def box17503_2_gram1028_run16 : Option (Grid 11) := box17503_2_gram1028_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1028_run16_eq : (box17503_2_gram1028_run8.bind (run row17503Orientation.signs 2 0x93a8a251)) = box17503_2_gram1028_run16 := by decide +kernel

private theorem box17503_2_gram1028_run : box17503_2_gram1027_left.bind (run row17503Orientation.signs 18 0x93a8a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a851a89183a941) = box17503_2_gram1028_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a8a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a851a89183a941 box17503_2_gram1028_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a251a94191a451a4918354a1a94193a891a4 box17503_2_gram1028_run8_eq (box17503_2_gram1028_run16_eq))

private def box17503_2_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1028_run16 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram1028_left : Option (Grid 11) := box17503_2_gram1028_leftRows.map Grid.ofRows
private theorem box17503_2_gram1028_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1028_run16 0 0 1 8 (158043378044919) false = box17503_2_gram1028_left := by decide +kernel

private def box17503_2_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1028_run16 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram1028_right : Option (Grid 11) := box17503_2_gram1028_rightRows.map Grid.ofRows
private theorem box17503_2_gram1028_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1028_run16 0 0 1 8 (158043378044919) true = box17503_2_gram1028_right := by decide +kernel

private def box17503_2_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1028_left.bind (run row17503Orientation.signs 8 0x50a250929582905292a1a25182a02130321032a993a891a890a8a29882a5a2859285a293a943954354a182a0215093a853a851a850a8a94350a1a3814381a08190318031))).map Grid.toRows)
private def box17503_2_gram1029_run0 : Option (Grid 11) := box17503_2_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1029_run0_eq : (box17503_2_gram1028_left.bind (run row17503Orientation.signs 8 0x50a250929582905292a1a25182a02130321032a993a891a890a8a29882a5a2859285a293a943954354a182a0215093a853a851a850a8a94350a1a3814381a08190318031)) = box17503_2_gram1029_run0 := by decide +kernel

private def box17503_2_gram1029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1029_run0.bind (run row17503Orientation.signs 8 0x50a250929582905292a1a25182a02130321032a993a891a890a8a29882a5a2859285a293a943954354a182a0215093a853a851a8))).map Grid.toRows)
private def box17503_2_gram1029_run8 : Option (Grid 11) := box17503_2_gram1029_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1029_run8_eq : (box17503_2_gram1029_run0.bind (run row17503Orientation.signs 8 0x50a250929582905292a1a25182a02130321032a993a891a890a8a29882a5a2859285a293a943954354a182a0215093a853a851a8)) = box17503_2_gram1029_run8 := by decide +kernel

private def box17503_2_gram1029_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1029_run8.bind (run row17503Orientation.signs 8 0x50a250929582905292a1a25182a02130321032a993a891a890a8a29882a5a2859285a293))).map Grid.toRows)
private def box17503_2_gram1029_run16 : Option (Grid 11) := box17503_2_gram1029_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1029_run16_eq : (box17503_2_gram1029_run8.bind (run row17503Orientation.signs 8 0x50a250929582905292a1a25182a02130321032a993a891a890a8a29882a5a2859285a293)) = box17503_2_gram1029_run16 := by decide +kernel

private def box17503_2_gram1029_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1029_run16.bind (run row17503Orientation.signs 8 0x50a250929582905292a1a25182a02130321032a9))).map Grid.toRows)
private def box17503_2_gram1029_run24 : Option (Grid 11) := box17503_2_gram1029_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1029_run24_eq : (box17503_2_gram1029_run16.bind (run row17503Orientation.signs 8 0x50a250929582905292a1a25182a02130321032a9)) = box17503_2_gram1029_run24 := by decide +kernel

private def box17503_2_gram1029_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1029_run24.bind (run row17503Orientation.signs 2 0x50a25092))).map Grid.toRows)
private def box17503_2_gram1029_run32 : Option (Grid 11) := box17503_2_gram1029_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1029_run32_eq : (box17503_2_gram1029_run24.bind (run row17503Orientation.signs 2 0x50a25092)) = box17503_2_gram1029_run32 := by decide +kernel

private theorem box17503_2_gram1029_run : box17503_2_gram1028_left.bind (run row17503Orientation.signs 34 0x50a250929582905292a1a25182a02130321032a993a891a890a8a29882a5a2859285a293a943954354a182a0215093a853a851a850a8a94350a1a3814381a08190318031) = box17503_2_gram1029_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x50a250929582905292a1a25182a02130321032a993a891a890a8a29882a5a2859285a293a943954354a182a0215093a853a851a850a8a94350a1a3814381a08190318031 box17503_2_gram1029_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x50a250929582905292a1a25182a02130321032a993a891a890a8a29882a5a2859285a293a943954354a182a0215093a853a851a8 box17503_2_gram1029_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x50a250929582905292a1a25182a02130321032a993a891a890a8a29882a5a2859285a293 box17503_2_gram1029_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x50a250929582905292a1a25182a02130321032a9 box17503_2_gram1029_run24_eq (box17503_2_gram1029_run32_eq))))

def box17503_2_gram1029 : Tree 11 := .close 34 0x50a250929582905292a1a25182a02130321032a993a891a890a8a29882a5a2859285a293a943954354a182a0215093a853a851a850a8a94350a1a3814381a08190318031
private theorem box17503_2_gram1029_checked : box17503_2_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1028_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1029_run (by decide +kernel)

private def box17503_2_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1028_right.bind (run row17503Orientation.signs 8 0xa932a2803210219882a5a28591a492a3a2939183a9434381a25182a0215093a851a850a8a94384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_2_gram1030_run0 : Option (Grid 11) := box17503_2_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1030_run0_eq : (box17503_2_gram1028_right.bind (run row17503Orientation.signs 8 0xa932a2803210219882a5a28591a492a3a2939183a9434381a25182a0215093a851a850a8a94384a150a1a3814381a0818031)) = box17503_2_gram1030_run0 := by decide +kernel

private def box17503_2_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1030_run0.bind (run row17503Orientation.signs 8 0xa932a2803210219882a5a28591a492a3a2939183a9434381a25182a0215093a851a8))).map Grid.toRows)
private def box17503_2_gram1030_run8 : Option (Grid 11) := box17503_2_gram1030_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1030_run8_eq : (box17503_2_gram1030_run0.bind (run row17503Orientation.signs 8 0xa932a2803210219882a5a28591a492a3a2939183a9434381a25182a0215093a851a8)) = box17503_2_gram1030_run8 := by decide +kernel

private def box17503_2_gram1030_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1030_run8.bind (run row17503Orientation.signs 8 0xa932a2803210219882a5a28591a492a3a293))).map Grid.toRows)
private def box17503_2_gram1030_run16 : Option (Grid 11) := box17503_2_gram1030_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1030_run16_eq : (box17503_2_gram1030_run8.bind (run row17503Orientation.signs 8 0xa932a2803210219882a5a28591a492a3a293)) = box17503_2_gram1030_run16 := by decide +kernel

private def box17503_2_gram1030_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1030_run16.bind (run row17503Orientation.signs 1 0xa932))).map Grid.toRows)
private def box17503_2_gram1030_run24 : Option (Grid 11) := box17503_2_gram1030_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1030_run24_eq : (box17503_2_gram1030_run16.bind (run row17503Orientation.signs 1 0xa932)) = box17503_2_gram1030_run24 := by decide +kernel

private theorem box17503_2_gram1030_run : box17503_2_gram1028_right.bind (run row17503Orientation.signs 25 0xa932a2803210219882a5a28591a492a3a2939183a9434381a25182a0215093a851a850a8a94384a150a1a3814381a0818031) = box17503_2_gram1030_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa932a2803210219882a5a28591a492a3a2939183a9434381a25182a0215093a851a850a8a94384a150a1a3814381a0818031 box17503_2_gram1030_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa932a2803210219882a5a28591a492a3a2939183a9434381a25182a0215093a851a8 box17503_2_gram1030_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa932a2803210219882a5a28591a492a3a293 box17503_2_gram1030_run16_eq (box17503_2_gram1030_run24_eq)))

def box17503_2_gram1030 : Tree 11 := .close 25 0xa932a2803210219882a5a28591a492a3a2939183a9434381a25182a0215093a851a850a8a94384a150a1a3814381a0818031
private theorem box17503_2_gram1030_checked : box17503_2_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1028_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1030_run (by decide +kernel)

def box17503_2_gram1028 : Tree 11 := .split 18 0x93a8a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a851a89183a941 1 8 (158043378044919) box17503_2_gram1029 box17503_2_gram1030
private theorem box17503_2_gram1028_checked : box17503_2_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1027_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1028_run box17503_2_gram1028_left_eq box17503_2_gram1028_right_eq box17503_2_gram1029_checked box17503_2_gram1030_checked

private def box17503_2_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1027_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a943a25193a851a454a1a94151a891a49183a081a941))).map Grid.toRows)
private def box17503_2_gram1031_run0 : Option (Grid 11) := box17503_2_gram1031_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1031_run0_eq : (box17503_2_gram1027_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a943a25193a851a454a1a94151a891a49183a081a941)) = box17503_2_gram1031_run0 := by decide +kernel

private def box17503_2_gram1031_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1031_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a943a25193a8))).map Grid.toRows)
private def box17503_2_gram1031_run8 : Option (Grid 11) := box17503_2_gram1031_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1031_run8_eq : (box17503_2_gram1031_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093a8a943a25193a8)) = box17503_2_gram1031_run8 := by decide +kernel

private def box17503_2_gram1031_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1031_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_2_gram1031_run16 : Option (Grid 11) := box17503_2_gram1031_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1031_run16_eq : (box17503_2_gram1031_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_2_gram1031_run16 := by decide +kernel

private theorem box17503_2_gram1031_run : box17503_2_gram1027_right.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a093a8a943a25193a851a454a1a94151a891a49183a081a941) = box17503_2_gram1031_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a093a8a943a25193a851a454a1a94151a891a49183a081a941 box17503_2_gram1031_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a093a8a943a25193a8 box17503_2_gram1031_run8_eq (box17503_2_gram1031_run16_eq))

private def box17503_2_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1031_run16 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram1031_left : Option (Grid 11) := box17503_2_gram1031_leftRows.map Grid.ofRows
private theorem box17503_2_gram1031_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1031_run16 0 0 1 8 (158043378044919) false = box17503_2_gram1031_left := by decide +kernel

private def box17503_2_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1031_run16 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram1031_right : Option (Grid 11) := box17503_2_gram1031_rightRows.map Grid.ofRows
private theorem box17503_2_gram1031_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1031_run16 0 0 1 8 (158043378044919) true = box17503_2_gram1031_right := by decide +kernel

private def box17503_2_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1031_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a28582a092a3a943a3814381a0818031))).map Grid.toRows)
private def box17503_2_gram1032_run0 : Option (Grid 11) := box17503_2_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1032_run0_eq : (box17503_2_gram1031_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a28582a092a3a943a3814381a0818031)) = box17503_2_gram1032_run0 := by decide +kernel

private def box17503_2_gram1032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1032_run0.bind (run row17503Orientation.signs 3 0x82a992a8a298))).map Grid.toRows)
private def box17503_2_gram1032_run8 : Option (Grid 11) := box17503_2_gram1032_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1032_run8_eq : (box17503_2_gram1032_run0.bind (run row17503Orientation.signs 3 0x82a992a8a298)) = box17503_2_gram1032_run8 := by decide +kernel

private theorem box17503_2_gram1032_run : box17503_2_gram1031_left.bind (run row17503Orientation.signs 11 0x82a992a8a298a28582a092a3a943a3814381a0818031) = box17503_2_gram1032_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a992a8a298a28582a092a3a943a3814381a0818031 box17503_2_gram1032_run0_eq (box17503_2_gram1032_run8_eq)

def box17503_2_gram1032 : Tree 11 := .close 11 0x82a992a8a298a28582a092a3a943a3814381a0818031
private theorem box17503_2_gram1032_checked : box17503_2_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1031_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1032_run (by decide +kernel)

private def box17503_2_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1031_right.bind (run row17503Orientation.signs 8 0x321032a921a8a29882a5a2859285a293954382a0213032a993a853a8a943a3814381a0818031))).map Grid.toRows)
private def box17503_2_gram1033_run0 : Option (Grid 11) := box17503_2_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1033_run0_eq : (box17503_2_gram1031_right.bind (run row17503Orientation.signs 8 0x321032a921a8a29882a5a2859285a293954382a0213032a993a853a8a943a3814381a0818031)) = box17503_2_gram1033_run0 := by decide +kernel

private def box17503_2_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1033_run0.bind (run row17503Orientation.signs 8 0x321032a921a8a29882a5a2859285a293954382a02130))).map Grid.toRows)
private def box17503_2_gram1033_run8 : Option (Grid 11) := box17503_2_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1033_run8_eq : (box17503_2_gram1033_run0.bind (run row17503Orientation.signs 8 0x321032a921a8a29882a5a2859285a293954382a02130)) = box17503_2_gram1033_run8 := by decide +kernel

private def box17503_2_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1033_run8.bind (run row17503Orientation.signs 3 0x321032a921a8))).map Grid.toRows)
private def box17503_2_gram1033_run16 : Option (Grid 11) := box17503_2_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1033_run16_eq : (box17503_2_gram1033_run8.bind (run row17503Orientation.signs 3 0x321032a921a8)) = box17503_2_gram1033_run16 := by decide +kernel

private theorem box17503_2_gram1033_run : box17503_2_gram1031_right.bind (run row17503Orientation.signs 19 0x321032a921a8a29882a5a2859285a293954382a0213032a993a853a8a943a3814381a0818031) = box17503_2_gram1033_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a921a8a29882a5a2859285a293954382a0213032a993a853a8a943a3814381a0818031 box17503_2_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a8a29882a5a2859285a293954382a02130 box17503_2_gram1033_run8_eq (box17503_2_gram1033_run16_eq))

def box17503_2_gram1033 : Tree 11 := .close 19 0x321032a921a8a29882a5a2859285a293954382a0213032a993a853a8a943a3814381a0818031
private theorem box17503_2_gram1033_checked : box17503_2_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1031_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1033_run (by decide +kernel)

def box17503_2_gram1031 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a093a8a943a25193a851a454a1a94151a891a49183a081a941 1 8 (158043378044919) box17503_2_gram1032 box17503_2_gram1033
private theorem box17503_2_gram1031_checked : box17503_2_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1027_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1031_run box17503_2_gram1031_left_eq box17503_2_gram1031_right_eq box17503_2_gram1032_checked box17503_2_gram1033_checked

def box17503_2_gram1027 : Tree 11 := .split 8 0x438193a884a591a451a454a19381a941 8 10 (-27658051774160) box17503_2_gram1028 box17503_2_gram1031
private theorem box17503_2_gram1027_checked : box17503_2_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1026_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1027_run box17503_2_gram1027_left_eq box17503_2_gram1027_right_eq box17503_2_gram1028_checked box17503_2_gram1031_checked

private def box17503_2_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1026_right.bind (run row17503Orientation.signs 8 0x51a487a3a94354a1a34193a851a4a9434381a94193a851a884a591a4918354a140a19381a941a341a041a031))).map Grid.toRows)
private def box17503_2_gram1034_run0 : Option (Grid 11) := box17503_2_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1034_run0_eq : (box17503_2_gram1026_right.bind (run row17503Orientation.signs 8 0x51a487a3a94354a1a34193a851a4a9434381a94193a851a884a591a4918354a140a19381a941a341a041a031)) = box17503_2_gram1034_run0 := by decide +kernel

private def box17503_2_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1034_run0.bind (run row17503Orientation.signs 8 0x51a487a3a94354a1a34193a851a4a9434381a94193a851a884a591a4))).map Grid.toRows)
private def box17503_2_gram1034_run8 : Option (Grid 11) := box17503_2_gram1034_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1034_run8_eq : (box17503_2_gram1034_run0.bind (run row17503Orientation.signs 8 0x51a487a3a94354a1a34193a851a4a9434381a94193a851a884a591a4)) = box17503_2_gram1034_run8 := by decide +kernel

private def box17503_2_gram1034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1034_run8.bind (run row17503Orientation.signs 6 0x51a487a3a94354a1a34193a8))).map Grid.toRows)
private def box17503_2_gram1034_run16 : Option (Grid 11) := box17503_2_gram1034_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1034_run16_eq : (box17503_2_gram1034_run8.bind (run row17503Orientation.signs 6 0x51a487a3a94354a1a34193a8)) = box17503_2_gram1034_run16 := by decide +kernel

private theorem box17503_2_gram1034_run : box17503_2_gram1026_right.bind (run row17503Orientation.signs 22 0x51a487a3a94354a1a34193a851a4a9434381a94193a851a884a591a4918354a140a19381a941a341a041a031) = box17503_2_gram1034_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x51a487a3a94354a1a34193a851a4a9434381a94193a851a884a591a4918354a140a19381a941a341a041a031 box17503_2_gram1034_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x51a487a3a94354a1a34193a851a4a9434381a94193a851a884a591a4 box17503_2_gram1034_run8_eq (box17503_2_gram1034_run16_eq))

private def box17503_2_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1034_run16 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram1034_left : Option (Grid 11) := box17503_2_gram1034_leftRows.map Grid.ofRows
private theorem box17503_2_gram1034_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1034_run16 0 0 8 10 (-27658051774160) false = box17503_2_gram1034_left := by decide +kernel

private def box17503_2_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1034_run16 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram1034_right : Option (Grid 11) := box17503_2_gram1034_rightRows.map Grid.ofRows
private theorem box17503_2_gram1034_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1034_run16 0 0 8 10 (-27658051774160) true = box17503_2_gram1034_right := by decide +kernel

private def box17503_2_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1034_left.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a85098928591a4905295a891a8a98592a39543504354a1a251903182a093a853a851a4a94354a1a371a25151a8718387a1))).map Grid.toRows)
private def box17503_2_gram1035_run0 : Option (Grid 11) := box17503_2_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1035_run0_eq : (box17503_2_gram1034_left.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a85098928591a4905295a891a8a98592a39543504354a1a251903182a093a853a851a4a94354a1a371a25151a8718387a1)) = box17503_2_gram1035_run0 := by decide +kernel

private def box17503_2_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1035_run0.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a85098928591a4905295a891a8a98592a39543504354a1a251903182a093a853a8))).map Grid.toRows)
private def box17503_2_gram1035_run8 : Option (Grid 11) := box17503_2_gram1035_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1035_run8_eq : (box17503_2_gram1035_run0.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a85098928591a4905295a891a8a98592a39543504354a1a251903182a093a853a8)) = box17503_2_gram1035_run8 := by decide +kernel

private def box17503_2_gram1035_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1035_run8.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a85098928591a4905295a891a8a98592a3))).map Grid.toRows)
private def box17503_2_gram1035_run16 : Option (Grid 11) := box17503_2_gram1035_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1035_run16_eq : (box17503_2_gram1035_run8.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a85098928591a4905295a891a8a98592a3)) = box17503_2_gram1035_run16 := by decide +kernel

private def box17503_2_gram1035_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1035_run16.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a8))).map Grid.toRows)
private def box17503_2_gram1035_run24 : Option (Grid 11) := box17503_2_gram1035_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1035_run24_eq : (box17503_2_gram1035_run16.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a8)) = box17503_2_gram1035_run24 := by decide +kernel

private def box17503_2_gram1035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1035_run24.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391))).map Grid.toRows)
private def box17503_2_gram1035_run32 : Option (Grid 11) := box17503_2_gram1035_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1035_run32_eq : (box17503_2_gram1035_run24.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391)) = box17503_2_gram1035_run32 := by decide +kernel

private def box17503_2_gram1035_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1035_run32.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a293a9439052a3914391a94182a0))).map Grid.toRows)
private def box17503_2_gram1035_run40 : Option (Grid 11) := box17503_2_gram1035_run40Rows.map Grid.ofRows
private theorem box17503_2_gram1035_run40_eq : (box17503_2_gram1035_run32.bind (run row17503Orientation.signs 8 0x20a8a09882a5a285a293a9439052a3914391a94182a0)) = box17503_2_gram1035_run40 := by decide +kernel

private def box17503_2_gram1035_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1035_run40.bind (run row17503Orientation.signs 3 0x20a8a09882a5))).map Grid.toRows)
private def box17503_2_gram1035_run48 : Option (Grid 11) := box17503_2_gram1035_run48Rows.map Grid.ofRows
private theorem box17503_2_gram1035_run48_eq : (box17503_2_gram1035_run40.bind (run row17503Orientation.signs 3 0x20a8a09882a5)) = box17503_2_gram1035_run48 := by decide +kernel

private theorem box17503_2_gram1035_run : box17503_2_gram1034_left.bind (run row17503Orientation.signs 51 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a85098928591a4905295a891a8a98592a39543504354a1a251903182a093a853a851a4a94354a1a371a25151a8718387a1) = box17503_2_gram1035_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a85098928591a4905295a891a8a98592a39543504354a1a251903182a093a853a851a4a94354a1a371a25151a8718387a1 box17503_2_gram1035_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a85098928591a4905295a891a8a98592a39543504354a1a251903182a093a853a8 box17503_2_gram1035_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a85098928591a4905295a891a8a98592a3 box17503_2_gram1035_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a8 box17503_2_gram1035_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391 box17503_2_gram1035_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x20a8a09882a5a285a293a9439052a3914391a94182a0 box17503_2_gram1035_run40_eq (box17503_2_gram1035_run48_eq))))))

def box17503_2_gram1035 : Tree 11 := .close 51 0x20a8a09882a5a285a293a9439052a3914391a94182a0913095a893a8a09891a492a3a293a391a251a9419031215091309052903150a85098928591a4905295a891a8a98592a39543504354a1a251903182a093a853a851a4a94354a1a371a25151a8718387a1
private theorem box17503_2_gram1035_checked : box17503_2_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1034_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1035_run (by decide +kernel)

private def box17503_2_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1034_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a1903193a853a851a884a1))).map Grid.toRows)
private def box17503_2_gram1036_run0 : Option (Grid 11) := box17503_2_gram1036_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1036_run0_eq : (box17503_2_gram1034_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a1903193a853a851a884a1)) = box17503_2_gram1036_run0 := by decide +kernel

private def box17503_2_gram1036_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1036_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_2_gram1036_run8 : Option (Grid 11) := box17503_2_gram1036_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1036_run8_eq : (box17503_2_gram1036_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_2_gram1036_run8 := by decide +kernel

private theorem box17503_2_gram1036_run : box17503_2_gram1034_right.bind (run row17503Orientation.signs 9 0x51a454a151a454a1903193a853a851a884a1) = box17503_2_gram1036_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a454a151a454a1903193a853a851a884a1 box17503_2_gram1036_run0_eq (box17503_2_gram1036_run8_eq)

private def box17503_2_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1036_run8 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram1036_left : Option (Grid 11) := box17503_2_gram1036_leftRows.map Grid.ofRows
private theorem box17503_2_gram1036_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1036_run8 0 0 1 8 (158043378044919) false = box17503_2_gram1036_left := by decide +kernel

private def box17503_2_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1036_run8 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram1036_right : Option (Grid 11) := box17503_2_gram1036_rightRows.map Grid.ofRows
private theorem box17503_2_gram1036_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1036_run8 0 0 1 8 (158043378044919) true = box17503_2_gram1036_right := by decide +kernel

private def box17503_2_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1036_left.bind (run row17503Orientation.signs 8 0x80949052408192312130321095a850a821a591a495a3a293a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_2_gram1037_run0 : Option (Grid 11) := box17503_2_gram1037_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1037_run0_eq : (box17503_2_gram1036_left.bind (run row17503Orientation.signs 8 0x80949052408192312130321095a850a821a591a495a3a293a94384a1a3814381a08150818031)) = box17503_2_gram1037_run0 := by decide +kernel

private def box17503_2_gram1037_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1037_run0.bind (run row17503Orientation.signs 8 0x80949052408192312130321095a850a821a591a495a3))).map Grid.toRows)
private def box17503_2_gram1037_run8 : Option (Grid 11) := box17503_2_gram1037_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1037_run8_eq : (box17503_2_gram1037_run0.bind (run row17503Orientation.signs 8 0x80949052408192312130321095a850a821a591a495a3)) = box17503_2_gram1037_run8 := by decide +kernel

private def box17503_2_gram1037_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1037_run8.bind (run row17503Orientation.signs 3 0x809490524081))).map Grid.toRows)
private def box17503_2_gram1037_run16 : Option (Grid 11) := box17503_2_gram1037_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1037_run16_eq : (box17503_2_gram1037_run8.bind (run row17503Orientation.signs 3 0x809490524081)) = box17503_2_gram1037_run16 := by decide +kernel

private theorem box17503_2_gram1037_run : box17503_2_gram1036_left.bind (run row17503Orientation.signs 19 0x80949052408192312130321095a850a821a591a495a3a293a94384a1a3814381a08150818031) = box17503_2_gram1037_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x80949052408192312130321095a850a821a591a495a3a293a94384a1a3814381a08150818031 box17503_2_gram1037_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x80949052408192312130321095a850a821a591a495a3 box17503_2_gram1037_run8_eq (box17503_2_gram1037_run16_eq))

def box17503_2_gram1037 : Tree 11 := .close 19 0x80949052408192312130321095a850a821a591a495a3a293a94384a1a3814381a08150818031
private theorem box17503_2_gram1037_checked : box17503_2_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1036_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1037_run (by decide +kernel)

private def box17503_2_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1036_right.bind (run row17503Orientation.signs 8 0xa932a2512130321093a851a821a5a293a943a3814381))).map Grid.toRows)
private def box17503_2_gram1038_run0 : Option (Grid 11) := box17503_2_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1038_run0_eq : (box17503_2_gram1036_right.bind (run row17503Orientation.signs 8 0xa932a2512130321093a851a821a5a293a943a3814381)) = box17503_2_gram1038_run0 := by decide +kernel

private def box17503_2_gram1038_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1038_run0.bind (run row17503Orientation.signs 3 0xa932a2512130))).map Grid.toRows)
private def box17503_2_gram1038_run8 : Option (Grid 11) := box17503_2_gram1038_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1038_run8_eq : (box17503_2_gram1038_run0.bind (run row17503Orientation.signs 3 0xa932a2512130)) = box17503_2_gram1038_run8 := by decide +kernel

private theorem box17503_2_gram1038_run : box17503_2_gram1036_right.bind (run row17503Orientation.signs 11 0xa932a2512130321093a851a821a5a293a943a3814381) = box17503_2_gram1038_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa932a2512130321093a851a821a5a293a943a3814381 box17503_2_gram1038_run0_eq (box17503_2_gram1038_run8_eq)

def box17503_2_gram1038 : Tree 11 := .close 11 0xa932a2512130321093a851a821a5a293a943a3814381
private theorem box17503_2_gram1038_checked : box17503_2_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1036_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1038_run (by decide +kernel)

def box17503_2_gram1036 : Tree 11 := .split 9 0x51a454a151a454a1903193a853a851a884a1 1 8 (158043378044919) box17503_2_gram1037 box17503_2_gram1038
private theorem box17503_2_gram1036_checked : box17503_2_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1034_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1036_run box17503_2_gram1036_left_eq box17503_2_gram1036_right_eq box17503_2_gram1037_checked box17503_2_gram1038_checked

def box17503_2_gram1034 : Tree 11 := .split 22 0x51a487a3a94354a1a34193a851a4a9434381a94193a851a884a591a4918354a140a19381a941a341a041a031 8 10 (-27658051774160) box17503_2_gram1035 box17503_2_gram1036
private theorem box17503_2_gram1034_checked : box17503_2_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1026_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1034_run box17503_2_gram1034_left_eq box17503_2_gram1034_right_eq box17503_2_gram1035_checked box17503_2_gram1036_checked

def box17503_2_gram1026 : Tree 11 := .split 17 0x91a4918393814381a94184a551a4918354a1938151a4918354a191a451a451a88031 1 10 (182595846254938) box17503_2_gram1027 box17503_2_gram1034
private theorem box17503_2_gram1026_checked : box17503_2_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1025_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1026_run box17503_2_gram1026_left_eq box17503_2_gram1026_right_eq box17503_2_gram1027_checked box17503_2_gram1034_checked

private def box17503_2_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1025_right.bind (run row17503Orientation.signs 7 0x51a454a151a4938151a891838031))).map Grid.toRows)
private def box17503_2_gram1039_run0 : Option (Grid 11) := box17503_2_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1039_run0_eq : (box17503_2_gram1025_right.bind (run row17503Orientation.signs 7 0x51a454a151a4938151a891838031)) = box17503_2_gram1039_run0 := by decide +kernel

private theorem box17503_2_gram1039_run : box17503_2_gram1025_right.bind (run row17503Orientation.signs 7 0x51a454a151a4938151a891838031) = box17503_2_gram1039_run0 :=
  box17503_2_gram1039_run0_eq

private def box17503_2_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1039_run0 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram1039_left : Option (Grid 11) := box17503_2_gram1039_leftRows.map Grid.ofRows
private theorem box17503_2_gram1039_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1039_run0 0 0 1 10 (182595846254938) false = box17503_2_gram1039_left := by decide +kernel

private def box17503_2_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1039_run0 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram1039_right : Option (Grid 11) := box17503_2_gram1039_rightRows.map Grid.ofRows
private theorem box17503_2_gram1039_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1039_run0 0 0 1 10 (182595846254938) true = box17503_2_gram1039_right := by decide +kernel

private def box17503_2_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1039_left.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a4a9419183954354a193a891a451a454a15081a94191a451a4918393a854a14381a94153a851a884a591a451a4918354a1a371a941))).map Grid.toRows)
private def box17503_2_gram1040_run0 : Option (Grid 11) := box17503_2_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1040_run0_eq : (box17503_2_gram1039_left.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a4a9419183954354a193a891a451a454a15081a94191a451a4918393a854a14381a94153a851a884a591a451a4918354a1a371a941)) = box17503_2_gram1040_run0 := by decide +kernel

private def box17503_2_gram1040_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1040_run0.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a4a9419183954354a193a891a451a454a15081a94191a451a4918393a854a14381a94153a8))).map Grid.toRows)
private def box17503_2_gram1040_run8 : Option (Grid 11) := box17503_2_gram1040_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1040_run8_eq : (box17503_2_gram1040_run0.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a4a9419183954354a193a891a451a454a15081a94191a451a4918393a854a14381a94153a8)) = box17503_2_gram1040_run8 := by decide +kernel

private def box17503_2_gram1040_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1040_run8.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a4a9419183954354a193a891a451a454a15081a941))).map Grid.toRows)
private def box17503_2_gram1040_run16 : Option (Grid 11) := box17503_2_gram1040_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1040_run16_eq : (box17503_2_gram1040_run8.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a4a9419183954354a193a891a451a454a15081a941)) = box17503_2_gram1040_run16 := by decide +kernel

private def box17503_2_gram1040_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1040_run16.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a4a9419183))).map Grid.toRows)
private def box17503_2_gram1040_run24 : Option (Grid 11) := box17503_2_gram1040_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1040_run24_eq : (box17503_2_gram1040_run16.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a4a9419183)) = box17503_2_gram1040_run24 := by decide +kernel

private def box17503_2_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1040_run24.bind (run row17503Orientation.signs 3 0x91a49183a941))).map Grid.toRows)
private def box17503_2_gram1040_run32 : Option (Grid 11) := box17503_2_gram1040_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1040_run32_eq : (box17503_2_gram1040_run24.bind (run row17503Orientation.signs 3 0x91a49183a941)) = box17503_2_gram1040_run32 := by decide +kernel

private theorem box17503_2_gram1040_run : box17503_2_gram1039_left.bind (run row17503Orientation.signs 35 0x91a49183a94193a891a49183a94193a891a4a9419183954354a193a891a451a454a15081a94191a451a4918393a854a14381a94153a851a884a591a451a4918354a1a371a941) = box17503_2_gram1040_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x91a49183a94193a891a49183a94193a891a4a9419183954354a193a891a451a454a15081a94191a451a4918393a854a14381a94153a851a884a591a451a4918354a1a371a941 box17503_2_gram1040_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x91a49183a94193a891a49183a94193a891a4a9419183954354a193a891a451a454a15081a94191a451a4918393a854a14381a94153a8 box17503_2_gram1040_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x91a49183a94193a891a49183a94193a891a4a9419183954354a193a891a451a454a15081a941 box17503_2_gram1040_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x91a49183a94193a891a49183a94193a891a4a9419183 box17503_2_gram1040_run24_eq (box17503_2_gram1040_run32_eq))))

private def box17503_2_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1040_run32 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram1040_left : Option (Grid 11) := box17503_2_gram1040_leftRows.map Grid.ofRows
private theorem box17503_2_gram1040_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1040_run32 0 0 8 10 (-27658051774160) false = box17503_2_gram1040_left := by decide +kernel

private def box17503_2_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1040_run32 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram1040_right : Option (Grid 11) := box17503_2_gram1040_rightRows.map Grid.ofRows
private theorem box17503_2_gram1040_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1040_run32 0 0 8 10 (-27658051774160) true = box17503_2_gram1040_right := by decide +kernel

private def box17503_2_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1040_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903191302130321095a893a832a882a58295a98591a451a492a3a293905254a192a1a251a94190312150a31095a893a891a851a850a8a98591a4a081a941))).map Grid.toRows)
private def box17503_2_gram1041_run0 : Option (Grid 11) := box17503_2_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1041_run0_eq : (box17503_2_gram1040_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903191302130321095a893a832a882a58295a98591a451a492a3a293905254a192a1a251a94190312150a31095a893a891a851a850a8a98591a4a081a941)) = box17503_2_gram1041_run0 := by decide +kernel

private def box17503_2_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1041_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903191302130321095a893a832a882a58295a98591a451a492a3a293905254a192a1a251a94190312150a31095a8))).map Grid.toRows)
private def box17503_2_gram1041_run8 : Option (Grid 11) := box17503_2_gram1041_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1041_run8_eq : (box17503_2_gram1041_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903191302130321095a893a832a882a58295a98591a451a492a3a293905254a192a1a251a94190312150a31095a8)) = box17503_2_gram1041_run8 := by decide +kernel

private def box17503_2_gram1041_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1041_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903191302130321095a893a832a882a58295a98591a451a492a3a2939052))).map Grid.toRows)
private def box17503_2_gram1041_run16 : Option (Grid 11) := box17503_2_gram1041_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1041_run16_eq : (box17503_2_gram1041_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903191302130321095a893a832a882a58295a98591a451a492a3a2939052)) = box17503_2_gram1041_run16 := by decide +kernel

private def box17503_2_gram1041_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1041_run16.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903191302130321095a893a832a8))).map Grid.toRows)
private def box17503_2_gram1041_run24 : Option (Grid 11) := box17503_2_gram1041_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1041_run24_eq : (box17503_2_gram1041_run16.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a941903191302130321095a893a832a8)) = box17503_2_gram1041_run24 := by decide +kernel

private def box17503_2_gram1041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1041_run24.bind (run row17503Orientation.signs 6 0x931093a891a4905292a1a251))).map Grid.toRows)
private def box17503_2_gram1041_run32 : Option (Grid 11) := box17503_2_gram1041_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1041_run32_eq : (box17503_2_gram1041_run24.bind (run row17503Orientation.signs 6 0x931093a891a4905292a1a251)) = box17503_2_gram1041_run32 := by decide +kernel

private theorem box17503_2_gram1041_run : box17503_2_gram1040_left.bind (run row17503Orientation.signs 38 0x931093a891a4905292a1a251a941903191302130321095a893a832a882a58295a98591a451a492a3a293905254a192a1a251a94190312150a31095a893a891a851a850a8a98591a4a081a941) = box17503_2_gram1041_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x931093a891a4905292a1a251a941903191302130321095a893a832a882a58295a98591a451a492a3a293905254a192a1a251a94190312150a31095a893a891a851a850a8a98591a4a081a941 box17503_2_gram1041_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x931093a891a4905292a1a251a941903191302130321095a893a832a882a58295a98591a451a492a3a293905254a192a1a251a94190312150a31095a8 box17503_2_gram1041_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x931093a891a4905292a1a251a941903191302130321095a893a832a882a58295a98591a451a492a3a2939052 box17503_2_gram1041_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x931093a891a4905292a1a251a941903191302130321095a893a832a8 box17503_2_gram1041_run24_eq (box17503_2_gram1041_run32_eq))))

def box17503_2_gram1041 : Tree 11 := .close 38 0x931093a891a4905292a1a251a941903191302130321095a893a832a882a58295a98591a451a492a3a293905254a192a1a251a94190312150a31095a893a891a851a850a8a98591a4a081a941
private theorem box17503_2_gram1041_checked : box17503_2_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1040_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1041_run (by decide +kernel)

private def box17503_2_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1040_right.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a9412140913051a440939052508142519031503195a893a8928591a454a1a941954182a551a4918354a140a1a25193a853a851a8))).map Grid.toRows)
private def box17503_2_gram1042_run0 : Option (Grid 11) := box17503_2_gram1042_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1042_run0_eq : (box17503_2_gram1040_right.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a9412140913051a440939052508142519031503195a893a8928591a454a1a941954182a551a4918354a140a1a25193a853a851a8)) = box17503_2_gram1042_run0 := by decide +kernel

private def box17503_2_gram1042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1042_run0.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a9412140913051a440939052508142519031503195a893a8928591a454a1a941954182a5))).map Grid.toRows)
private def box17503_2_gram1042_run8 : Option (Grid 11) := box17503_2_gram1042_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1042_run8_eq : (box17503_2_gram1042_run0.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a9412140913051a440939052508142519031503195a893a8928591a454a1a941954182a5)) = box17503_2_gram1042_run8 := by decide +kernel

private def box17503_2_gram1042_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1042_run8.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a9412140913051a4409390525081425190315031))).map Grid.toRows)
private def box17503_2_gram1042_run16 : Option (Grid 11) := box17503_2_gram1042_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1042_run16_eq : (box17503_2_gram1042_run8.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a9412140913051a4409390525081425190315031)) = box17503_2_gram1042_run16 := by decide +kernel

private def box17503_2_gram1042_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1042_run16.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a9412140))).map Grid.toRows)
private def box17503_2_gram1042_run24 : Option (Grid 11) := box17503_2_gram1042_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1042_run24_eq : (box17503_2_gram1042_run16.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a9412140)) = box17503_2_gram1042_run24 := by decide +kernel

private def box17503_2_gram1042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1042_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_2_gram1042_run32 : Option (Grid 11) := box17503_2_gram1042_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1042_run32_eq : (box17503_2_gram1042_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_2_gram1042_run32 := by decide +kernel

private theorem box17503_2_gram1042_run : box17503_2_gram1040_right.bind (run row17503Orientation.signs 33 0x321032a993a821a5a293a391a251a9412140913051a440939052508142519031503195a893a8928591a454a1a941954182a551a4918354a140a1a25193a853a851a8) = box17503_2_gram1042_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321032a993a821a5a293a391a251a9412140913051a440939052508142519031503195a893a8928591a454a1a941954182a551a4918354a140a1a25193a853a851a8 box17503_2_gram1042_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a993a821a5a293a391a251a9412140913051a440939052508142519031503195a893a8928591a454a1a941954182a5 box17503_2_gram1042_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a993a821a5a293a391a251a9412140913051a4409390525081425190315031 box17503_2_gram1042_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a993a821a5a293a391a251a9412140 box17503_2_gram1042_run24_eq (box17503_2_gram1042_run32_eq))))

def box17503_2_gram1042 : Tree 11 := .close 33 0x321032a993a821a5a293a391a251a9412140913051a440939052508142519031503195a893a8928591a454a1a941954182a551a4918354a140a1a25193a853a851a8
private theorem box17503_2_gram1042_checked : box17503_2_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1040_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1042_run (by decide +kernel)

def box17503_2_gram1040 : Tree 11 := .split 35 0x91a49183a94193a891a49183a94193a891a4a9419183954354a193a891a451a454a15081a94191a451a4918393a854a14381a94153a851a884a591a451a4918354a1a371a941 8 10 (-27658051774160) box17503_2_gram1041 box17503_2_gram1042
private theorem box17503_2_gram1040_checked : box17503_2_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1039_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1040_run box17503_2_gram1040_left_eq box17503_2_gram1040_right_eq box17503_2_gram1041_checked box17503_2_gram1042_checked

private def box17503_2_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1039_right.bind (run row17503Orientation.signs 5 0x108551a454a151a851a4))).map Grid.toRows)
private def box17503_2_gram1043_run0 : Option (Grid 11) := box17503_2_gram1043_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1043_run0_eq : (box17503_2_gram1039_right.bind (run row17503Orientation.signs 5 0x108551a454a151a851a4)) = box17503_2_gram1043_run0 := by decide +kernel

private theorem box17503_2_gram1043_run : box17503_2_gram1039_right.bind (run row17503Orientation.signs 5 0x108551a454a151a851a4) = box17503_2_gram1043_run0 :=
  box17503_2_gram1043_run0_eq

def box17503_2_gram1043 : Tree 11 := .close 5 0x108551a454a151a851a4
private theorem box17503_2_gram1043_checked : box17503_2_gram1043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1039_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1043_run (by decide +kernel)

def box17503_2_gram1039 : Tree 11 := .split 7 0x51a454a151a4938151a891838031 1 10 (182595846254938) box17503_2_gram1040 box17503_2_gram1043
private theorem box17503_2_gram1039_checked : box17503_2_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1025_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1039_run box17503_2_gram1039_left_eq box17503_2_gram1039_right_eq box17503_2_gram1040_checked box17503_2_gram1043_checked

def box17503_2_gram1025 : Tree 11 := .split 0 0x0 1 8 (170531361739392) box17503_2_gram1026 box17503_2_gram1039
private theorem box17503_2_gram1025_checked : box17503_2_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1024_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1025_run box17503_2_gram1025_left_eq box17503_2_gram1025_right_eq box17503_2_gram1026_checked box17503_2_gram1039_checked

private def box17503_2_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1024_right.bind (run row17503Orientation.signs 8 0x84a554a151a454a151a453a851a891a4))).map Grid.toRows)
private def box17503_2_gram1044_run0 : Option (Grid 11) := box17503_2_gram1044_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1044_run0_eq : (box17503_2_gram1024_right.bind (run row17503Orientation.signs 8 0x84a554a151a454a151a453a851a891a4)) = box17503_2_gram1044_run0 := by decide +kernel

private theorem box17503_2_gram1044_run : box17503_2_gram1024_right.bind (run row17503Orientation.signs 8 0x84a554a151a454a151a453a851a891a4) = box17503_2_gram1044_run0 :=
  box17503_2_gram1044_run0_eq

private def box17503_2_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1044_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram1044_left : Option (Grid 11) := box17503_2_gram1044_leftRows.map Grid.ofRows
private theorem box17503_2_gram1044_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1044_run0 0 0 1 8 (170531361739392) false = box17503_2_gram1044_left := by decide +kernel

private def box17503_2_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1044_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram1044_right : Option (Grid 11) := box17503_2_gram1044_rightRows.map Grid.ofRows
private theorem box17503_2_gram1044_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1044_run0 0 0 1 8 (170531361739392) true = box17503_2_gram1044_right := by decide +kernel

private def box17503_2_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1044_left.bind (run row17503Orientation.signs 8 0xa941903191a4a941918393a8a94191a4a94191a4a94191a4a94191a491839381a9419183938143818031))).map Grid.toRows)
private def box17503_2_gram1045_run0 : Option (Grid 11) := box17503_2_gram1045_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1045_run0_eq : (box17503_2_gram1044_left.bind (run row17503Orientation.signs 8 0xa941903191a4a941918393a8a94191a4a94191a4a94191a4a94191a491839381a9419183938143818031)) = box17503_2_gram1045_run0 := by decide +kernel

private def box17503_2_gram1045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1045_run0.bind (run row17503Orientation.signs 8 0xa941903191a4a941918393a8a94191a4a94191a4a94191a4a941))).map Grid.toRows)
private def box17503_2_gram1045_run8 : Option (Grid 11) := box17503_2_gram1045_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1045_run8_eq : (box17503_2_gram1045_run0.bind (run row17503Orientation.signs 8 0xa941903191a4a941918393a8a94191a4a94191a4a94191a4a941)) = box17503_2_gram1045_run8 := by decide +kernel

private def box17503_2_gram1045_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1045_run8.bind (run row17503Orientation.signs 5 0xa941903191a4a9419183))).map Grid.toRows)
private def box17503_2_gram1045_run16 : Option (Grid 11) := box17503_2_gram1045_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1045_run16_eq : (box17503_2_gram1045_run8.bind (run row17503Orientation.signs 5 0xa941903191a4a9419183)) = box17503_2_gram1045_run16 := by decide +kernel

private theorem box17503_2_gram1045_run : box17503_2_gram1044_left.bind (run row17503Orientation.signs 21 0xa941903191a4a941918393a8a94191a4a94191a4a94191a4a94191a491839381a9419183938143818031) = box17503_2_gram1045_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa941903191a4a941918393a8a94191a4a94191a4a94191a4a94191a491839381a9419183938143818031 box17503_2_gram1045_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa941903191a4a941918393a8a94191a4a94191a4a94191a4a941 box17503_2_gram1045_run8_eq (box17503_2_gram1045_run16_eq))

private def box17503_2_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1045_run16 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram1045_left : Option (Grid 11) := box17503_2_gram1045_leftRows.map Grid.ofRows
private theorem box17503_2_gram1045_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1045_run16 0 0 1 10 (182595846254938) false = box17503_2_gram1045_left := by decide +kernel

private def box17503_2_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1045_run16 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram1045_right : Option (Grid 11) := box17503_2_gram1045_rightRows.map Grid.ofRows
private theorem box17503_2_gram1045_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1045_run16 0 0 1 10 (182595846254938) true = box17503_2_gram1045_right := by decide +kernel

private def box17503_2_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1045_left.bind (run row17503Orientation.signs 8 0x82a0a943a251a31093a851a851a454a1a081))).map Grid.toRows)
private def box17503_2_gram1046_run0 : Option (Grid 11) := box17503_2_gram1046_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1046_run0_eq : (box17503_2_gram1045_left.bind (run row17503Orientation.signs 8 0x82a0a943a251a31093a851a851a454a1a081)) = box17503_2_gram1046_run0 := by decide +kernel

private def box17503_2_gram1046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1046_run0.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_2_gram1046_run8 : Option (Grid 11) := box17503_2_gram1046_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1046_run8_eq : (box17503_2_gram1046_run0.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_2_gram1046_run8 := by decide +kernel

private theorem box17503_2_gram1046_run : box17503_2_gram1045_left.bind (run row17503Orientation.signs 9 0x82a0a943a251a31093a851a851a454a1a081) = box17503_2_gram1046_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x82a0a943a251a31093a851a851a454a1a081 box17503_2_gram1046_run0_eq (box17503_2_gram1046_run8_eq)

private def box17503_2_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1046_run8 0 0 8 10 (-1835086027363) false).map Grid.toRows)
private def box17503_2_gram1046_left : Option (Grid 11) := box17503_2_gram1046_leftRows.map Grid.ofRows
private theorem box17503_2_gram1046_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1046_run8 0 0 8 10 (-1835086027363) false = box17503_2_gram1046_left := by decide +kernel

private def box17503_2_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1046_run8 0 0 8 10 (-1835086027363) true).map Grid.toRows)
private def box17503_2_gram1046_right : Option (Grid 11) := box17503_2_gram1046_rightRows.map Grid.ofRows
private theorem box17503_2_gram1046_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1046_run8 0 0 8 10 (-1835086027363) true = box17503_2_gram1046_right := by decide +kernel

private def box17503_2_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1046_left.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a2859285954354a182a0a28551a454a182a093a853a851a8a285))).map Grid.toRows)
private def box17503_2_gram1047_run0 : Option (Grid 11) := box17503_2_gram1047_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1047_run0_eq : (box17503_2_gram1046_left.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a2859285954354a182a0a28551a454a182a093a853a851a8a285)) = box17503_2_gram1047_run0 := by decide +kernel

private def box17503_2_gram1047_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1047_run0.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a2859285954354a182a0))).map Grid.toRows)
private def box17503_2_gram1047_run8 : Option (Grid 11) := box17503_2_gram1047_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1047_run8_eq : (box17503_2_gram1047_run0.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a2859285954354a182a0)) = box17503_2_gram1047_run8 := by decide +kernel

private def box17503_2_gram1047_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1047_run8.bind (run row17503Orientation.signs 2 0x92a8a285))).map Grid.toRows)
private def box17503_2_gram1047_run16 : Option (Grid 11) := box17503_2_gram1047_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1047_run16_eq : (box17503_2_gram1047_run8.bind (run row17503Orientation.signs 2 0x92a8a285)) = box17503_2_gram1047_run16 := by decide +kernel

private theorem box17503_2_gram1047_run : box17503_2_gram1046_left.bind (run row17503Orientation.signs 18 0x92a8a28582a0a28582a0a2859285954354a182a0a28551a454a182a093a853a851a8a285) = box17503_2_gram1047_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x92a8a28582a0a28582a0a2859285954354a182a0a28551a454a182a093a853a851a8a285 box17503_2_gram1047_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x92a8a28582a0a28582a0a2859285954354a182a0 box17503_2_gram1047_run8_eq (box17503_2_gram1047_run16_eq))

private def box17503_2_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1047_run16 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram1047_left : Option (Grid 11) := box17503_2_gram1047_leftRows.map Grid.ofRows
private theorem box17503_2_gram1047_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1047_run16 0 0 1 8 (158043378044919) false = box17503_2_gram1047_left := by decide +kernel

private def box17503_2_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1047_run16 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram1047_right : Option (Grid 11) := box17503_2_gram1047_rightRows.map Grid.ofRows
private theorem box17503_2_gram1047_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1047_run16 0 0 1 8 (158043378044919) true = box17503_2_gram1047_right := by decide +kernel

private def box17503_2_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1047_left.bind (run row17503Orientation.signs 8 0x932132a0a290213032a993a892a891a890a8a9439052a3814381a08150818031))).map Grid.toRows)
private def box17503_2_gram1048_run0 : Option (Grid 11) := box17503_2_gram1048_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1048_run0_eq : (box17503_2_gram1047_left.bind (run row17503Orientation.signs 8 0x932132a0a290213032a993a892a891a890a8a9439052a3814381a08150818031)) = box17503_2_gram1048_run0 := by decide +kernel

private def box17503_2_gram1048_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1048_run0.bind (run row17503Orientation.signs 8 0x932132a0a290213032a993a892a891a8))).map Grid.toRows)
private def box17503_2_gram1048_run8 : Option (Grid 11) := box17503_2_gram1048_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1048_run8_eq : (box17503_2_gram1048_run0.bind (run row17503Orientation.signs 8 0x932132a0a290213032a993a892a891a8)) = box17503_2_gram1048_run8 := by decide +kernel

private theorem box17503_2_gram1048_run : box17503_2_gram1047_left.bind (run row17503Orientation.signs 16 0x932132a0a290213032a993a892a891a890a8a9439052a3814381a08150818031) = box17503_2_gram1048_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x932132a0a290213032a993a892a891a890a8a9439052a3814381a08150818031 box17503_2_gram1048_run0_eq (box17503_2_gram1048_run8_eq)

def box17503_2_gram1048 : Tree 11 := .close 16 0x932132a0a290213032a993a892a891a890a8a9439052a3814381a08150818031
private theorem box17503_2_gram1048_checked : box17503_2_gram1048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1047_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1048_run (by decide +kernel)

private def box17503_2_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1047_right.bind (run row17503Orientation.signs 8 0x93213290213032a993a891a890a8a9439052a381438150818031))).map Grid.toRows)
private def box17503_2_gram1049_run0 : Option (Grid 11) := box17503_2_gram1049_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1049_run0_eq : (box17503_2_gram1047_right.bind (run row17503Orientation.signs 8 0x93213290213032a993a891a890a8a9439052a381438150818031)) = box17503_2_gram1049_run0 := by decide +kernel

private def box17503_2_gram1049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1049_run0.bind (run row17503Orientation.signs 5 0x93213290213032a993a8))).map Grid.toRows)
private def box17503_2_gram1049_run8 : Option (Grid 11) := box17503_2_gram1049_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1049_run8_eq : (box17503_2_gram1049_run0.bind (run row17503Orientation.signs 5 0x93213290213032a993a8)) = box17503_2_gram1049_run8 := by decide +kernel

private theorem box17503_2_gram1049_run : box17503_2_gram1047_right.bind (run row17503Orientation.signs 13 0x93213290213032a993a891a890a8a9439052a381438150818031) = box17503_2_gram1049_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93213290213032a993a891a890a8a9439052a381438150818031 box17503_2_gram1049_run0_eq (box17503_2_gram1049_run8_eq)

def box17503_2_gram1049 : Tree 11 := .close 13 0x93213290213032a993a891a890a8a9439052a381438150818031
private theorem box17503_2_gram1049_checked : box17503_2_gram1049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1047_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1049_run (by decide +kernel)

def box17503_2_gram1047 : Tree 11 := .split 18 0x92a8a28582a0a28582a0a2859285954354a182a0a28551a454a182a093a853a851a8a285 1 8 (158043378044919) box17503_2_gram1048 box17503_2_gram1049
private theorem box17503_2_gram1047_checked : box17503_2_gram1047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1046_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1047_run box17503_2_gram1047_left_eq box17503_2_gram1047_right_eq box17503_2_gram1048_checked box17503_2_gram1049_checked

private def box17503_2_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1046_right.bind (run row17503Orientation.signs 8 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a25121309285328551a454a1954182a051a4918354a1a25151a4a94354a1a38095a893a853a851a850a8a285918484a1a081))).map Grid.toRows)
private def box17503_2_gram1050_run0 : Option (Grid 11) := box17503_2_gram1050_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1050_run0_eq : (box17503_2_gram1046_right.bind (run row17503Orientation.signs 8 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a25121309285328551a454a1954182a051a4918354a1a25151a4a94354a1a38095a893a853a851a850a8a285918484a1a081)) = box17503_2_gram1050_run0 := by decide +kernel

private def box17503_2_gram1050_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1050_run0.bind (run row17503Orientation.signs 8 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a25121309285328551a454a1954182a051a4918354a1a25151a4a94354a1a38095a8))).map Grid.toRows)
private def box17503_2_gram1050_run8 : Option (Grid 11) := box17503_2_gram1050_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1050_run8_eq : (box17503_2_gram1050_run0.bind (run row17503Orientation.signs 8 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a25121309285328551a454a1954182a051a4918354a1a25151a4a94354a1a38095a8)) = box17503_2_gram1050_run8 := by decide +kernel

private def box17503_2_gram1050_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1050_run8.bind (run row17503Orientation.signs 8 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a25121309285328551a454a1954182a051a4))).map Grid.toRows)
private def box17503_2_gram1050_run16 : Option (Grid 11) := box17503_2_gram1050_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1050_run16_eq : (box17503_2_gram1050_run8.bind (run row17503Orientation.signs 8 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a25121309285328551a454a1954182a051a4)) = box17503_2_gram1050_run16 := by decide +kernel

private def box17503_2_gram1050_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1050_run16.bind (run row17503Orientation.signs 8 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a251))).map Grid.toRows)
private def box17503_2_gram1050_run24 : Option (Grid 11) := box17503_2_gram1050_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1050_run24_eq : (box17503_2_gram1050_run16.bind (run row17503Orientation.signs 8 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a251)) = box17503_2_gram1050_run24 := by decide +kernel

private def box17503_2_gram1050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1050_run24.bind (run row17503Orientation.signs 8 0x92a8a2512130328582a0a25121303285))).map Grid.toRows)
private def box17503_2_gram1050_run32 : Option (Grid 11) := box17503_2_gram1050_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1050_run32_eq : (box17503_2_gram1050_run24.bind (run row17503Orientation.signs 8 0x92a8a2512130328582a0a25121303285)) = box17503_2_gram1050_run32 := by decide +kernel

private theorem box17503_2_gram1050_run : box17503_2_gram1046_right.bind (run row17503Orientation.signs 40 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a25121309285328551a454a1954182a051a4918354a1a25151a4a94354a1a38095a893a853a851a850a8a285918484a1a081) = box17503_2_gram1050_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a25121309285328551a454a1954182a051a4918354a1a25151a4a94354a1a38095a893a853a851a850a8a285918484a1a081 box17503_2_gram1050_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a25121309285328551a454a1954182a051a4918354a1a25151a4a94354a1a38095a8 box17503_2_gram1050_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a25121309285328551a454a1954182a051a4 box17503_2_gram1050_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a251 box17503_2_gram1050_run24_eq (box17503_2_gram1050_run32_eq))))

private def box17503_2_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1050_run32 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram1050_left : Option (Grid 11) := box17503_2_gram1050_leftRows.map Grid.ofRows
private theorem box17503_2_gram1050_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1050_run32 0 0 1 8 (158043378044919) false = box17503_2_gram1050_left := by decide +kernel

private def box17503_2_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1050_run32 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram1050_right : Option (Grid 11) := box17503_2_gram1050_rightRows.map Grid.ofRows
private theorem box17503_2_gram1050_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1050_run32 0 0 1 8 (158043378044919) true = box17503_2_gram1050_right := by decide +kernel

private def box17503_2_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1050_left.bind (run row17503Orientation.signs 8 0x9052958192a090a8a9849184a943905284a14381a08150818031))).map Grid.toRows)
private def box17503_2_gram1051_run0 : Option (Grid 11) := box17503_2_gram1051_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1051_run0_eq : (box17503_2_gram1050_left.bind (run row17503Orientation.signs 8 0x9052958192a090a8a9849184a943905284a14381a08150818031)) = box17503_2_gram1051_run0 := by decide +kernel

private def box17503_2_gram1051_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1051_run0.bind (run row17503Orientation.signs 5 0x9052958192a090a8a984))).map Grid.toRows)
private def box17503_2_gram1051_run8 : Option (Grid 11) := box17503_2_gram1051_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1051_run8_eq : (box17503_2_gram1051_run0.bind (run row17503Orientation.signs 5 0x9052958192a090a8a984)) = box17503_2_gram1051_run8 := by decide +kernel

private theorem box17503_2_gram1051_run : box17503_2_gram1050_left.bind (run row17503Orientation.signs 13 0x9052958192a090a8a9849184a943905284a14381a08150818031) = box17503_2_gram1051_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9052958192a090a8a9849184a943905284a14381a08150818031 box17503_2_gram1051_run0_eq (box17503_2_gram1051_run8_eq)

def box17503_2_gram1051 : Tree 11 := .close 13 0x9052958192a090a8a9849184a943905284a14381a08150818031
private theorem box17503_2_gram1051_checked : box17503_2_gram1051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1050_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1051_run (by decide +kernel)

private def box17503_2_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1050_right.bind (run row17503Orientation.signs 8 0x84104098905284a140a19581a08150818031))).map Grid.toRows)
private def box17503_2_gram1052_run0 : Option (Grid 11) := box17503_2_gram1052_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1052_run0_eq : (box17503_2_gram1050_right.bind (run row17503Orientation.signs 8 0x84104098905284a140a19581a08150818031)) = box17503_2_gram1052_run0 := by decide +kernel

private def box17503_2_gram1052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1052_run0.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_2_gram1052_run8 : Option (Grid 11) := box17503_2_gram1052_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1052_run8_eq : (box17503_2_gram1052_run0.bind (run row17503Orientation.signs 1 0x8410)) = box17503_2_gram1052_run8 := by decide +kernel

private theorem box17503_2_gram1052_run : box17503_2_gram1050_right.bind (run row17503Orientation.signs 9 0x84104098905284a140a19581a08150818031) = box17503_2_gram1052_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84104098905284a140a19581a08150818031 box17503_2_gram1052_run0_eq (box17503_2_gram1052_run8_eq)

def box17503_2_gram1052 : Tree 11 := .close 9 0x84104098905284a140a19581a08150818031
private theorem box17503_2_gram1052_checked : box17503_2_gram1052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1050_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1052_run (by decide +kernel)

def box17503_2_gram1050 : Tree 11 := .split 40 0x92a8a2512130328582a0a2512130328582a051a454a1a2512130328582a0a25121309285328551a454a1954182a051a4918354a1a25151a4a94354a1a38095a893a853a851a850a8a285918484a1a081 1 8 (158043378044919) box17503_2_gram1051 box17503_2_gram1052
private theorem box17503_2_gram1050_checked : box17503_2_gram1050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1046_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1050_run box17503_2_gram1050_left_eq box17503_2_gram1050_right_eq box17503_2_gram1051_checked box17503_2_gram1052_checked

def box17503_2_gram1046 : Tree 11 := .split 9 0x82a0a943a251a31093a851a851a454a1a081 8 10 (-1835086027363) box17503_2_gram1047 box17503_2_gram1050
private theorem box17503_2_gram1046_checked : box17503_2_gram1046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1045_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1046_run box17503_2_gram1046_left_eq box17503_2_gram1046_right_eq box17503_2_gram1047_checked box17503_2_gram1050_checked

private def box17503_2_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1045_right.bind (run row17503Orientation.signs 7 0x51a454a150a151a454a151a8a041))).map Grid.toRows)
private def box17503_2_gram1053_run0 : Option (Grid 11) := box17503_2_gram1053_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1053_run0_eq : (box17503_2_gram1045_right.bind (run row17503Orientation.signs 7 0x51a454a150a151a454a151a8a041)) = box17503_2_gram1053_run0 := by decide +kernel

private theorem box17503_2_gram1053_run : box17503_2_gram1045_right.bind (run row17503Orientation.signs 7 0x51a454a150a151a454a151a8a041) = box17503_2_gram1053_run0 :=
  box17503_2_gram1053_run0_eq

private def box17503_2_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1053_run0 0 0 8 10 (-1835086027363) false).map Grid.toRows)
private def box17503_2_gram1053_left : Option (Grid 11) := box17503_2_gram1053_leftRows.map Grid.ofRows
private theorem box17503_2_gram1053_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1053_run0 0 0 8 10 (-1835086027363) false = box17503_2_gram1053_left := by decide +kernel

private def box17503_2_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1053_run0 0 0 8 10 (-1835086027363) true).map Grid.toRows)
private def box17503_2_gram1053_right : Option (Grid 11) := box17503_2_gram1053_rightRows.map Grid.ofRows
private theorem box17503_2_gram1053_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1053_run0 0 0 8 10 (-1835086027363) true = box17503_2_gram1053_right := by decide +kernel

private def box17503_2_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1053_left.bind (run row17503Orientation.signs 5 0x93a853a8a943a310a083))).map Grid.toRows)
private def box17503_2_gram1054_run0 : Option (Grid 11) := box17503_2_gram1054_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1054_run0_eq : (box17503_2_gram1053_left.bind (run row17503Orientation.signs 5 0x93a853a8a943a310a083)) = box17503_2_gram1054_run0 := by decide +kernel

private theorem box17503_2_gram1054_run : box17503_2_gram1053_left.bind (run row17503Orientation.signs 5 0x93a853a8a943a310a083) = box17503_2_gram1054_run0 :=
  box17503_2_gram1054_run0_eq

private def box17503_2_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1054_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram1054_left : Option (Grid 11) := box17503_2_gram1054_leftRows.map Grid.ofRows
private theorem box17503_2_gram1054_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1054_run0 0 0 1 8 (158043378044919) false = box17503_2_gram1054_left := by decide +kernel

private def box17503_2_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1054_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram1054_right : Option (Grid 11) := box17503_2_gram1054_rightRows.map Grid.ofRows
private theorem box17503_2_gram1054_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1054_run0 0 0 1 8 (158043378044919) true = box17503_2_gram1054_right := by decide +kernel

private def box17503_2_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1054_left.bind (run row17503Orientation.signs 8 0x905292312130321090a850a821a59184a293a943954384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_2_gram1055_run0 : Option (Grid 11) := box17503_2_gram1055_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1055_run0_eq : (box17503_2_gram1054_left.bind (run row17503Orientation.signs 8 0x905292312130321090a850a821a59184a293a943954384a1a3814381a08150818031)) = box17503_2_gram1055_run0 := by decide +kernel

private def box17503_2_gram1055_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1055_run0.bind (run row17503Orientation.signs 8 0x905292312130321090a850a821a59184a293))).map Grid.toRows)
private def box17503_2_gram1055_run8 : Option (Grid 11) := box17503_2_gram1055_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1055_run8_eq : (box17503_2_gram1055_run0.bind (run row17503Orientation.signs 8 0x905292312130321090a850a821a59184a293)) = box17503_2_gram1055_run8 := by decide +kernel

private def box17503_2_gram1055_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1055_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_2_gram1055_run16 : Option (Grid 11) := box17503_2_gram1055_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1055_run16_eq : (box17503_2_gram1055_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_2_gram1055_run16 := by decide +kernel

private theorem box17503_2_gram1055_run : box17503_2_gram1054_left.bind (run row17503Orientation.signs 17 0x905292312130321090a850a821a59184a293a943954384a1a3814381a08150818031) = box17503_2_gram1055_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x905292312130321090a850a821a59184a293a943954384a1a3814381a08150818031 box17503_2_gram1055_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x905292312130321090a850a821a59184a293 box17503_2_gram1055_run8_eq (box17503_2_gram1055_run16_eq))

def box17503_2_gram1055 : Tree 11 := .close 17 0x905292312130321090a850a821a59184a293a943954384a1a3814381a08150818031
private theorem box17503_2_gram1055_checked : box17503_2_gram1055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1054_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1055_run (by decide +kernel)

private def box17503_2_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1054_right.bind (run row17503Orientation.signs 8 0xa932a2512130321093a851a821a5a293a943a3814381))).map Grid.toRows)
private def box17503_2_gram1056_run0 : Option (Grid 11) := box17503_2_gram1056_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1056_run0_eq : (box17503_2_gram1054_right.bind (run row17503Orientation.signs 8 0xa932a2512130321093a851a821a5a293a943a3814381)) = box17503_2_gram1056_run0 := by decide +kernel

private def box17503_2_gram1056_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1056_run0.bind (run row17503Orientation.signs 3 0xa932a2512130))).map Grid.toRows)
private def box17503_2_gram1056_run8 : Option (Grid 11) := box17503_2_gram1056_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1056_run8_eq : (box17503_2_gram1056_run0.bind (run row17503Orientation.signs 3 0xa932a2512130)) = box17503_2_gram1056_run8 := by decide +kernel

private theorem box17503_2_gram1056_run : box17503_2_gram1054_right.bind (run row17503Orientation.signs 11 0xa932a2512130321093a851a821a5a293a943a3814381) = box17503_2_gram1056_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa932a2512130321093a851a821a5a293a943a3814381 box17503_2_gram1056_run0_eq (box17503_2_gram1056_run8_eq)

def box17503_2_gram1056 : Tree 11 := .close 11 0xa932a2512130321093a851a821a5a293a943a3814381
private theorem box17503_2_gram1056_checked : box17503_2_gram1056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1054_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1056_run (by decide +kernel)

def box17503_2_gram1054 : Tree 11 := .split 5 0x93a853a8a943a310a083 1 8 (158043378044919) box17503_2_gram1055 box17503_2_gram1056
private theorem box17503_2_gram1054_checked : box17503_2_gram1054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1053_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1054_run box17503_2_gram1054_left_eq box17503_2_gram1054_right_eq box17503_2_gram1055_checked box17503_2_gram1056_checked

private def box17503_2_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1053_right.bind (run row17503Orientation.signs 8 0x329132519130213093a891a83294a943905250a143514251a341214092a890a842a5928551a4a254a293954354a14351425140515341503182a093a851a4a94354a1a251a31095a893a853a851a8a081))).map Grid.toRows)
private def box17503_2_gram1057_run0 : Option (Grid 11) := box17503_2_gram1057_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1057_run0_eq : (box17503_2_gram1053_right.bind (run row17503Orientation.signs 8 0x329132519130213093a891a83294a943905250a143514251a341214092a890a842a5928551a4a254a293954354a14351425140515341503182a093a851a4a94354a1a251a31095a893a853a851a8a081)) = box17503_2_gram1057_run0 := by decide +kernel

private def box17503_2_gram1057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1057_run0.bind (run row17503Orientation.signs 8 0x329132519130213093a891a83294a943905250a143514251a341214092a890a842a5928551a4a254a293954354a14351425140515341503182a093a851a4a943))).map Grid.toRows)
private def box17503_2_gram1057_run8 : Option (Grid 11) := box17503_2_gram1057_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1057_run8_eq : (box17503_2_gram1057_run0.bind (run row17503Orientation.signs 8 0x329132519130213093a891a83294a943905250a143514251a341214092a890a842a5928551a4a254a293954354a14351425140515341503182a093a851a4a943)) = box17503_2_gram1057_run8 := by decide +kernel

private def box17503_2_gram1057_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1057_run8.bind (run row17503Orientation.signs 8 0x329132519130213093a891a83294a943905250a143514251a341214092a890a842a5928551a4a254a293954354a14351))).map Grid.toRows)
private def box17503_2_gram1057_run16 : Option (Grid 11) := box17503_2_gram1057_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1057_run16_eq : (box17503_2_gram1057_run8.bind (run row17503Orientation.signs 8 0x329132519130213093a891a83294a943905250a143514251a341214092a890a842a5928551a4a254a293954354a14351)) = box17503_2_gram1057_run16 := by decide +kernel

private def box17503_2_gram1057_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1057_run16.bind (run row17503Orientation.signs 8 0x329132519130213093a891a83294a943905250a143514251a341214092a890a8))).map Grid.toRows)
private def box17503_2_gram1057_run24 : Option (Grid 11) := box17503_2_gram1057_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1057_run24_eq : (box17503_2_gram1057_run16.bind (run row17503Orientation.signs 8 0x329132519130213093a891a83294a943905250a143514251a341214092a890a8)) = box17503_2_gram1057_run24 := by decide +kernel

private def box17503_2_gram1057_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1057_run24.bind (run row17503Orientation.signs 8 0x329132519130213093a891a83294a943))).map Grid.toRows)
private def box17503_2_gram1057_run32 : Option (Grid 11) := box17503_2_gram1057_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1057_run32_eq : (box17503_2_gram1057_run24.bind (run row17503Orientation.signs 8 0x329132519130213093a891a83294a943)) = box17503_2_gram1057_run32 := by decide +kernel

private theorem box17503_2_gram1057_run : box17503_2_gram1053_right.bind (run row17503Orientation.signs 40 0x329132519130213093a891a83294a943905250a143514251a341214092a890a842a5928551a4a254a293954354a14351425140515341503182a093a851a4a94354a1a251a31095a893a853a851a8a081) = box17503_2_gram1057_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x329132519130213093a891a83294a943905250a143514251a341214092a890a842a5928551a4a254a293954354a14351425140515341503182a093a851a4a94354a1a251a31095a893a853a851a8a081 box17503_2_gram1057_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x329132519130213093a891a83294a943905250a143514251a341214092a890a842a5928551a4a254a293954354a14351425140515341503182a093a851a4a943 box17503_2_gram1057_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x329132519130213093a891a83294a943905250a143514251a341214092a890a842a5928551a4a254a293954354a14351 box17503_2_gram1057_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x329132519130213093a891a83294a943905250a143514251a341214092a890a8 box17503_2_gram1057_run24_eq (box17503_2_gram1057_run32_eq))))

def box17503_2_gram1057 : Tree 11 := .close 40 0x329132519130213093a891a83294a943905250a143514251a341214092a890a842a5928551a4a254a293954354a14351425140515341503182a093a851a4a94354a1a251a31095a893a853a851a8a081
private theorem box17503_2_gram1057_checked : box17503_2_gram1057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1053_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1057_run (by decide +kernel)

def box17503_2_gram1053 : Tree 11 := .split 7 0x51a454a150a151a454a151a8a041 8 10 (-1835086027363) box17503_2_gram1054 box17503_2_gram1057
private theorem box17503_2_gram1053_checked : box17503_2_gram1053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1045_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1053_run box17503_2_gram1053_left_eq box17503_2_gram1053_right_eq box17503_2_gram1054_checked box17503_2_gram1057_checked

def box17503_2_gram1045 : Tree 11 := .split 21 0xa941903191a4a941918393a8a94191a4a94191a4a94191a4a94191a491839381a9419183938143818031 1 10 (182595846254938) box17503_2_gram1046 box17503_2_gram1053
private theorem box17503_2_gram1045_checked : box17503_2_gram1045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1044_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1045_run box17503_2_gram1045_left_eq box17503_2_gram1045_right_eq box17503_2_gram1046_checked box17503_2_gram1053_checked

private def box17503_2_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1044_right.bind (run row17503Orientation.signs 8 0x918393a8a941a34191a451a454a14381a94184a591a451a4918354a19381a94151a89183a0838031))).map Grid.toRows)
private def box17503_2_gram1058_run0 : Option (Grid 11) := box17503_2_gram1058_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1058_run0_eq : (box17503_2_gram1044_right.bind (run row17503Orientation.signs 8 0x918393a8a941a34191a451a454a14381a94184a591a451a4918354a19381a94151a89183a0838031)) = box17503_2_gram1058_run0 := by decide +kernel

private def box17503_2_gram1058_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1058_run0.bind (run row17503Orientation.signs 8 0x918393a8a941a34191a451a454a14381a94184a591a451a4))).map Grid.toRows)
private def box17503_2_gram1058_run8 : Option (Grid 11) := box17503_2_gram1058_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1058_run8_eq : (box17503_2_gram1058_run0.bind (run row17503Orientation.signs 8 0x918393a8a941a34191a451a454a14381a94184a591a451a4)) = box17503_2_gram1058_run8 := by decide +kernel

private def box17503_2_gram1058_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1058_run8.bind (run row17503Orientation.signs 4 0x918393a8a941a341))).map Grid.toRows)
private def box17503_2_gram1058_run16 : Option (Grid 11) := box17503_2_gram1058_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1058_run16_eq : (box17503_2_gram1058_run8.bind (run row17503Orientation.signs 4 0x918393a8a941a341)) = box17503_2_gram1058_run16 := by decide +kernel

private theorem box17503_2_gram1058_run : box17503_2_gram1044_right.bind (run row17503Orientation.signs 20 0x918393a8a941a34191a451a454a14381a94184a591a451a4918354a19381a94151a89183a0838031) = box17503_2_gram1058_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x918393a8a941a34191a451a454a14381a94184a591a451a4918354a19381a94151a89183a0838031 box17503_2_gram1058_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x918393a8a941a34191a451a454a14381a94184a591a451a4 box17503_2_gram1058_run8_eq (box17503_2_gram1058_run16_eq))

private def box17503_2_gram1058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1058_run16 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram1058_left : Option (Grid 11) := box17503_2_gram1058_leftRows.map Grid.ofRows
private theorem box17503_2_gram1058_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1058_run16 0 0 1 10 (182595846254938) false = box17503_2_gram1058_left := by decide +kernel

private def box17503_2_gram1058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1058_run16 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram1058_right : Option (Grid 11) := box17503_2_gram1058_rightRows.map Grid.ofRows
private theorem box17503_2_gram1058_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1058_run16 0 0 1 10 (182595846254938) true = box17503_2_gram1058_right := by decide +kernel

private def box17503_2_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1058_left.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150928591a451a4918354a15081a9419541503193a882a591a451a4918354a1a251a94193a851a891a451a454a1a9419031))).map Grid.toRows)
private def box17503_2_gram1059_run0 : Option (Grid 11) := box17503_2_gram1059_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1059_run0_eq : (box17503_2_gram1058_left.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150928591a451a4918354a15081a9419541503193a882a591a451a4918354a1a251a94193a851a891a451a454a1a9419031)) = box17503_2_gram1059_run0 := by decide +kernel

private def box17503_2_gram1059_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1059_run0.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150928591a451a4918354a15081a9419541503193a882a591a451a4918354a1a251))).map Grid.toRows)
private def box17503_2_gram1059_run8 : Option (Grid 11) := box17503_2_gram1059_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1059_run8_eq : (box17503_2_gram1059_run0.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150928591a451a4918354a15081a9419541503193a882a591a451a4918354a1a251)) = box17503_2_gram1059_run8 := by decide +kernel

private def box17503_2_gram1059_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1059_run8.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150928591a451a4918354a15081a9419541))).map Grid.toRows)
private def box17503_2_gram1059_run16 : Option (Grid 11) := box17503_2_gram1059_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1059_run16_eq : (box17503_2_gram1059_run8.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150928591a451a4918354a15081a9419541)) = box17503_2_gram1059_run16 := by decide +kernel

private def box17503_2_gram1059_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1059_run16.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150))).map Grid.toRows)
private def box17503_2_gram1059_run24 : Option (Grid 11) := box17503_2_gram1059_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1059_run24_eq : (box17503_2_gram1059_run16.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150)) = box17503_2_gram1059_run24 := by decide +kernel

private def box17503_2_gram1059_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1059_run24.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4))).map Grid.toRows)
private def box17503_2_gram1059_run32 : Option (Grid 11) := box17503_2_gram1059_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1059_run32_eq : (box17503_2_gram1059_run24.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4)) = box17503_2_gram1059_run32 := by decide +kernel

private def box17503_2_gram1059_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1059_run32.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a94195412150))).map Grid.toRows)
private def box17503_2_gram1059_run40 : Option (Grid 11) := box17503_2_gram1059_run40Rows.map Grid.ofRows
private theorem box17503_2_gram1059_run40_eq : (box17503_2_gram1059_run32.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a94195412150)) = box17503_2_gram1059_run40 := by decide +kernel

private def box17503_2_gram1059_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1059_run40.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8))).map Grid.toRows)
private def box17503_2_gram1059_run48 : Option (Grid 11) := box17503_2_gram1059_run48Rows.map Grid.ofRows
private theorem box17503_2_gram1059_run48_eq : (box17503_2_gram1059_run40.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a890a8)) = box17503_2_gram1059_run48 := by decide +kernel

private def box17503_2_gram1059_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1059_run48.bind (run row17503Orientation.signs 3 0xa932a251a941))).map Grid.toRows)
private def box17503_2_gram1059_run56 : Option (Grid 11) := box17503_2_gram1059_run56Rows.map Grid.ofRows
private theorem box17503_2_gram1059_run56_eq : (box17503_2_gram1059_run48.bind (run row17503Orientation.signs 3 0xa932a251a941)) = box17503_2_gram1059_run56 := by decide +kernel

private theorem box17503_2_gram1059_run : box17503_2_gram1058_left.bind (run row17503Orientation.signs 59 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150928591a451a4918354a15081a9419541503193a882a591a451a4918354a1a251a94193a851a891a451a454a1a9419031) = box17503_2_gram1059_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150928591a451a4918354a15081a9419541503193a882a591a451a4918354a1a251a94193a851a891a451a454a1a9419031 box17503_2_gram1059_run0_eq (run_from_eq row17503Orientation.signs 8 43 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150928591a451a4918354a15081a9419541503193a882a591a451a4918354a1a251 box17503_2_gram1059_run8_eq (run_from_eq row17503Orientation.signs 8 35 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150928591a451a4918354a15081a9419541 box17503_2_gram1059_run16_eq (run_from_eq row17503Orientation.signs 8 27 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150 box17503_2_gram1059_run24_eq (run_from_eq row17503Orientation.signs 8 19 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4 box17503_2_gram1059_run32_eq (run_from_eq row17503Orientation.signs 8 11 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a94195412150 box17503_2_gram1059_run40_eq (run_from_eq row17503Orientation.signs 8 3 0xa932a251a941329091302130a310321032a993a890a8 box17503_2_gram1059_run48_eq (box17503_2_gram1059_run56_eq)))))))

def box17503_2_gram1059 : Tree 11 := .close 59 0xa932a251a941329091302130a310321032a993a890a8a098928591a49052a251a941954121509130a31093a892a890a8a09882a591a4905254a15081a251a941954150312150928591a451a4918354a15081a9419541503193a882a591a451a4918354a1a251a94193a851a891a451a454a1a9419031
private theorem box17503_2_gram1059_checked : box17503_2_gram1059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1058_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1059_run (by decide +kernel)

private def box17503_2_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1058_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8))).map Grid.toRows)
private def box17503_2_gram1060_run0 : Option (Grid 11) := box17503_2_gram1060_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1060_run0_eq : (box17503_2_gram1058_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8)) = box17503_2_gram1060_run0 := by decide +kernel

private theorem box17503_2_gram1060_run : box17503_2_gram1058_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8) = box17503_2_gram1060_run0 :=
  box17503_2_gram1060_run0_eq

def box17503_2_gram1060 : Tree 11 := .close 4 0x108551a454a151a8
private theorem box17503_2_gram1060_checked : box17503_2_gram1060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1058_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1060_run (by decide +kernel)

def box17503_2_gram1058 : Tree 11 := .split 20 0x918393a8a941a34191a451a454a14381a94184a591a451a4918354a19381a94151a89183a0838031 1 10 (182595846254938) box17503_2_gram1059 box17503_2_gram1060
private theorem box17503_2_gram1058_checked : box17503_2_gram1058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1044_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1058_run box17503_2_gram1058_left_eq box17503_2_gram1058_right_eq box17503_2_gram1059_checked box17503_2_gram1060_checked

def box17503_2_gram1044 : Tree 11 := .split 8 0x84a554a151a454a151a453a851a891a4 1 8 (170531361739392) box17503_2_gram1045 box17503_2_gram1058
private theorem box17503_2_gram1044_checked : box17503_2_gram1044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1024_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1044_run box17503_2_gram1044_left_eq box17503_2_gram1044_right_eq box17503_2_gram1045_checked box17503_2_gram1058_checked

def box17503_2_gram1024 : Tree 11 := .split 2 0xa371a041 8 10 (-14746568900761) box17503_2_gram1025 box17503_2_gram1044
theorem box17503_2_gram1024_checked : box17503_2_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram978_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1024_run box17503_2_gram1024_left_eq box17503_2_gram1024_right_eq box17503_2_gram1025_checked box17503_2_gram1044_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
