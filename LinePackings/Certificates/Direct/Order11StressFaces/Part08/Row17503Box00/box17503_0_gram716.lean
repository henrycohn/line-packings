module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram692_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_0_gram716_run0 : Option (Grid 11) := box17503_0_gram716_run0Rows.map Grid.ofRows
private theorem box17503_0_gram716_run0_eq : (box17503_0_gram692_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_0_gram716_run0 := by decide +kernel

private theorem box17503_0_gram716_run : box17503_0_gram692_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_0_gram716_run0 :=
  box17503_0_gram716_run0_eq

private def box17503_0_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram716_run0 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram716_left : Option (Grid 11) := box17503_0_gram716_leftRows.map Grid.ofRows
private theorem box17503_0_gram716_left_eq : splitChild? row17503Orientation.signs box17503_0_gram716_run0 0 0 8 10 (-64583784694398) false = box17503_0_gram716_left := by decide +kernel

private def box17503_0_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram716_run0 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram716_right : Option (Grid 11) := box17503_0_gram716_rightRows.map Grid.ofRows
private theorem box17503_0_gram716_right_eq : splitChild? row17503Orientation.signs box17503_0_gram716_run0 0 0 8 10 (-64583784694398) true = box17503_0_gram716_right := by decide +kernel

private theorem box17503_0_gram717_run : box17503_0_gram716_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram716_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram716_left

private def box17503_0_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram716_left 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram717_left : Option (Grid 11) := box17503_0_gram717_leftRows.map Grid.ofRows
private theorem box17503_0_gram717_left_eq : splitChild? row17503Orientation.signs box17503_0_gram716_left 0 0 1 8 (119229662738392) false = box17503_0_gram717_left := by decide +kernel

private def box17503_0_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram716_left 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram717_right : Option (Grid 11) := box17503_0_gram717_rightRows.map Grid.ofRows
private theorem box17503_0_gram717_right_eq : splitChild? row17503Orientation.signs box17503_0_gram716_left 0 0 1 8 (119229662738392) true = box17503_0_gram717_right := by decide +kernel

private def box17503_0_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram717_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a451a88031))).map Grid.toRows)
private def box17503_0_gram718_run0 : Option (Grid 11) := box17503_0_gram718_run0Rows.map Grid.ofRows
private theorem box17503_0_gram718_run0_eq : (box17503_0_gram717_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a451a88031)) = box17503_0_gram718_run0 := by decide +kernel

private def box17503_0_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram718_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_0_gram718_run8 : Option (Grid 11) := box17503_0_gram718_run8Rows.map Grid.ofRows
private theorem box17503_0_gram718_run8_eq : (box17503_0_gram718_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_0_gram718_run8 := by decide +kernel

private theorem box17503_0_gram718_run : box17503_0_gram717_left.bind (run row17503Orientation.signs 9 0x51a454a151a454a151a454a151a451a88031) = box17503_0_gram718_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a454a151a454a151a454a151a451a88031 box17503_0_gram718_run0_eq (box17503_0_gram718_run8_eq)

private def box17503_0_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram718_run8 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram718_left : Option (Grid 11) := box17503_0_gram718_leftRows.map Grid.ofRows
private theorem box17503_0_gram718_left_eq : splitChild? row17503Orientation.signs box17503_0_gram718_run8 0 0 1 10 (181641217566152) false = box17503_0_gram718_left := by decide +kernel

private def box17503_0_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram718_run8 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram718_right : Option (Grid 11) := box17503_0_gram718_rightRows.map Grid.ofRows
private theorem box17503_0_gram718_right_eq : splitChild? row17503Orientation.signs box17503_0_gram718_run8 0 0 1 10 (181641217566152) true = box17503_0_gram718_right := by decide +kernel

private def box17503_0_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram718_left.bind (run row17503Orientation.signs 8 0x82a0a285605282a042a0a25050a840a1a081))).map Grid.toRows)
private def box17503_0_gram719_run0 : Option (Grid 11) := box17503_0_gram719_run0Rows.map Grid.ofRows
private theorem box17503_0_gram719_run0_eq : (box17503_0_gram718_left.bind (run row17503Orientation.signs 8 0x82a0a285605282a042a0a25050a840a1a081)) = box17503_0_gram719_run0 := by decide +kernel

private def box17503_0_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram719_run0.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_0_gram719_run8 : Option (Grid 11) := box17503_0_gram719_run8Rows.map Grid.ofRows
private theorem box17503_0_gram719_run8_eq : (box17503_0_gram719_run0.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_0_gram719_run8 := by decide +kernel

private theorem box17503_0_gram719_run : box17503_0_gram718_left.bind (run row17503Orientation.signs 9 0x82a0a285605282a042a0a25050a840a1a081) = box17503_0_gram719_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x82a0a285605282a042a0a25050a840a1a081 box17503_0_gram719_run0_eq (box17503_0_gram719_run8_eq)

private def box17503_0_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram719_run8 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram719_left : Option (Grid 11) := box17503_0_gram719_leftRows.map Grid.ofRows
private theorem box17503_0_gram719_left_eq : splitChild? row17503Orientation.signs box17503_0_gram719_run8 0 0 8 10 (-77590166124593) false = box17503_0_gram719_left := by decide +kernel

private def box17503_0_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram719_run8 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram719_right : Option (Grid 11) := box17503_0_gram719_rightRows.map Grid.ofRows
private theorem box17503_0_gram719_right_eq : splitChild? row17503Orientation.signs box17503_0_gram719_run8 0 0 8 10 (-77590166124593) true = box17503_0_gram719_right := by decide +kernel

private def box17503_0_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram719_left.bind (run row17503Orientation.signs 8 0x8094906260323210928521a490a49543429692859381642091a4954354a142a1a9819381438121a053a851a8a28591a484a1a981a381))).map Grid.toRows)
private def box17503_0_gram720_run0 : Option (Grid 11) := box17503_0_gram720_run0Rows.map Grid.ofRows
private theorem box17503_0_gram720_run0_eq : (box17503_0_gram719_left.bind (run row17503Orientation.signs 8 0x8094906260323210928521a490a49543429692859381642091a4954354a142a1a9819381438121a053a851a8a28591a484a1a981a381)) = box17503_0_gram720_run0 := by decide +kernel

private def box17503_0_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram720_run0.bind (run row17503Orientation.signs 8 0x8094906260323210928521a490a49543429692859381642091a4954354a142a1a98193814381))).map Grid.toRows)
private def box17503_0_gram720_run8 : Option (Grid 11) := box17503_0_gram720_run8Rows.map Grid.ofRows
private theorem box17503_0_gram720_run8_eq : (box17503_0_gram720_run0.bind (run row17503Orientation.signs 8 0x8094906260323210928521a490a49543429692859381642091a4954354a142a1a98193814381)) = box17503_0_gram720_run8 := by decide +kernel

private def box17503_0_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram720_run8.bind (run row17503Orientation.signs 8 0x8094906260323210928521a490a49543429692859381))).map Grid.toRows)
private def box17503_0_gram720_run16 : Option (Grid 11) := box17503_0_gram720_run16Rows.map Grid.ofRows
private theorem box17503_0_gram720_run16_eq : (box17503_0_gram720_run8.bind (run row17503Orientation.signs 8 0x8094906260323210928521a490a49543429692859381)) = box17503_0_gram720_run16 := by decide +kernel

private def box17503_0_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram720_run16.bind (run row17503Orientation.signs 3 0x809490626032))).map Grid.toRows)
private def box17503_0_gram720_run24 : Option (Grid 11) := box17503_0_gram720_run24Rows.map Grid.ofRows
private theorem box17503_0_gram720_run24_eq : (box17503_0_gram720_run16.bind (run row17503Orientation.signs 3 0x809490626032)) = box17503_0_gram720_run24 := by decide +kernel

private theorem box17503_0_gram720_run : box17503_0_gram719_left.bind (run row17503Orientation.signs 27 0x8094906260323210928521a490a49543429692859381642091a4954354a142a1a9819381438121a053a851a8a28591a484a1a981a381) = box17503_0_gram720_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8094906260323210928521a490a49543429692859381642091a4954354a142a1a9819381438121a053a851a8a28591a484a1a981a381 box17503_0_gram720_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8094906260323210928521a490a49543429692859381642091a4954354a142a1a98193814381 box17503_0_gram720_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8094906260323210928521a490a49543429692859381 box17503_0_gram720_run16_eq (box17503_0_gram720_run24_eq)))

def box17503_0_gram720 : Tree 11 := .close 27 0x8094906260323210928521a490a49543429692859381642091a4954354a142a1a9819381438121a053a851a8a28591a484a1a981a381
private theorem box17503_0_gram720_checked : box17503_0_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram719_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram720_run (by decide +kernel)

private def box17503_0_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram719_right.bind (run row17503Orientation.signs 8 0x809440a29052a0424298a2859285954354a19381438184a082a0431053a851a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_0_gram721_run0 : Option (Grid 11) := box17503_0_gram721_run0Rows.map Grid.ofRows
private theorem box17503_0_gram721_run0_eq : (box17503_0_gram719_right.bind (run row17503Orientation.signs 8 0x809440a29052a0424298a2859285954354a19381438184a082a0431053a851a8918484a140a1a381a081)) = box17503_0_gram721_run0 := by decide +kernel

private def box17503_0_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram721_run0.bind (run row17503Orientation.signs 8 0x809440a29052a0424298a2859285954354a19381438184a082a0))).map Grid.toRows)
private def box17503_0_gram721_run8 : Option (Grid 11) := box17503_0_gram721_run8Rows.map Grid.ofRows
private theorem box17503_0_gram721_run8_eq : (box17503_0_gram721_run0.bind (run row17503Orientation.signs 8 0x809440a29052a0424298a2859285954354a19381438184a082a0)) = box17503_0_gram721_run8 := by decide +kernel

private def box17503_0_gram721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram721_run8.bind (run row17503Orientation.signs 5 0x809440a29052a0424298))).map Grid.toRows)
private def box17503_0_gram721_run16 : Option (Grid 11) := box17503_0_gram721_run16Rows.map Grid.ofRows
private theorem box17503_0_gram721_run16_eq : (box17503_0_gram721_run8.bind (run row17503Orientation.signs 5 0x809440a29052a0424298)) = box17503_0_gram721_run16 := by decide +kernel

private theorem box17503_0_gram721_run : box17503_0_gram719_right.bind (run row17503Orientation.signs 21 0x809440a29052a0424298a2859285954354a19381438184a082a0431053a851a8918484a140a1a381a081) = box17503_0_gram721_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809440a29052a0424298a2859285954354a19381438184a082a0431053a851a8918484a140a1a381a081 box17503_0_gram721_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809440a29052a0424298a2859285954354a19381438184a082a0 box17503_0_gram721_run8_eq (box17503_0_gram721_run16_eq))

def box17503_0_gram721 : Tree 11 := .close 21 0x809440a29052a0424298a2859285954354a19381438184a082a0431053a851a8918484a140a1a381a081
private theorem box17503_0_gram721_checked : box17503_0_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram719_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram721_run (by decide +kernel)

def box17503_0_gram719 : Tree 11 := .split 9 0x82a0a285605282a042a0a25050a840a1a081 8 10 (-77590166124593) box17503_0_gram720 box17503_0_gram721
private theorem box17503_0_gram719_checked : box17503_0_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram718_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram719_run box17503_0_gram719_left_eq box17503_0_gram719_right_eq box17503_0_gram720_checked box17503_0_gram721_checked

private def box17503_0_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram718_right.bind (run row17503Orientation.signs 8 0x91a46052a98182a0a25050a891a450a454a1a98151a891a451a454a140a1a081a041a031))).map Grid.toRows)
private def box17503_0_gram722_run0 : Option (Grid 11) := box17503_0_gram722_run0Rows.map Grid.ofRows
private theorem box17503_0_gram722_run0_eq : (box17503_0_gram718_right.bind (run row17503Orientation.signs 8 0x91a46052a98182a0a25050a891a450a454a1a98151a891a451a454a140a1a081a041a031)) = box17503_0_gram722_run0 := by decide +kernel

private def box17503_0_gram722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram722_run0.bind (run row17503Orientation.signs 8 0x91a46052a98182a0a25050a891a450a454a1a981))).map Grid.toRows)
private def box17503_0_gram722_run8 : Option (Grid 11) := box17503_0_gram722_run8Rows.map Grid.ofRows
private theorem box17503_0_gram722_run8_eq : (box17503_0_gram722_run0.bind (run row17503Orientation.signs 8 0x91a46052a98182a0a25050a891a450a454a1a981)) = box17503_0_gram722_run8 := by decide +kernel

private def box17503_0_gram722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram722_run8.bind (run row17503Orientation.signs 2 0x91a46052))).map Grid.toRows)
private def box17503_0_gram722_run16 : Option (Grid 11) := box17503_0_gram722_run16Rows.map Grid.ofRows
private theorem box17503_0_gram722_run16_eq : (box17503_0_gram722_run8.bind (run row17503Orientation.signs 2 0x91a46052)) = box17503_0_gram722_run16 := by decide +kernel

private theorem box17503_0_gram722_run : box17503_0_gram718_right.bind (run row17503Orientation.signs 18 0x91a46052a98182a0a25050a891a450a454a1a98151a891a451a454a140a1a081a041a031) = box17503_0_gram722_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x91a46052a98182a0a25050a891a450a454a1a98151a891a451a454a140a1a081a041a031 box17503_0_gram722_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x91a46052a98182a0a25050a891a450a454a1a981 box17503_0_gram722_run8_eq (box17503_0_gram722_run16_eq))

private def box17503_0_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram722_run16 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram722_left : Option (Grid 11) := box17503_0_gram722_leftRows.map Grid.ofRows
private theorem box17503_0_gram722_left_eq : splitChild? row17503Orientation.signs box17503_0_gram722_run16 0 0 8 10 (-77590166124593) false = box17503_0_gram722_left := by decide +kernel

private def box17503_0_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram722_run16 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram722_right : Option (Grid 11) := box17503_0_gram722_rightRows.map Grid.ofRows
private theorem box17503_0_gram722_right_eq : splitChild? row17503Orientation.signs box17503_0_gram722_run16 0 0 8 10 (-77590166124593) true = box17503_0_gram722_right := by decide +kernel

private def box17503_0_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram722_left.bind (run row17503Orientation.signs 8 0xa28591a492a382a3a9819381a28591a482a3a9813210a28591a482a3a9812150321091a451a454a34381215053a851a850a8a28584a1a981a381))).map Grid.toRows)
private def box17503_0_gram723_run0 : Option (Grid 11) := box17503_0_gram723_run0Rows.map Grid.ofRows
private theorem box17503_0_gram723_run0_eq : (box17503_0_gram722_left.bind (run row17503Orientation.signs 8 0xa28591a492a382a3a9819381a28591a482a3a9813210a28591a482a3a9812150321091a451a454a34381215053a851a850a8a28584a1a981a381)) = box17503_0_gram723_run0 := by decide +kernel

private def box17503_0_gram723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram723_run0.bind (run row17503Orientation.signs 8 0xa28591a492a382a3a9819381a28591a482a3a9813210a28591a482a3a9812150321091a451a454a34381))).map Grid.toRows)
private def box17503_0_gram723_run8 : Option (Grid 11) := box17503_0_gram723_run8Rows.map Grid.ofRows
private theorem box17503_0_gram723_run8_eq : (box17503_0_gram723_run0.bind (run row17503Orientation.signs 8 0xa28591a492a382a3a9819381a28591a482a3a9813210a28591a482a3a9812150321091a451a454a34381)) = box17503_0_gram723_run8 := by decide +kernel

private def box17503_0_gram723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram723_run8.bind (run row17503Orientation.signs 8 0xa28591a492a382a3a9819381a28591a482a3a9813210a28591a4))).map Grid.toRows)
private def box17503_0_gram723_run16 : Option (Grid 11) := box17503_0_gram723_run16Rows.map Grid.ofRows
private theorem box17503_0_gram723_run16_eq : (box17503_0_gram723_run8.bind (run row17503Orientation.signs 8 0xa28591a492a382a3a9819381a28591a482a3a9813210a28591a4)) = box17503_0_gram723_run16 := by decide +kernel

private def box17503_0_gram723_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram723_run16.bind (run row17503Orientation.signs 5 0xa28591a492a382a3a981))).map Grid.toRows)
private def box17503_0_gram723_run24 : Option (Grid 11) := box17503_0_gram723_run24Rows.map Grid.ofRows
private theorem box17503_0_gram723_run24_eq : (box17503_0_gram723_run16.bind (run row17503Orientation.signs 5 0xa28591a492a382a3a981)) = box17503_0_gram723_run24 := by decide +kernel

private theorem box17503_0_gram723_run : box17503_0_gram722_left.bind (run row17503Orientation.signs 29 0xa28591a492a382a3a9819381a28591a482a3a9813210a28591a482a3a9812150321091a451a454a34381215053a851a850a8a28584a1a981a381) = box17503_0_gram723_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa28591a492a382a3a9819381a28591a482a3a9813210a28591a482a3a9812150321091a451a454a34381215053a851a850a8a28584a1a981a381 box17503_0_gram723_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa28591a492a382a3a9819381a28591a482a3a9813210a28591a482a3a9812150321091a451a454a34381 box17503_0_gram723_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa28591a492a382a3a9819381a28591a482a3a9813210a28591a4 box17503_0_gram723_run16_eq (box17503_0_gram723_run24_eq)))

private def box17503_0_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram723_run24 0 0 1 8 (106660006695400) false).map Grid.toRows)
private def box17503_0_gram723_left : Option (Grid 11) := box17503_0_gram723_leftRows.map Grid.ofRows
private theorem box17503_0_gram723_left_eq : splitChild? row17503Orientation.signs box17503_0_gram723_run24 0 0 1 8 (106660006695400) false = box17503_0_gram723_left := by decide +kernel

private def box17503_0_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram723_run24 0 0 1 8 (106660006695400) true).map Grid.toRows)
private def box17503_0_gram723_right : Option (Grid 11) := box17503_0_gram723_rightRows.map Grid.ofRows
private theorem box17503_0_gram723_right_eq : splitChild? row17503Orientation.signs box17503_0_gram723_run24 0 0 1 8 (106660006695400) true = box17503_0_gram723_right := by decide +kernel

private def box17503_0_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram723_left.bind (run row17503Orientation.signs 8 0x8094905292a14081a9419180213032a993a8a985a28591a495a382a3a943906284a1a38193814381908190318031))).map Grid.toRows)
private def box17503_0_gram724_run0 : Option (Grid 11) := box17503_0_gram724_run0Rows.map Grid.ofRows
private theorem box17503_0_gram724_run0_eq : (box17503_0_gram723_left.bind (run row17503Orientation.signs 8 0x8094905292a14081a9419180213032a993a8a985a28591a495a382a3a943906284a1a38193814381908190318031)) = box17503_0_gram724_run0 := by decide +kernel

private def box17503_0_gram724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram724_run0.bind (run row17503Orientation.signs 8 0x8094905292a14081a9419180213032a993a8a985a28591a495a382a3a943))).map Grid.toRows)
private def box17503_0_gram724_run8 : Option (Grid 11) := box17503_0_gram724_run8Rows.map Grid.ofRows
private theorem box17503_0_gram724_run8_eq : (box17503_0_gram724_run0.bind (run row17503Orientation.signs 8 0x8094905292a14081a9419180213032a993a8a985a28591a495a382a3a943)) = box17503_0_gram724_run8 := by decide +kernel

private def box17503_0_gram724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram724_run8.bind (run row17503Orientation.signs 7 0x8094905292a14081a94191802130))).map Grid.toRows)
private def box17503_0_gram724_run16 : Option (Grid 11) := box17503_0_gram724_run16Rows.map Grid.ofRows
private theorem box17503_0_gram724_run16_eq : (box17503_0_gram724_run8.bind (run row17503Orientation.signs 7 0x8094905292a14081a94191802130)) = box17503_0_gram724_run16 := by decide +kernel

private theorem box17503_0_gram724_run : box17503_0_gram723_left.bind (run row17503Orientation.signs 23 0x8094905292a14081a9419180213032a993a8a985a28591a495a382a3a943906284a1a38193814381908190318031) = box17503_0_gram724_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905292a14081a9419180213032a993a8a985a28591a495a382a3a943906284a1a38193814381908190318031 box17503_0_gram724_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292a14081a9419180213032a993a8a985a28591a495a382a3a943 box17503_0_gram724_run8_eq (box17503_0_gram724_run16_eq))

def box17503_0_gram724 : Tree 11 := .close 23 0x8094905292a14081a9419180213032a993a8a985a28591a495a382a3a943906284a1a38193814381908190318031
private theorem box17503_0_gram724_checked : box17503_0_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram723_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram724_run (by decide +kernel)

private def box17503_0_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram723_right.bind (run row17503Orientation.signs 8 0x905292a190819031213032a993a891a8a985a28591a495a382a3a943a38193814381))).map Grid.toRows)
private def box17503_0_gram725_run0 : Option (Grid 11) := box17503_0_gram725_run0Rows.map Grid.ofRows
private theorem box17503_0_gram725_run0_eq : (box17503_0_gram723_right.bind (run row17503Orientation.signs 8 0x905292a190819031213032a993a891a8a985a28591a495a382a3a943a38193814381)) = box17503_0_gram725_run0 := by decide +kernel

private def box17503_0_gram725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram725_run0.bind (run row17503Orientation.signs 8 0x905292a190819031213032a993a891a8a985))).map Grid.toRows)
private def box17503_0_gram725_run8 : Option (Grid 11) := box17503_0_gram725_run8Rows.map Grid.ofRows
private theorem box17503_0_gram725_run8_eq : (box17503_0_gram725_run0.bind (run row17503Orientation.signs 8 0x905292a190819031213032a993a891a8a985)) = box17503_0_gram725_run8 := by decide +kernel

private def box17503_0_gram725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram725_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_0_gram725_run16 : Option (Grid 11) := box17503_0_gram725_run16Rows.map Grid.ofRows
private theorem box17503_0_gram725_run16_eq : (box17503_0_gram725_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_0_gram725_run16 := by decide +kernel

private theorem box17503_0_gram725_run : box17503_0_gram723_right.bind (run row17503Orientation.signs 17 0x905292a190819031213032a993a891a8a985a28591a495a382a3a943a38193814381) = box17503_0_gram725_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x905292a190819031213032a993a891a8a985a28591a495a382a3a943a38193814381 box17503_0_gram725_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a190819031213032a993a891a8a985 box17503_0_gram725_run8_eq (box17503_0_gram725_run16_eq))

def box17503_0_gram725 : Tree 11 := .close 17 0x905292a190819031213032a993a891a8a985a28591a495a382a3a943a38193814381
private theorem box17503_0_gram725_checked : box17503_0_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram723_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram725_run (by decide +kernel)

def box17503_0_gram723 : Tree 11 := .split 29 0xa28591a492a382a3a9819381a28591a482a3a9813210a28591a482a3a9812150321091a451a454a34381215053a851a850a8a28584a1a981a381 1 8 (106660006695400) box17503_0_gram724 box17503_0_gram725
private theorem box17503_0_gram723_checked : box17503_0_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram722_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram723_run box17503_0_gram723_left_eq box17503_0_gram723_right_eq box17503_0_gram724_checked box17503_0_gram725_checked

private def box17503_0_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram722_right.bind (run row17503Orientation.signs 8 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4321053a8a985a285954354a1a9819381438182a02150a310431053a851a850a8a28591a451a484a140a1a981a381a081))).map Grid.toRows)
private def box17503_0_gram726_run0 : Option (Grid 11) := box17503_0_gram726_run0Rows.map Grid.ofRows
private theorem box17503_0_gram726_run0_eq : (box17503_0_gram722_right.bind (run row17503Orientation.signs 8 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4321053a8a985a285954354a1a9819381438182a02150a310431053a851a850a8a28591a451a484a140a1a981a381a081)) = box17503_0_gram726_run0 := by decide +kernel

private def box17503_0_gram726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram726_run0.bind (run row17503Orientation.signs 8 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4321053a8a985a285954354a1a9819381438182a02150a310431053a851a850a8))).map Grid.toRows)
private def box17503_0_gram726_run8 : Option (Grid 11) := box17503_0_gram726_run8Rows.map Grid.ofRows
private theorem box17503_0_gram726_run8_eq : (box17503_0_gram726_run0.bind (run row17503Orientation.signs 8 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4321053a8a985a285954354a1a9819381438182a02150a310431053a851a850a8)) = box17503_0_gram726_run8 := by decide +kernel

private def box17503_0_gram726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram726_run8.bind (run row17503Orientation.signs 8 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4321053a8a985a285954354a1a9819381))).map Grid.toRows)
private def box17503_0_gram726_run16 : Option (Grid 11) := box17503_0_gram726_run16Rows.map Grid.ofRows
private theorem box17503_0_gram726_run16_eq : (box17503_0_gram726_run8.bind (run row17503Orientation.signs 8 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4321053a8a985a285954354a1a9819381)) = box17503_0_gram726_run16 := by decide +kernel

private def box17503_0_gram726_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram726_run16.bind (run row17503Orientation.signs 8 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4))).map Grid.toRows)
private def box17503_0_gram726_run24 : Option (Grid 11) := box17503_0_gram726_run24Rows.map Grid.ofRows
private theorem box17503_0_gram726_run24_eq : (box17503_0_gram726_run16.bind (run row17503Orientation.signs 8 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4)) = box17503_0_gram726_run24 := by decide +kernel

private def box17503_0_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram726_run24.bind (run row17503Orientation.signs 8 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543))).map Grid.toRows)
private def box17503_0_gram726_run32 : Option (Grid 11) := box17503_0_gram726_run32Rows.map Grid.ofRows
private theorem box17503_0_gram726_run32_eq : (box17503_0_gram726_run24.bind (run row17503Orientation.signs 8 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543)) = box17503_0_gram726_run32 := by decide +kernel

private def box17503_0_gram726_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram726_run32.bind (run row17503Orientation.signs 7 0xa9419180a92091a492a3a9439052))).map Grid.toRows)
private def box17503_0_gram726_run40 : Option (Grid 11) := box17503_0_gram726_run40Rows.map Grid.ofRows
private theorem box17503_0_gram726_run40_eq : (box17503_0_gram726_run32.bind (run row17503Orientation.signs 7 0xa9419180a92091a492a3a9439052)) = box17503_0_gram726_run40 := by decide +kernel

private theorem box17503_0_gram726_run : box17503_0_gram722_right.bind (run row17503Orientation.signs 47 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4321053a8a985a285954354a1a9819381438182a02150a310431053a851a850a8a28591a451a484a140a1a981a381a081) = box17503_0_gram726_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4321053a8a985a285954354a1a9819381438182a02150a310431053a851a850a8a28591a451a484a140a1a981a381a081 box17503_0_gram726_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4321053a8a985a285954354a1a9819381438182a02150a310431053a851a850a8 box17503_0_gram726_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4321053a8a985a285954354a1a9819381 box17503_0_gram726_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4 box17503_0_gram726_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543 box17503_0_gram726_run32_eq (box17503_0_gram726_run40_eq)))))

def box17503_0_gram726 : Tree 11 := .close 47 0xa9419180a92091a492a3a9439052a981938190819031a985928591a49543a9819381a98591a49543a981938191a4321053a8a985a285954354a1a9819381438182a02150a310431053a851a850a8a28591a451a484a140a1a981a381a081
private theorem box17503_0_gram726_checked : box17503_0_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram722_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram726_run (by decide +kernel)

def box17503_0_gram722 : Tree 11 := .split 18 0x91a46052a98182a0a25050a891a450a454a1a98151a891a451a454a140a1a081a041a031 8 10 (-77590166124593) box17503_0_gram723 box17503_0_gram726
private theorem box17503_0_gram722_checked : box17503_0_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram718_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram722_run box17503_0_gram722_left_eq box17503_0_gram722_right_eq box17503_0_gram723_checked box17503_0_gram726_checked

def box17503_0_gram718 : Tree 11 := .split 9 0x51a454a151a454a151a454a151a451a88031 1 10 (181641217566152) box17503_0_gram719 box17503_0_gram722
private theorem box17503_0_gram718_checked : box17503_0_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram717_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram718_run box17503_0_gram718_left_eq box17503_0_gram718_right_eq box17503_0_gram719_checked box17503_0_gram722_checked

private def box17503_0_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram717_right.bind (run row17503Orientation.signs 8 0x51a491a4a98191a4a98191a4a98191a48031))).map Grid.toRows)
private def box17503_0_gram727_run0 : Option (Grid 11) := box17503_0_gram727_run0Rows.map Grid.ofRows
private theorem box17503_0_gram727_run0_eq : (box17503_0_gram717_right.bind (run row17503Orientation.signs 8 0x51a491a4a98191a4a98191a4a98191a48031)) = box17503_0_gram727_run0 := by decide +kernel

private def box17503_0_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram727_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_0_gram727_run8 : Option (Grid 11) := box17503_0_gram727_run8Rows.map Grid.ofRows
private theorem box17503_0_gram727_run8_eq : (box17503_0_gram727_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_0_gram727_run8 := by decide +kernel

private theorem box17503_0_gram727_run : box17503_0_gram717_right.bind (run row17503Orientation.signs 9 0x51a491a4a98191a4a98191a4a98191a48031) = box17503_0_gram727_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a491a4a98191a4a98191a4a98191a48031 box17503_0_gram727_run0_eq (box17503_0_gram727_run8_eq)

private def box17503_0_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram727_run8 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram727_left : Option (Grid 11) := box17503_0_gram727_leftRows.map Grid.ofRows
private theorem box17503_0_gram727_left_eq : splitChild? row17503Orientation.signs box17503_0_gram727_run8 0 0 1 10 (181641217566152) false = box17503_0_gram727_left := by decide +kernel

private def box17503_0_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram727_run8 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram727_right : Option (Grid 11) := box17503_0_gram727_rightRows.map Grid.ofRows
private theorem box17503_0_gram727_right_eq : splitChild? row17503Orientation.signs box17503_0_gram727_run8 0 0 1 10 (181641217566152) true = box17503_0_gram727_right := by decide +kernel

private def box17503_0_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram727_left.bind (run row17503Orientation.signs 8 0x504354a191a451a454a1a981438153a851a884a140a1a371))).map Grid.toRows)
private def box17503_0_gram728_run0 : Option (Grid 11) := box17503_0_gram728_run0Rows.map Grid.ofRows
private theorem box17503_0_gram728_run0_eq : (box17503_0_gram727_left.bind (run row17503Orientation.signs 8 0x504354a191a451a454a1a981438153a851a884a140a1a371)) = box17503_0_gram728_run0 := by decide +kernel

private def box17503_0_gram728_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram728_run0.bind (run row17503Orientation.signs 4 0x504354a191a451a4))).map Grid.toRows)
private def box17503_0_gram728_run8 : Option (Grid 11) := box17503_0_gram728_run8Rows.map Grid.ofRows
private theorem box17503_0_gram728_run8_eq : (box17503_0_gram728_run0.bind (run row17503Orientation.signs 4 0x504354a191a451a4)) = box17503_0_gram728_run8 := by decide +kernel

private theorem box17503_0_gram728_run : box17503_0_gram727_left.bind (run row17503Orientation.signs 12 0x504354a191a451a454a1a981438153a851a884a140a1a371) = box17503_0_gram728_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x504354a191a451a454a1a981438153a851a884a140a1a371 box17503_0_gram728_run0_eq (box17503_0_gram728_run8_eq)

private def box17503_0_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram728_run8 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram728_left : Option (Grid 11) := box17503_0_gram728_leftRows.map Grid.ofRows
private theorem box17503_0_gram728_left_eq : splitChild? row17503Orientation.signs box17503_0_gram728_run8 0 0 8 10 (-77590166124593) false = box17503_0_gram728_left := by decide +kernel

private def box17503_0_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram728_run8 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram728_right : Option (Grid 11) := box17503_0_gram728_rightRows.map Grid.ofRows
private theorem box17503_0_gram728_right_eq : splitChild? row17503Orientation.signs box17503_0_gram728_run8 0 0 8 10 (-77590166124593) true = box17503_0_gram728_right := by decide +kernel

private def box17503_0_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram728_left.bind (run row17503Orientation.signs 8 0x90529231903195a891a49381a94191a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381))).map Grid.toRows)
private def box17503_0_gram729_run0 : Option (Grid 11) := box17503_0_gram729_run0Rows.map Grid.ofRows
private theorem box17503_0_gram729_run0_eq : (box17503_0_gram728_left.bind (run row17503Orientation.signs 8 0x90529231903195a891a49381a94191a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381)) = box17503_0_gram729_run0 := by decide +kernel

private def box17503_0_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram729_run0.bind (run row17503Orientation.signs 8 0x90529231903195a891a49381a94191a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a8))).map Grid.toRows)
private def box17503_0_gram729_run8 : Option (Grid 11) := box17503_0_gram729_run8Rows.map Grid.ofRows
private theorem box17503_0_gram729_run8_eq : (box17503_0_gram729_run0.bind (run row17503Orientation.signs 8 0x90529231903195a891a49381a94191a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a8)) = box17503_0_gram729_run8 := by decide +kernel

private def box17503_0_gram729_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram729_run8.bind (run row17503Orientation.signs 8 0x90529231903195a891a49381a94191a8a98591a4954354a19381a94153a891a8a98591a451a4))).map Grid.toRows)
private def box17503_0_gram729_run16 : Option (Grid 11) := box17503_0_gram729_run16Rows.map Grid.ofRows
private theorem box17503_0_gram729_run16_eq : (box17503_0_gram729_run8.bind (run row17503Orientation.signs 8 0x90529231903195a891a49381a94191a8a98591a4954354a19381a94153a891a8a98591a451a4)) = box17503_0_gram729_run16 := by decide +kernel

private def box17503_0_gram729_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram729_run16.bind (run row17503Orientation.signs 8 0x90529231903195a891a49381a94191a8a98591a49543))).map Grid.toRows)
private def box17503_0_gram729_run24 : Option (Grid 11) := box17503_0_gram729_run24Rows.map Grid.ofRows
private theorem box17503_0_gram729_run24_eq : (box17503_0_gram729_run16.bind (run row17503Orientation.signs 8 0x90529231903195a891a49381a94191a8a98591a49543)) = box17503_0_gram729_run24 := by decide +kernel

private def box17503_0_gram729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram729_run24.bind (run row17503Orientation.signs 3 0x905292319031))).map Grid.toRows)
private def box17503_0_gram729_run32 : Option (Grid 11) := box17503_0_gram729_run32Rows.map Grid.ofRows
private theorem box17503_0_gram729_run32_eq : (box17503_0_gram729_run24.bind (run row17503Orientation.signs 3 0x905292319031)) = box17503_0_gram729_run32 := by decide +kernel

private theorem box17503_0_gram729_run : box17503_0_gram728_left.bind (run row17503Orientation.signs 35 0x90529231903195a891a49381a94191a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381) = box17503_0_gram729_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x90529231903195a891a49381a94191a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381 box17503_0_gram729_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x90529231903195a891a49381a94191a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a8 box17503_0_gram729_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x90529231903195a891a49381a94191a8a98591a4954354a19381a94153a891a8a98591a451a4 box17503_0_gram729_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x90529231903195a891a49381a94191a8a98591a49543 box17503_0_gram729_run24_eq (box17503_0_gram729_run32_eq))))

def box17503_0_gram729 : Tree 11 := .close 35 0x90529231903195a891a49381a94191a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381
private theorem box17503_0_gram729_checked : box17503_0_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram728_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram729_run (by decide +kernel)

private def box17503_0_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram728_right.bind (run row17503Orientation.signs 8 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981938191a8a98591a495439381438191a8a985954384a154a19381438184a0215053a891a851a850a891a4a981a381a081))).map Grid.toRows)
private def box17503_0_gram730_run0 : Option (Grid 11) := box17503_0_gram730_run0Rows.map Grid.ofRows
private theorem box17503_0_gram730_run0_eq : (box17503_0_gram728_right.bind (run row17503Orientation.signs 8 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981938191a8a98591a495439381438191a8a985954384a154a19381438184a0215053a891a851a850a891a4a981a381a081)) = box17503_0_gram730_run0 := by decide +kernel

private def box17503_0_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram730_run0.bind (run row17503Orientation.signs 8 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981938191a8a98591a495439381438191a8a985954384a154a19381438184a02150))).map Grid.toRows)
private def box17503_0_gram730_run8 : Option (Grid 11) := box17503_0_gram730_run8Rows.map Grid.ofRows
private theorem box17503_0_gram730_run8_eq : (box17503_0_gram730_run0.bind (run row17503Orientation.signs 8 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981938191a8a98591a495439381438191a8a985954384a154a19381438184a02150)) = box17503_0_gram730_run8 := by decide +kernel

private def box17503_0_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram730_run8.bind (run row17503Orientation.signs 8 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981938191a8a98591a495439381438191a8))).map Grid.toRows)
private def box17503_0_gram730_run16 : Option (Grid 11) := box17503_0_gram730_run16Rows.map Grid.ofRows
private theorem box17503_0_gram730_run16_eq : (box17503_0_gram730_run8.bind (run row17503Orientation.signs 8 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981938191a8a98591a495439381438191a8)) = box17503_0_gram730_run16 := by decide +kernel

private def box17503_0_gram730_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram730_run16.bind (run row17503Orientation.signs 8 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981))).map Grid.toRows)
private def box17503_0_gram730_run24 : Option (Grid 11) := box17503_0_gram730_run24Rows.map Grid.ofRows
private theorem box17503_0_gram730_run24_eq : (box17503_0_gram730_run16.bind (run row17503Orientation.signs 8 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981)) = box17503_0_gram730_run24 := by decide +kernel

private def box17503_0_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram730_run24.bind (run row17503Orientation.signs 8 0x9130931091a49052a98193819231903195a891a8a98591a4))).map Grid.toRows)
private def box17503_0_gram730_run32 : Option (Grid 11) := box17503_0_gram730_run32Rows.map Grid.ofRows
private theorem box17503_0_gram730_run32_eq : (box17503_0_gram730_run24.bind (run row17503Orientation.signs 8 0x9130931091a49052a98193819231903195a891a8a98591a4)) = box17503_0_gram730_run32 := by decide +kernel

private def box17503_0_gram730_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram730_run32.bind (run row17503Orientation.signs 4 0x9130931091a49052))).map Grid.toRows)
private def box17503_0_gram730_run40 : Option (Grid 11) := box17503_0_gram730_run40Rows.map Grid.ofRows
private theorem box17503_0_gram730_run40_eq : (box17503_0_gram730_run32.bind (run row17503Orientation.signs 4 0x9130931091a49052)) = box17503_0_gram730_run40 := by decide +kernel

private theorem box17503_0_gram730_run : box17503_0_gram728_right.bind (run row17503Orientation.signs 44 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981938191a8a98591a495439381438191a8a985954384a154a19381438184a0215053a891a851a850a891a4a981a381a081) = box17503_0_gram730_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981938191a8a98591a495439381438191a8a985954384a154a19381438184a0215053a891a851a850a891a4a981a381a081 box17503_0_gram730_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981938191a8a98591a495439381438191a8a985954384a154a19381438184a02150 box17503_0_gram730_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981938191a8a98591a495439381438191a8 box17503_0_gram730_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981 box17503_0_gram730_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x9130931091a49052a98193819231903195a891a8a98591a4 box17503_0_gram730_run32_eq (box17503_0_gram730_run40_eq)))))

def box17503_0_gram730 : Tree 11 := .close 44 0x9130931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a981938191a8a98591a495439381438191a8a985954384a154a19381438184a0215053a891a851a850a891a4a981a381a081
private theorem box17503_0_gram730_checked : box17503_0_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram728_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram730_run (by decide +kernel)

def box17503_0_gram728 : Tree 11 := .split 12 0x504354a191a451a454a1a981438153a851a884a140a1a371 8 10 (-77590166124593) box17503_0_gram729 box17503_0_gram730
private theorem box17503_0_gram728_checked : box17503_0_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram727_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram728_run box17503_0_gram728_left_eq box17503_0_gram728_right_eq box17503_0_gram729_checked box17503_0_gram730_checked

private def box17503_0_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram727_right.bind (run row17503Orientation.signs 8 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a4718387a184a154a140a1a981a381a081a031))).map Grid.toRows)
private def box17503_0_gram731_run0 : Option (Grid 11) := box17503_0_gram731_run0Rows.map Grid.ofRows
private theorem box17503_0_gram731_run0_eq : (box17503_0_gram727_right.bind (run row17503Orientation.signs 8 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a4718387a184a154a140a1a981a381a081a031)) = box17503_0_gram731_run0 := by decide +kernel

private def box17503_0_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram731_run0.bind (run row17503Orientation.signs 8 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a47183))).map Grid.toRows)
private def box17503_0_gram731_run8 : Option (Grid 11) := box17503_0_gram731_run8Rows.map Grid.ofRows
private theorem box17503_0_gram731_run8_eq : (box17503_0_gram731_run0.bind (run row17503Orientation.signs 8 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a47183)) = box17503_0_gram731_run8 := by decide +kernel

private def box17503_0_gram731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram731_run8.bind (run row17503Orientation.signs 8 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8a98591a495a384a3a943504354a19381))).map Grid.toRows)
private def box17503_0_gram731_run16 : Option (Grid 11) := box17503_0_gram731_run16Rows.map Grid.ofRows
private theorem box17503_0_gram731_run16_eq : (box17503_0_gram731_run8.bind (run row17503Orientation.signs 8 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8a98591a495a384a3a943504354a19381)) = box17503_0_gram731_run16 := by decide +kernel

private def box17503_0_gram731_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram731_run16.bind (run row17503Orientation.signs 8 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8))).map Grid.toRows)
private def box17503_0_gram731_run24 : Option (Grid 11) := box17503_0_gram731_run24Rows.map Grid.ofRows
private theorem box17503_0_gram731_run24_eq : (box17503_0_gram731_run16.bind (run row17503Orientation.signs 8 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8)) = box17503_0_gram731_run24 := by decide +kernel

private def box17503_0_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram731_run24.bind (run row17503Orientation.signs 8 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a4))).map Grid.toRows)
private def box17503_0_gram731_run32 : Option (Grid 11) := box17503_0_gram731_run32Rows.map Grid.ofRows
private theorem box17503_0_gram731_run32_eq : (box17503_0_gram731_run24.bind (run row17503Orientation.signs 8 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a4)) = box17503_0_gram731_run32 := by decide +kernel

private def box17503_0_gram731_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram731_run32.bind (run row17503Orientation.signs 8 0x31909180931091a490529381a94192319031))).map Grid.toRows)
private def box17503_0_gram731_run40 : Option (Grid 11) := box17503_0_gram731_run40Rows.map Grid.ofRows
private theorem box17503_0_gram731_run40_eq : (box17503_0_gram731_run32.bind (run row17503Orientation.signs 8 0x31909180931091a490529381a94192319031)) = box17503_0_gram731_run40 := by decide +kernel

private def box17503_0_gram731_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram731_run40.bind (run row17503Orientation.signs 1 0x3190))).map Grid.toRows)
private def box17503_0_gram731_run48 : Option (Grid 11) := box17503_0_gram731_run48Rows.map Grid.ofRows
private theorem box17503_0_gram731_run48_eq : (box17503_0_gram731_run40.bind (run row17503Orientation.signs 1 0x3190)) = box17503_0_gram731_run48 := by decide +kernel

private theorem box17503_0_gram731_run : box17503_0_gram727_right.bind (run row17503Orientation.signs 49 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a4718387a184a154a140a1a981a381a081a031) = box17503_0_gram731_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a4718387a184a154a140a1a981a381a081a031 box17503_0_gram731_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a47183 box17503_0_gram731_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8a98591a495a384a3a943504354a19381 box17503_0_gram731_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8 box17503_0_gram731_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a4 box17503_0_gram731_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x31909180931091a490529381a94192319031 box17503_0_gram731_run40_eq (box17503_0_gram731_run48_eq))))))

def box17503_0_gram731 : Tree 11 := .close 49 0x31909180931091a490529381a94192319031215095a893a891a85198a98591a451a495a354a3a9439381438153a891a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a4718387a184a154a140a1a981a381a081a031
private theorem box17503_0_gram731_checked : box17503_0_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram727_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram731_run (by decide +kernel)

def box17503_0_gram727 : Tree 11 := .split 9 0x51a491a4a98191a4a98191a4a98191a48031 1 10 (181641217566152) box17503_0_gram728 box17503_0_gram731
private theorem box17503_0_gram727_checked : box17503_0_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram717_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram727_run box17503_0_gram727_left_eq box17503_0_gram727_right_eq box17503_0_gram728_checked box17503_0_gram731_checked

def box17503_0_gram717 : Tree 11 := .split 0 0x0 1 8 (119229662738392) box17503_0_gram718 box17503_0_gram727
private theorem box17503_0_gram717_checked : box17503_0_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram716_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram717_run box17503_0_gram717_left_eq box17503_0_gram717_right_eq box17503_0_gram718_checked box17503_0_gram727_checked

private def box17503_0_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram716_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_0_gram732_run0 : Option (Grid 11) := box17503_0_gram732_run0Rows.map Grid.ofRows
private theorem box17503_0_gram732_run0_eq : (box17503_0_gram716_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_0_gram732_run0 := by decide +kernel

private theorem box17503_0_gram732_run : box17503_0_gram716_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_0_gram732_run0 :=
  box17503_0_gram732_run0_eq

private def box17503_0_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram732_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram732_left : Option (Grid 11) := box17503_0_gram732_leftRows.map Grid.ofRows
private theorem box17503_0_gram732_left_eq : splitChild? row17503Orientation.signs box17503_0_gram732_run0 0 0 1 8 (119229662738392) false = box17503_0_gram732_left := by decide +kernel

private def box17503_0_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram732_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram732_right : Option (Grid 11) := box17503_0_gram732_rightRows.map Grid.ofRows
private theorem box17503_0_gram732_right_eq : splitChild? row17503Orientation.signs box17503_0_gram732_run0 0 0 1 8 (119229662738392) true = box17503_0_gram732_right := by decide +kernel

private def box17503_0_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram732_left.bind (run row17503Orientation.signs 8 0xa28582a0a25050a850a454a1408184a0a08140818031))).map Grid.toRows)
private def box17503_0_gram733_run0 : Option (Grid 11) := box17503_0_gram733_run0Rows.map Grid.ofRows
private theorem box17503_0_gram733_run0_eq : (box17503_0_gram732_left.bind (run row17503Orientation.signs 8 0xa28582a0a25050a850a454a1408184a0a08140818031)) = box17503_0_gram733_run0 := by decide +kernel

private def box17503_0_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram733_run0.bind (run row17503Orientation.signs 3 0xa28582a0a250))).map Grid.toRows)
private def box17503_0_gram733_run8 : Option (Grid 11) := box17503_0_gram733_run8Rows.map Grid.ofRows
private theorem box17503_0_gram733_run8_eq : (box17503_0_gram733_run0.bind (run row17503Orientation.signs 3 0xa28582a0a250)) = box17503_0_gram733_run8 := by decide +kernel

private theorem box17503_0_gram733_run : box17503_0_gram732_left.bind (run row17503Orientation.signs 11 0xa28582a0a25050a850a454a1408184a0a08140818031) = box17503_0_gram733_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a25050a850a454a1408184a0a08140818031 box17503_0_gram733_run0_eq (box17503_0_gram733_run8_eq)

private def box17503_0_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram733_run8 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram733_left : Option (Grid 11) := box17503_0_gram733_leftRows.map Grid.ofRows
private theorem box17503_0_gram733_left_eq : splitChild? row17503Orientation.signs box17503_0_gram733_run8 0 0 1 10 (181641217566152) false = box17503_0_gram733_left := by decide +kernel

private def box17503_0_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram733_run8 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram733_right : Option (Grid 11) := box17503_0_gram733_rightRows.map Grid.ofRows
private theorem box17503_0_gram733_right_eq : splitChild? row17503Orientation.signs box17503_0_gram733_run8 0 0 1 10 (181641217566152) true = box17503_0_gram733_right := by decide +kernel

private def box17503_0_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram733_left.bind (run row17503Orientation.signs 8 0xa0424298a285928595439381438184a054a082a042a0431053a8918440a1a381a081))).map Grid.toRows)
private def box17503_0_gram734_run0 : Option (Grid 11) := box17503_0_gram734_run0Rows.map Grid.ofRows
private theorem box17503_0_gram734_run0_eq : (box17503_0_gram733_left.bind (run row17503Orientation.signs 8 0xa0424298a285928595439381438184a054a082a042a0431053a8918440a1a381a081)) = box17503_0_gram734_run0 := by decide +kernel

private def box17503_0_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram734_run0.bind (run row17503Orientation.signs 8 0xa0424298a285928595439381438184a054a0))).map Grid.toRows)
private def box17503_0_gram734_run8 : Option (Grid 11) := box17503_0_gram734_run8Rows.map Grid.ofRows
private theorem box17503_0_gram734_run8_eq : (box17503_0_gram734_run0.bind (run row17503Orientation.signs 8 0xa0424298a285928595439381438184a054a0)) = box17503_0_gram734_run8 := by decide +kernel

private def box17503_0_gram734_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram734_run8.bind (run row17503Orientation.signs 1 0xa042))).map Grid.toRows)
private def box17503_0_gram734_run16 : Option (Grid 11) := box17503_0_gram734_run16Rows.map Grid.ofRows
private theorem box17503_0_gram734_run16_eq : (box17503_0_gram734_run8.bind (run row17503Orientation.signs 1 0xa042)) = box17503_0_gram734_run16 := by decide +kernel

private theorem box17503_0_gram734_run : box17503_0_gram733_left.bind (run row17503Orientation.signs 17 0xa0424298a285928595439381438184a054a082a042a0431053a8918440a1a381a081) = box17503_0_gram734_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa0424298a285928595439381438184a054a082a042a0431053a8918440a1a381a081 box17503_0_gram734_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa0424298a285928595439381438184a054a0 box17503_0_gram734_run8_eq (box17503_0_gram734_run16_eq))

def box17503_0_gram734 : Tree 11 := .close 17 0xa0424298a285928595439381438184a054a082a042a0431053a8918440a1a381a081
private theorem box17503_0_gram734_checked : box17503_0_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram733_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram734_run (by decide +kernel)

private def box17503_0_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram733_right.bind (run row17503Orientation.signs 8 0x4310409890a490529285954354a153a851a851a454a39381438154a082a0a310431053a8918484a140a1a341a041))).map Grid.toRows)
private def box17503_0_gram735_run0 : Option (Grid 11) := box17503_0_gram735_run0Rows.map Grid.ofRows
private theorem box17503_0_gram735_run0_eq : (box17503_0_gram733_right.bind (run row17503Orientation.signs 8 0x4310409890a490529285954354a153a851a851a454a39381438154a082a0a310431053a8918484a140a1a341a041)) = box17503_0_gram735_run0 := by decide +kernel

private def box17503_0_gram735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram735_run0.bind (run row17503Orientation.signs 8 0x4310409890a490529285954354a153a851a851a454a39381438154a082a0))).map Grid.toRows)
private def box17503_0_gram735_run8 : Option (Grid 11) := box17503_0_gram735_run8Rows.map Grid.ofRows
private theorem box17503_0_gram735_run8_eq : (box17503_0_gram735_run0.bind (run row17503Orientation.signs 8 0x4310409890a490529285954354a153a851a851a454a39381438154a082a0)) = box17503_0_gram735_run8 := by decide +kernel

private def box17503_0_gram735_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram735_run8.bind (run row17503Orientation.signs 7 0x4310409890a490529285954354a1))).map Grid.toRows)
private def box17503_0_gram735_run16 : Option (Grid 11) := box17503_0_gram735_run16Rows.map Grid.ofRows
private theorem box17503_0_gram735_run16_eq : (box17503_0_gram735_run8.bind (run row17503Orientation.signs 7 0x4310409890a490529285954354a1)) = box17503_0_gram735_run16 := by decide +kernel

private theorem box17503_0_gram735_run : box17503_0_gram733_right.bind (run row17503Orientation.signs 23 0x4310409890a490529285954354a153a851a851a454a39381438154a082a0a310431053a8918484a140a1a341a041) = box17503_0_gram735_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4310409890a490529285954354a153a851a851a454a39381438154a082a0a310431053a8918484a140a1a341a041 box17503_0_gram735_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4310409890a490529285954354a153a851a851a454a39381438154a082a0 box17503_0_gram735_run8_eq (box17503_0_gram735_run16_eq))

def box17503_0_gram735 : Tree 11 := .close 23 0x4310409890a490529285954354a153a851a851a454a39381438154a082a0a310431053a8918484a140a1a341a041
private theorem box17503_0_gram735_checked : box17503_0_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram733_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram735_run (by decide +kernel)

def box17503_0_gram733 : Tree 11 := .split 11 0xa28582a0a25050a850a454a1408184a0a08140818031 1 10 (181641217566152) box17503_0_gram734 box17503_0_gram735
private theorem box17503_0_gram733_checked : box17503_0_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram732_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram733_run box17503_0_gram733_left_eq box17503_0_gram733_right_eq box17503_0_gram734_checked box17503_0_gram735_checked

private def box17503_0_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram732_right.bind (run row17503Orientation.signs 2 0x51a88031))).map Grid.toRows)
private def box17503_0_gram736_run0 : Option (Grid 11) := box17503_0_gram736_run0Rows.map Grid.ofRows
private theorem box17503_0_gram736_run0_eq : (box17503_0_gram732_right.bind (run row17503Orientation.signs 2 0x51a88031)) = box17503_0_gram736_run0 := by decide +kernel

private theorem box17503_0_gram736_run : box17503_0_gram732_right.bind (run row17503Orientation.signs 2 0x51a88031) = box17503_0_gram736_run0 :=
  box17503_0_gram736_run0_eq

private def box17503_0_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram736_run0 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram736_left : Option (Grid 11) := box17503_0_gram736_leftRows.map Grid.ofRows
private theorem box17503_0_gram736_left_eq : splitChild? row17503Orientation.signs box17503_0_gram736_run0 0 0 1 10 (181641217566152) false = box17503_0_gram736_left := by decide +kernel

private def box17503_0_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram736_run0 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram736_right : Option (Grid 11) := box17503_0_gram736_rightRows.map Grid.ofRows
private theorem box17503_0_gram736_right_eq : splitChild? row17503Orientation.signs box17503_0_gram736_run0 0 0 1 10 (181641217566152) true = box17503_0_gram736_right := by decide +kernel

private def box17503_0_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram736_left.bind (run row17503Orientation.signs 6 0x84a150a184a051a454a1a081))).map Grid.toRows)
private def box17503_0_gram737_run0 : Option (Grid 11) := box17503_0_gram737_run0Rows.map Grid.ofRows
private theorem box17503_0_gram737_run0_eq : (box17503_0_gram736_left.bind (run row17503Orientation.signs 6 0x84a150a184a051a454a1a081)) = box17503_0_gram737_run0 := by decide +kernel

private theorem box17503_0_gram737_run : box17503_0_gram736_left.bind (run row17503Orientation.signs 6 0x84a150a184a051a454a1a081) = box17503_0_gram737_run0 :=
  box17503_0_gram737_run0_eq

private def box17503_0_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram737_run0 0 0 8 10 (-51577403264203) false).map Grid.toRows)
private def box17503_0_gram737_left : Option (Grid 11) := box17503_0_gram737_leftRows.map Grid.ofRows
private theorem box17503_0_gram737_left_eq : splitChild? row17503Orientation.signs box17503_0_gram737_run0 0 0 8 10 (-51577403264203) false = box17503_0_gram737_left := by decide +kernel

private def box17503_0_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram737_run0 0 0 8 10 (-51577403264203) true).map Grid.toRows)
private def box17503_0_gram737_right : Option (Grid 11) := box17503_0_gram737_rightRows.map Grid.ofRows
private theorem box17503_0_gram737_right_eq : splitChild? row17503Orientation.signs box17503_0_gram737_run0 0 0 8 10 (-51577403264203) true = box17503_0_gram737_right := by decide +kernel

private def box17503_0_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram737_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a285a98182a0a28591a4a98182a091a454a1a981a25153a851a891a4a381))).map Grid.toRows)
private def box17503_0_gram738_run0 : Option (Grid 11) := box17503_0_gram738_run0Rows.map Grid.ofRows
private theorem box17503_0_gram738_run0_eq : (box17503_0_gram737_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a285a98182a0a28591a4a98182a091a454a1a981a25153a851a891a4a381)) = box17503_0_gram738_run0 := by decide +kernel

private def box17503_0_gram738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram738_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a285a98182a0a28591a4a98182a0))).map Grid.toRows)
private def box17503_0_gram738_run8 : Option (Grid 11) := box17503_0_gram738_run8Rows.map Grid.ofRows
private theorem box17503_0_gram738_run8_eq : (box17503_0_gram738_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a285a98182a0a28591a4a98182a0)) = box17503_0_gram738_run8 := by decide +kernel

private def box17503_0_gram738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram738_run8.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981))).map Grid.toRows)
private def box17503_0_gram738_run16 : Option (Grid 11) := box17503_0_gram738_run16Rows.map Grid.ofRows
private theorem box17503_0_gram738_run16_eq : (box17503_0_gram738_run8.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981)) = box17503_0_gram738_run16 := by decide +kernel

private theorem box17503_0_gram738_run : box17503_0_gram737_left.bind (run row17503Orientation.signs 20 0x91a4a98191a4a98191a4a285a98182a0a28591a4a98182a091a454a1a981a25153a851a891a4a381) = box17503_0_gram738_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x91a4a98191a4a98191a4a285a98182a0a28591a4a98182a091a454a1a981a25153a851a891a4a381 box17503_0_gram738_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x91a4a98191a4a98191a4a285a98182a0a28591a4a98182a0 box17503_0_gram738_run8_eq (box17503_0_gram738_run16_eq))

private def box17503_0_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram738_run16 0 0 1 8 (131799318781384) false).map Grid.toRows)
private def box17503_0_gram738_left : Option (Grid 11) := box17503_0_gram738_leftRows.map Grid.ofRows
private theorem box17503_0_gram738_left_eq : splitChild? row17503Orientation.signs box17503_0_gram738_run16 0 0 1 8 (131799318781384) false = box17503_0_gram738_left := by decide +kernel

private def box17503_0_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram738_run16 0 0 1 8 (131799318781384) true).map Grid.toRows)
private def box17503_0_gram738_right : Option (Grid 11) := box17503_0_gram738_rightRows.map Grid.ofRows
private theorem box17503_0_gram738_right_eq : splitChild? row17503Orientation.signs box17503_0_gram738_run16 0 0 1 8 (131799318781384) true = box17503_0_gram738_right := by decide +kernel

private def box17503_0_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram738_left.bind (run row17503Orientation.signs 8 0xa298a2859285a94395439381438182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram739_run0 : Option (Grid 11) := box17503_0_gram739_run0Rows.map Grid.ofRows
private theorem box17503_0_gram739_run0_eq : (box17503_0_gram738_left.bind (run row17503Orientation.signs 8 0xa298a2859285a94395439381438182a053a8918484a1a381a0818031)) = box17503_0_gram739_run0 := by decide +kernel

private def box17503_0_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram739_run0.bind (run row17503Orientation.signs 6 0xa298a2859285a94395439381))).map Grid.toRows)
private def box17503_0_gram739_run8 : Option (Grid 11) := box17503_0_gram739_run8Rows.map Grid.ofRows
private theorem box17503_0_gram739_run8_eq : (box17503_0_gram739_run0.bind (run row17503Orientation.signs 6 0xa298a2859285a94395439381)) = box17503_0_gram739_run8 := by decide +kernel

private theorem box17503_0_gram739_run : box17503_0_gram738_left.bind (run row17503Orientation.signs 14 0xa298a2859285a94395439381438182a053a8918484a1a381a0818031) = box17503_0_gram739_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa298a2859285a94395439381438182a053a8918484a1a381a0818031 box17503_0_gram739_run0_eq (box17503_0_gram739_run8_eq)

def box17503_0_gram739 : Tree 11 := .close 14 0xa298a2859285a94395439381438182a053a8918484a1a381a0818031
private theorem box17503_0_gram739_checked : box17503_0_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram738_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram739_run (by decide +kernel)

private def box17503_0_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram738_right.bind (run row17503Orientation.signs 8 0x8094905295a892a850a8a985928590a4a943954384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_0_gram740_run0 : Option (Grid 11) := box17503_0_gram740_run0Rows.map Grid.ofRows
private theorem box17503_0_gram740_run0_eq : (box17503_0_gram738_right.bind (run row17503Orientation.signs 8 0x8094905295a892a850a8a985928590a4a943954384a140a1a981a38193814381a0818031)) = box17503_0_gram740_run0 := by decide +kernel

private def box17503_0_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram740_run0.bind (run row17503Orientation.signs 8 0x8094905295a892a850a8a985928590a4a9439543))).map Grid.toRows)
private def box17503_0_gram740_run8 : Option (Grid 11) := box17503_0_gram740_run8Rows.map Grid.ofRows
private theorem box17503_0_gram740_run8_eq : (box17503_0_gram740_run0.bind (run row17503Orientation.signs 8 0x8094905295a892a850a8a985928590a4a9439543)) = box17503_0_gram740_run8 := by decide +kernel

private def box17503_0_gram740_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram740_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_0_gram740_run16 : Option (Grid 11) := box17503_0_gram740_run16Rows.map Grid.ofRows
private theorem box17503_0_gram740_run16_eq : (box17503_0_gram740_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_0_gram740_run16 := by decide +kernel

private theorem box17503_0_gram740_run : box17503_0_gram738_right.bind (run row17503Orientation.signs 18 0x8094905295a892a850a8a985928590a4a943954384a140a1a981a38193814381a0818031) = box17503_0_gram740_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094905295a892a850a8a985928590a4a943954384a140a1a981a38193814381a0818031 box17503_0_gram740_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905295a892a850a8a985928590a4a9439543 box17503_0_gram740_run8_eq (box17503_0_gram740_run16_eq))

def box17503_0_gram740 : Tree 11 := .close 18 0x8094905295a892a850a8a985928590a4a943954384a140a1a981a38193814381a0818031
private theorem box17503_0_gram740_checked : box17503_0_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram738_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram740_run (by decide +kernel)

def box17503_0_gram738 : Tree 11 := .split 20 0x91a4a98191a4a98191a4a285a98182a0a28591a4a98182a091a454a1a981a25153a851a891a4a381 1 8 (131799318781384) box17503_0_gram739 box17503_0_gram740
private theorem box17503_0_gram738_checked : box17503_0_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram737_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram738_run box17503_0_gram738_left_eq box17503_0_gram738_right_eq box17503_0_gram739_checked box17503_0_gram740_checked

private def box17503_0_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram737_right.bind (run row17503Orientation.signs 8 0xa984a9438490a98084304310409890529285954382a053a8a285908454a1a98193814381904182a0a250a31051a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_0_gram741_run0 : Option (Grid 11) := box17503_0_gram741_run0Rows.map Grid.ofRows
private theorem box17503_0_gram741_run0_eq : (box17503_0_gram737_right.bind (run row17503Orientation.signs 8 0xa984a9438490a98084304310409890529285954382a053a8a285908454a1a98193814381904182a0a250a31051a850a8918484a140a1a081)) = box17503_0_gram741_run0 := by decide +kernel

private def box17503_0_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram741_run0.bind (run row17503Orientation.signs 8 0xa984a9438490a98084304310409890529285954382a053a8a285908454a1a98193814381904182a0))).map Grid.toRows)
private def box17503_0_gram741_run8 : Option (Grid 11) := box17503_0_gram741_run8Rows.map Grid.ofRows
private theorem box17503_0_gram741_run8_eq : (box17503_0_gram741_run0.bind (run row17503Orientation.signs 8 0xa984a9438490a98084304310409890529285954382a053a8a285908454a1a98193814381904182a0)) = box17503_0_gram741_run8 := by decide +kernel

private def box17503_0_gram741_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram741_run8.bind (run row17503Orientation.signs 8 0xa984a9438490a98084304310409890529285954382a053a8))).map Grid.toRows)
private def box17503_0_gram741_run16 : Option (Grid 11) := box17503_0_gram741_run16Rows.map Grid.ofRows
private theorem box17503_0_gram741_run16_eq : (box17503_0_gram741_run8.bind (run row17503Orientation.signs 8 0xa984a9438490a98084304310409890529285954382a053a8)) = box17503_0_gram741_run16 := by decide +kernel

private def box17503_0_gram741_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram741_run16.bind (run row17503Orientation.signs 4 0xa984a9438490a980))).map Grid.toRows)
private def box17503_0_gram741_run24 : Option (Grid 11) := box17503_0_gram741_run24Rows.map Grid.ofRows
private theorem box17503_0_gram741_run24_eq : (box17503_0_gram741_run16.bind (run row17503Orientation.signs 4 0xa984a9438490a980)) = box17503_0_gram741_run24 := by decide +kernel

private theorem box17503_0_gram741_run : box17503_0_gram737_right.bind (run row17503Orientation.signs 28 0xa984a9438490a98084304310409890529285954382a053a8a285908454a1a98193814381904182a0a250a31051a850a8918484a140a1a081) = box17503_0_gram741_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa984a9438490a98084304310409890529285954382a053a8a285908454a1a98193814381904182a0a250a31051a850a8918484a140a1a081 box17503_0_gram741_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa984a9438490a98084304310409890529285954382a053a8a285908454a1a98193814381904182a0 box17503_0_gram741_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa984a9438490a98084304310409890529285954382a053a8 box17503_0_gram741_run16_eq (box17503_0_gram741_run24_eq)))

def box17503_0_gram741 : Tree 11 := .close 28 0xa984a9438490a98084304310409890529285954382a053a8a285908454a1a98193814381904182a0a250a31051a850a8918484a140a1a081
private theorem box17503_0_gram741_checked : box17503_0_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram737_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram741_run (by decide +kernel)

def box17503_0_gram737 : Tree 11 := .split 6 0x84a150a184a051a454a1a081 8 10 (-51577403264203) box17503_0_gram738 box17503_0_gram741
private theorem box17503_0_gram737_checked : box17503_0_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram736_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram737_run box17503_0_gram737_left_eq box17503_0_gram737_right_eq box17503_0_gram738_checked box17503_0_gram741_checked

private def box17503_0_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram736_right.bind (run row17503Orientation.signs 4 0x51a454a140a1a041))).map Grid.toRows)
private def box17503_0_gram742_run0 : Option (Grid 11) := box17503_0_gram742_run0Rows.map Grid.ofRows
private theorem box17503_0_gram742_run0_eq : (box17503_0_gram736_right.bind (run row17503Orientation.signs 4 0x51a454a140a1a041)) = box17503_0_gram742_run0 := by decide +kernel

private theorem box17503_0_gram742_run : box17503_0_gram736_right.bind (run row17503Orientation.signs 4 0x51a454a140a1a041) = box17503_0_gram742_run0 :=
  box17503_0_gram742_run0_eq

private def box17503_0_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram742_run0 0 0 8 10 (-51577403264203) false).map Grid.toRows)
private def box17503_0_gram742_left : Option (Grid 11) := box17503_0_gram742_leftRows.map Grid.ofRows
private theorem box17503_0_gram742_left_eq : splitChild? row17503Orientation.signs box17503_0_gram742_run0 0 0 8 10 (-51577403264203) false = box17503_0_gram742_left := by decide +kernel

private def box17503_0_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram742_run0 0 0 8 10 (-51577403264203) true).map Grid.toRows)
private def box17503_0_gram742_right : Option (Grid 11) := box17503_0_gram742_rightRows.map Grid.ofRows
private theorem box17503_0_gram742_right_eq : splitChild? row17503Orientation.signs box17503_0_gram742_run0 0 0 8 10 (-51577403264203) true = box17503_0_gram742_right := by decide +kernel

private def box17503_0_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram742_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a98191a4a98184a591a4504354a1a981438153a891a851a891a484a1a381))).map Grid.toRows)
private def box17503_0_gram743_run0 : Option (Grid 11) := box17503_0_gram743_run0Rows.map Grid.ofRows
private theorem box17503_0_gram743_run0_eq : (box17503_0_gram742_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a98191a4a98184a591a4504354a1a981438153a891a851a891a484a1a381)) = box17503_0_gram743_run0 := by decide +kernel

private def box17503_0_gram743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram743_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a98191a4a98184a591a4504354a1))).map Grid.toRows)
private def box17503_0_gram743_run8 : Option (Grid 11) := box17503_0_gram743_run8Rows.map Grid.ofRows
private theorem box17503_0_gram743_run8_eq : (box17503_0_gram743_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a98191a4a98184a591a4504354a1)) = box17503_0_gram743_run8 := by decide +kernel

private def box17503_0_gram743_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram743_run8.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981))).map Grid.toRows)
private def box17503_0_gram743_run16 : Option (Grid 11) := box17503_0_gram743_run16Rows.map Grid.ofRows
private theorem box17503_0_gram743_run16_eq : (box17503_0_gram743_run8.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981)) = box17503_0_gram743_run16 := by decide +kernel

private theorem box17503_0_gram743_run : box17503_0_gram742_left.bind (run row17503Orientation.signs 20 0x91a4a98191a4a98191a4a98191a4a98184a591a4504354a1a981438153a891a851a891a484a1a381) = box17503_0_gram743_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x91a4a98191a4a98191a4a98191a4a98184a591a4504354a1a981438153a891a851a891a484a1a381 box17503_0_gram743_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x91a4a98191a4a98191a4a98191a4a98184a591a4504354a1 box17503_0_gram743_run8_eq (box17503_0_gram743_run16_eq))

private def box17503_0_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram743_run16 0 0 1 8 (131799318781384) false).map Grid.toRows)
private def box17503_0_gram743_left : Option (Grid 11) := box17503_0_gram743_leftRows.map Grid.ofRows
private theorem box17503_0_gram743_left_eq : splitChild? row17503Orientation.signs box17503_0_gram743_run16 0 0 1 8 (131799318781384) false = box17503_0_gram743_left := by decide +kernel

private def box17503_0_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram743_run16 0 0 1 8 (131799318781384) true).map Grid.toRows)
private def box17503_0_gram743_right : Option (Grid 11) := box17503_0_gram743_rightRows.map Grid.ofRows
private theorem box17503_0_gram743_right_eq : splitChild? row17503Orientation.signs box17503_0_gram743_run16 0 0 1 8 (131799318781384) true = box17503_0_gram743_right := by decide +kernel

private def box17503_0_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram743_left.bind (run row17503Orientation.signs 8 0xa2988295a2859285a943438182a0a25095a893a850a895a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_0_gram744_run0 : Option (Grid 11) := box17503_0_gram744_run0Rows.map Grid.ofRows
private theorem box17503_0_gram744_run0_eq : (box17503_0_gram743_left.bind (run row17503Orientation.signs 8 0xa2988295a2859285a943438182a0a25095a893a850a895a3a94384a1a38193814381a0818031)) = box17503_0_gram744_run0 := by decide +kernel

private def box17503_0_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram744_run0.bind (run row17503Orientation.signs 8 0xa2988295a2859285a943438182a0a25095a893a850a8))).map Grid.toRows)
private def box17503_0_gram744_run8 : Option (Grid 11) := box17503_0_gram744_run8Rows.map Grid.ofRows
private theorem box17503_0_gram744_run8_eq : (box17503_0_gram744_run0.bind (run row17503Orientation.signs 8 0xa2988295a2859285a943438182a0a25095a893a850a8)) = box17503_0_gram744_run8 := by decide +kernel

private def box17503_0_gram744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram744_run8.bind (run row17503Orientation.signs 3 0xa2988295a285))).map Grid.toRows)
private def box17503_0_gram744_run16 : Option (Grid 11) := box17503_0_gram744_run16Rows.map Grid.ofRows
private theorem box17503_0_gram744_run16_eq : (box17503_0_gram744_run8.bind (run row17503Orientation.signs 3 0xa2988295a285)) = box17503_0_gram744_run16 := by decide +kernel

private theorem box17503_0_gram744_run : box17503_0_gram743_left.bind (run row17503Orientation.signs 19 0xa2988295a2859285a943438182a0a25095a893a850a895a3a94384a1a38193814381a0818031) = box17503_0_gram744_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa2988295a2859285a943438182a0a25095a893a850a895a3a94384a1a38193814381a0818031 box17503_0_gram744_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa2988295a2859285a943438182a0a25095a893a850a8 box17503_0_gram744_run8_eq (box17503_0_gram744_run16_eq))

def box17503_0_gram744 : Tree 11 := .close 19 0xa2988295a2859285a943438182a0a25095a893a850a895a3a94384a1a38193814381a0818031
private theorem box17503_0_gram744_checked : box17503_0_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram743_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram744_run (by decide +kernel)

private def box17503_0_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram743_right.bind (run row17503Orientation.signs 8 0x109891a4a94390524381908192319031215095a893a891a851a850a8a98591a495a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_0_gram745_run0 : Option (Grid 11) := box17503_0_gram745_run0Rows.map Grid.ofRows
private theorem box17503_0_gram745_run0_eq : (box17503_0_gram743_right.bind (run row17503Orientation.signs 8 0x109891a4a94390524381908192319031215095a893a891a851a850a8a98591a495a3a94384a1a38193814381a0818031)) = box17503_0_gram745_run0 := by decide +kernel

private def box17503_0_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram745_run0.bind (run row17503Orientation.signs 8 0x109891a4a94390524381908192319031215095a893a891a851a850a8a98591a4))).map Grid.toRows)
private def box17503_0_gram745_run8 : Option (Grid 11) := box17503_0_gram745_run8Rows.map Grid.ofRows
private theorem box17503_0_gram745_run8_eq : (box17503_0_gram745_run0.bind (run row17503Orientation.signs 8 0x109891a4a94390524381908192319031215095a893a891a851a850a8a98591a4)) = box17503_0_gram745_run8 := by decide +kernel

private def box17503_0_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram745_run8.bind (run row17503Orientation.signs 8 0x109891a4a94390524381908192319031))).map Grid.toRows)
private def box17503_0_gram745_run16 : Option (Grid 11) := box17503_0_gram745_run16Rows.map Grid.ofRows
private theorem box17503_0_gram745_run16_eq : (box17503_0_gram745_run8.bind (run row17503Orientation.signs 8 0x109891a4a94390524381908192319031)) = box17503_0_gram745_run16 := by decide +kernel

private theorem box17503_0_gram745_run : box17503_0_gram743_right.bind (run row17503Orientation.signs 24 0x109891a4a94390524381908192319031215095a893a891a851a850a8a98591a495a3a94384a1a38193814381a0818031) = box17503_0_gram745_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x109891a4a94390524381908192319031215095a893a891a851a850a8a98591a495a3a94384a1a38193814381a0818031 box17503_0_gram745_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x109891a4a94390524381908192319031215095a893a891a851a850a8a98591a4 box17503_0_gram745_run8_eq (box17503_0_gram745_run16_eq))

def box17503_0_gram745 : Tree 11 := .close 24 0x109891a4a94390524381908192319031215095a893a891a851a850a8a98591a495a3a94384a1a38193814381a0818031
private theorem box17503_0_gram745_checked : box17503_0_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram743_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram745_run (by decide +kernel)

def box17503_0_gram743 : Tree 11 := .split 20 0x91a4a98191a4a98191a4a98191a4a98184a591a4504354a1a981438153a891a851a891a484a1a381 1 8 (131799318781384) box17503_0_gram744 box17503_0_gram745
private theorem box17503_0_gram743_checked : box17503_0_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram742_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram743_run box17503_0_gram743_left_eq box17503_0_gram743_right_eq box17503_0_gram744_checked box17503_0_gram745_checked

private def box17503_0_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram742_right.bind (run row17503Orientation.signs 5 0xa28582a0a25151a8a081))).map Grid.toRows)
private def box17503_0_gram746_run0 : Option (Grid 11) := box17503_0_gram746_run0Rows.map Grid.ofRows
private theorem box17503_0_gram746_run0_eq : (box17503_0_gram742_right.bind (run row17503Orientation.signs 5 0xa28582a0a25151a8a081)) = box17503_0_gram746_run0 := by decide +kernel

private theorem box17503_0_gram746_run : box17503_0_gram742_right.bind (run row17503Orientation.signs 5 0xa28582a0a25151a8a081) = box17503_0_gram746_run0 :=
  box17503_0_gram746_run0_eq

private def box17503_0_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram746_run0 0 0 1 8 (131799318781384) false).map Grid.toRows)
private def box17503_0_gram746_left : Option (Grid 11) := box17503_0_gram746_leftRows.map Grid.ofRows
private theorem box17503_0_gram746_left_eq : splitChild? row17503Orientation.signs box17503_0_gram746_run0 0 0 1 8 (131799318781384) false = box17503_0_gram746_left := by decide +kernel

private def box17503_0_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram746_run0 0 0 1 8 (131799318781384) true).map Grid.toRows)
private def box17503_0_gram746_right : Option (Grid 11) := box17503_0_gram746_rightRows.map Grid.ofRows
private theorem box17503_0_gram746_right_eq : splitChild? row17503Orientation.signs box17503_0_gram746_run0 0 0 1 8 (131799318781384) true = box17503_0_gram746_right := by decide +kernel

private def box17503_0_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram746_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a081))).map Grid.toRows)
private def box17503_0_gram747_run0 : Option (Grid 11) := box17503_0_gram747_run0Rows.map Grid.ofRows
private theorem box17503_0_gram747_run0_eq : (box17503_0_gram746_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a081)) = box17503_0_gram747_run0 := by decide +kernel

private def box17503_0_gram747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram747_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a981))).map Grid.toRows)
private def box17503_0_gram747_run8 : Option (Grid 11) := box17503_0_gram747_run8Rows.map Grid.ofRows
private theorem box17503_0_gram747_run8_eq : (box17503_0_gram747_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a981)) = box17503_0_gram747_run8 := by decide +kernel

private def box17503_0_gram747_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram747_run8.bind (run row17503Orientation.signs 1 0x82a9))).map Grid.toRows)
private def box17503_0_gram747_run16 : Option (Grid 11) := box17503_0_gram747_run16Rows.map Grid.ofRows
private theorem box17503_0_gram747_run16_eq : (box17503_0_gram747_run8.bind (run row17503Orientation.signs 1 0x82a9)) = box17503_0_gram747_run16 := by decide +kernel

private theorem box17503_0_gram747_run : box17503_0_gram746_left.bind (run row17503Orientation.signs 17 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a081) = box17503_0_gram747_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a081 box17503_0_gram747_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82a992a8a298a2859285a943954354a1a981 box17503_0_gram747_run8_eq (box17503_0_gram747_run16_eq))

def box17503_0_gram747 : Tree 11 := .close 17 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a081
private theorem box17503_0_gram747_checked : box17503_0_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram746_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram747_run (by decide +kernel)

private def box17503_0_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram746_right.bind (run row17503Orientation.signs 8 0x312032a993a8a285a94393814381a94182a091a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram748_run0 : Option (Grid 11) := box17503_0_gram748_run0Rows.map Grid.ofRows
private theorem box17503_0_gram748_run0_eq : (box17503_0_gram746_right.bind (run row17503Orientation.signs 8 0x312032a993a8a285a94393814381a94182a091a8918484a1a381a0818031)) = box17503_0_gram748_run0 := by decide +kernel

private def box17503_0_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram748_run0.bind (run row17503Orientation.signs 7 0x312032a993a8a285a94393814381))).map Grid.toRows)
private def box17503_0_gram748_run8 : Option (Grid 11) := box17503_0_gram748_run8Rows.map Grid.ofRows
private theorem box17503_0_gram748_run8_eq : (box17503_0_gram748_run0.bind (run row17503Orientation.signs 7 0x312032a993a8a285a94393814381)) = box17503_0_gram748_run8 := by decide +kernel

private theorem box17503_0_gram748_run : box17503_0_gram746_right.bind (run row17503Orientation.signs 15 0x312032a993a8a285a94393814381a94182a091a8918484a1a381a0818031) = box17503_0_gram748_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a993a8a285a94393814381a94182a091a8918484a1a381a0818031 box17503_0_gram748_run0_eq (box17503_0_gram748_run8_eq)

def box17503_0_gram748 : Tree 11 := .close 15 0x312032a993a8a285a94393814381a94182a091a8918484a1a381a0818031
private theorem box17503_0_gram748_checked : box17503_0_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram746_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram748_run (by decide +kernel)

def box17503_0_gram746 : Tree 11 := .split 5 0xa28582a0a25151a8a081 1 8 (131799318781384) box17503_0_gram747 box17503_0_gram748
private theorem box17503_0_gram746_checked : box17503_0_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram742_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram746_run box17503_0_gram746_left_eq box17503_0_gram746_right_eq box17503_0_gram747_checked box17503_0_gram748_checked

def box17503_0_gram742 : Tree 11 := .split 4 0x51a454a140a1a041 8 10 (-51577403264203) box17503_0_gram743 box17503_0_gram746
private theorem box17503_0_gram742_checked : box17503_0_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram736_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram742_run box17503_0_gram742_left_eq box17503_0_gram742_right_eq box17503_0_gram743_checked box17503_0_gram746_checked

def box17503_0_gram736 : Tree 11 := .split 2 0x51a88031 1 10 (181641217566152) box17503_0_gram737 box17503_0_gram742
private theorem box17503_0_gram736_checked : box17503_0_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram732_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram736_run box17503_0_gram736_left_eq box17503_0_gram736_right_eq box17503_0_gram737_checked box17503_0_gram742_checked

def box17503_0_gram732 : Tree 11 := .split 1 0x51a4 1 8 (119229662738392) box17503_0_gram733 box17503_0_gram736
private theorem box17503_0_gram732_checked : box17503_0_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram716_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram732_run box17503_0_gram732_left_eq box17503_0_gram732_right_eq box17503_0_gram733_checked box17503_0_gram736_checked

def box17503_0_gram716 : Tree 11 := .split 1 0xa041 8 10 (-64583784694398) box17503_0_gram717 box17503_0_gram732
theorem box17503_0_gram716_checked : box17503_0_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram692_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram716_run box17503_0_gram716_left_eq box17503_0_gram716_right_eq box17503_0_gram717_checked box17503_0_gram732_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
