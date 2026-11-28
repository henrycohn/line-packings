module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram1438_run : box17503_9_gram1437_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1437_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1437_left

private def box17503_9_gram1438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1437_left 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1438_left : Option (Grid 11) := box17503_9_gram1438_leftRows.map Grid.ofRows
private theorem box17503_9_gram1438_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1437_left 0 0 1 8 (125347651575098) false = box17503_9_gram1438_left := by decide +kernel

private def box17503_9_gram1438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1437_left 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1438_right : Option (Grid 11) := box17503_9_gram1438_rightRows.map Grid.ofRows
private theorem box17503_9_gram1438_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1437_left 0 0 1 8 (125347651575098) true = box17503_9_gram1438_right := by decide +kernel

private def box17503_9_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1438_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram1439_run0 : Option (Grid 11) := box17503_9_gram1439_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1439_run0_eq : (box17503_9_gram1438_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram1439_run0 := by decide +kernel

private theorem box17503_9_gram1439_run : box17503_9_gram1438_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram1439_run0 :=
  box17503_9_gram1439_run0_eq

private def box17503_9_gram1439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1439_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram1439_left : Option (Grid 11) := box17503_9_gram1439_leftRows.map Grid.ofRows
private theorem box17503_9_gram1439_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1439_run0 0 0 1 10 (160793880264098) false = box17503_9_gram1439_left := by decide +kernel

private def box17503_9_gram1439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1439_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram1439_right : Option (Grid 11) := box17503_9_gram1439_rightRows.map Grid.ofRows
private theorem box17503_9_gram1439_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1439_run0 0 0 1 10 (160793880264098) true = box17503_9_gram1439_right := by decide +kernel

private def box17503_9_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1439_left.bind (run row17503Orientation.signs 5 0x904191a451a440a1a081))).map Grid.toRows)
private def box17503_9_gram1440_run0 : Option (Grid 11) := box17503_9_gram1440_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1440_run0_eq : (box17503_9_gram1439_left.bind (run row17503Orientation.signs 5 0x904191a451a440a1a081)) = box17503_9_gram1440_run0 := by decide +kernel

private theorem box17503_9_gram1440_run : box17503_9_gram1439_left.bind (run row17503Orientation.signs 5 0x904191a451a440a1a081) = box17503_9_gram1440_run0 :=
  box17503_9_gram1440_run0_eq

private def box17503_9_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1440_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1440_left : Option (Grid 11) := box17503_9_gram1440_leftRows.map Grid.ofRows
private theorem box17503_9_gram1440_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1440_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1440_left := by decide +kernel

private def box17503_9_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1440_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1440_right : Option (Grid 11) := box17503_9_gram1440_rightRows.map Grid.ofRows
private theorem box17503_9_gram1440_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1440_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1440_right := by decide +kernel

private def box17503_9_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1440_left.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a991a4a920905292a121a0a980a285908182a0a28591a4954382a0a980908454a193814381a251904153a851a850a882a591a4a981a381408184a0))).map Grid.toRows)
private def box17503_9_gram1441_run0 : Option (Grid 11) := box17503_9_gram1441_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1441_run0_eq : (box17503_9_gram1440_left.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a991a4a920905292a121a0a980a285908182a0a28591a4954382a0a980908454a193814381a251904153a851a850a882a591a4a981a381408184a0)) = box17503_9_gram1441_run0 := by decide +kernel

private def box17503_9_gram1441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1441_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a991a4a920905292a121a0a980a285908182a0a28591a4954382a0a980908454a193814381a251904153a8))).map Grid.toRows)
private def box17503_9_gram1441_run8 : Option (Grid 11) := box17503_9_gram1441_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1441_run8_eq : (box17503_9_gram1441_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a991a4a920905292a121a0a980a285908182a0a28591a4954382a0a980908454a193814381a251904153a8)) = box17503_9_gram1441_run8 := by decide +kernel

private def box17503_9_gram1441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1441_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a991a4a920905292a121a0a980a285908182a0a28591a4954382a0))).map Grid.toRows)
private def box17503_9_gram1441_run16 : Option (Grid 11) := box17503_9_gram1441_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1441_run16_eq : (box17503_9_gram1441_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a991a4a920905292a121a0a980a285908182a0a28591a4954382a0)) = box17503_9_gram1441_run16 := by decide +kernel

private def box17503_9_gram1441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1441_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a991a4a920905292a121a0))).map Grid.toRows)
private def box17503_9_gram1441_run24 : Option (Grid 11) := box17503_9_gram1441_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1441_run24_eq : (box17503_9_gram1441_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a991a4a920905292a121a0)) = box17503_9_gram1441_run24 := by decide +kernel

private def box17503_9_gram1441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1441_run24.bind (run row17503Orientation.signs 3 0xa092905292a1))).map Grid.toRows)
private def box17503_9_gram1441_run32 : Option (Grid 11) := box17503_9_gram1441_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1441_run32_eq : (box17503_9_gram1441_run24.bind (run row17503Orientation.signs 3 0xa092905292a1)) = box17503_9_gram1441_run32 := by decide +kernel

private theorem box17503_9_gram1441_run : box17503_9_gram1440_left.bind (run row17503Orientation.signs 35 0xa092905292a1a981908121a991a4a920905292a121a0a980a285908182a0a28591a4954382a0a980908454a193814381a251904153a851a850a882a591a4a981a381408184a0) = box17503_9_gram1441_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa092905292a1a981908121a991a4a920905292a121a0a980a285908182a0a28591a4954382a0a980908454a193814381a251904153a851a850a882a591a4a981a381408184a0 box17503_9_gram1441_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa092905292a1a981908121a991a4a920905292a121a0a980a285908182a0a28591a4954382a0a980908454a193814381a251904153a8 box17503_9_gram1441_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa092905292a1a981908121a991a4a920905292a121a0a980a285908182a0a28591a4954382a0 box17503_9_gram1441_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa092905292a1a981908121a991a4a920905292a121a0 box17503_9_gram1441_run24_eq (box17503_9_gram1441_run32_eq))))

def box17503_9_gram1441 : Tree 11 := .close 35 0xa092905292a1a981908121a991a4a920905292a121a0a980a285908182a0a28591a4954382a0a980908454a193814381a251904153a851a850a882a591a4a981a381408184a0
private theorem box17503_9_gram1441_checked : box17503_9_gram1441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1440_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1441_run (by decide +kernel)

private def box17503_9_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1440_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a920a285905292a1a98182a021a0a28582a091849084954354a193814381a25184a053a851a850a840a1a381a081))).map Grid.toRows)
private def box17503_9_gram1442_run0 : Option (Grid 11) := box17503_9_gram1442_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1442_run0_eq : (box17503_9_gram1440_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a920a285905292a1a98182a021a0a28582a091849084954354a193814381a25184a053a851a850a840a1a381a081)) = box17503_9_gram1442_run0 := by decide +kernel

private def box17503_9_gram1442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1442_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a920a285905292a1a98182a021a0a28582a091849084954354a193814381))).map Grid.toRows)
private def box17503_9_gram1442_run8 : Option (Grid 11) := box17503_9_gram1442_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1442_run8_eq : (box17503_9_gram1442_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a920a285905292a1a98182a021a0a28582a091849084954354a193814381)) = box17503_9_gram1442_run8 := by decide +kernel

private def box17503_9_gram1442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1442_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a920a285905292a1a98182a021a0))).map Grid.toRows)
private def box17503_9_gram1442_run16 : Option (Grid 11) := box17503_9_gram1442_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1442_run16_eq : (box17503_9_gram1442_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a920a285905292a1a98182a021a0)) = box17503_9_gram1442_run16 := by decide +kernel

private def box17503_9_gram1442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1442_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_9_gram1442_run24 : Option (Grid 11) := box17503_9_gram1442_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1442_run24_eq : (box17503_9_gram1442_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_9_gram1442_run24 := by decide +kernel

private theorem box17503_9_gram1442_run : box17503_9_gram1440_right.bind (run row17503Orientation.signs 28 0x809490a2905292a121a0a920a285905292a1a98182a021a0a28582a091849084954354a193814381a25184a053a851a850a840a1a381a081) = box17503_9_gram1442_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a2905292a121a0a920a285905292a1a98182a021a0a28582a091849084954354a193814381a25184a053a851a850a840a1a381a081 box17503_9_gram1442_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a121a0a920a285905292a1a98182a021a0a28582a091849084954354a193814381 box17503_9_gram1442_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a121a0a920a285905292a1a98182a021a0 box17503_9_gram1442_run16_eq (box17503_9_gram1442_run24_eq)))

def box17503_9_gram1442 : Tree 11 := .close 28 0x809490a2905292a121a0a920a285905292a1a98182a021a0a28582a091849084954354a193814381a25184a053a851a850a840a1a381a081
private theorem box17503_9_gram1442_checked : box17503_9_gram1442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1440_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1442_run (by decide +kernel)

def box17503_9_gram1440 : Tree 11 := .split 5 0x904191a451a440a1a081 8 10 (-85348871611687) box17503_9_gram1441 box17503_9_gram1442
private theorem box17503_9_gram1440_checked : box17503_9_gram1440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1439_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1440_run box17503_9_gram1440_left_eq box17503_9_gram1440_right_eq box17503_9_gram1441_checked box17503_9_gram1442_checked

private def box17503_9_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1439_right.bind (run row17503Orientation.signs 6 0x91a451a4a98191a4a081a041))).map Grid.toRows)
private def box17503_9_gram1443_run0 : Option (Grid 11) := box17503_9_gram1443_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1443_run0_eq : (box17503_9_gram1439_right.bind (run row17503Orientation.signs 6 0x91a451a4a98191a4a081a041)) = box17503_9_gram1443_run0 := by decide +kernel

private theorem box17503_9_gram1443_run : box17503_9_gram1439_right.bind (run row17503Orientation.signs 6 0x91a451a4a98191a4a081a041) = box17503_9_gram1443_run0 :=
  box17503_9_gram1443_run0_eq

private def box17503_9_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1443_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1443_left : Option (Grid 11) := box17503_9_gram1443_leftRows.map Grid.ofRows
private theorem box17503_9_gram1443_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1443_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1443_left := by decide +kernel

private def box17503_9_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1443_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1443_right : Option (Grid 11) := box17503_9_gram1443_rightRows.map Grid.ofRows
private theorem box17503_9_gram1443_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1443_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1443_right := by decide +kernel

private def box17503_9_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1443_left.bind (run row17503Orientation.signs 8 0xa285904182a0a28582a091a454a1a9814081a251215053a851a850a891a484a1a981a381))).map Grid.toRows)
private def box17503_9_gram1444_run0 : Option (Grid 11) := box17503_9_gram1444_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1444_run0_eq : (box17503_9_gram1443_left.bind (run row17503Orientation.signs 8 0xa285904182a0a28582a091a454a1a9814081a251215053a851a850a891a484a1a981a381)) = box17503_9_gram1444_run0 := by decide +kernel

private def box17503_9_gram1444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1444_run0.bind (run row17503Orientation.signs 8 0xa285904182a0a28582a091a454a1a9814081a251))).map Grid.toRows)
private def box17503_9_gram1444_run8 : Option (Grid 11) := box17503_9_gram1444_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1444_run8_eq : (box17503_9_gram1444_run0.bind (run row17503Orientation.signs 8 0xa285904182a0a28582a091a454a1a9814081a251)) = box17503_9_gram1444_run8 := by decide +kernel

private def box17503_9_gram1444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1444_run8.bind (run row17503Orientation.signs 2 0xa2859041))).map Grid.toRows)
private def box17503_9_gram1444_run16 : Option (Grid 11) := box17503_9_gram1444_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1444_run16_eq : (box17503_9_gram1444_run8.bind (run row17503Orientation.signs 2 0xa2859041)) = box17503_9_gram1444_run16 := by decide +kernel

private theorem box17503_9_gram1444_run : box17503_9_gram1443_left.bind (run row17503Orientation.signs 18 0xa285904182a0a28582a091a454a1a9814081a251215053a851a850a891a484a1a981a381) = box17503_9_gram1444_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa285904182a0a28582a091a454a1a9814081a251215053a851a850a891a484a1a981a381 box17503_9_gram1444_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa285904182a0a28582a091a454a1a9814081a251 box17503_9_gram1444_run8_eq (box17503_9_gram1444_run16_eq))

private def box17503_9_gram1444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1444_run16 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram1444_left : Option (Grid 11) := box17503_9_gram1444_leftRows.map Grid.ofRows
private theorem box17503_9_gram1444_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1444_run16 0 0 1 8 (113152862739230) false = box17503_9_gram1444_left := by decide +kernel

private def box17503_9_gram1444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1444_run16 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram1444_right : Option (Grid 11) := box17503_9_gram1444_rightRows.map Grid.ofRows
private theorem box17503_9_gram1444_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1444_run16 0 0 1 8 (113152862739230) true = box17503_9_gram1444_right := by decide +kernel

private def box17503_9_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1444_left.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a981908182a021a09184954384a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1445_run0 : Option (Grid 11) := box17503_9_gram1445_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1445_run0_eq : (box17503_9_gram1444_left.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a981908182a021a09184954384a193814381a0818031)) = box17503_9_gram1445_run0 := by decide +kernel

private def box17503_9_gram1445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1445_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a981908182a0))).map Grid.toRows)
private def box17503_9_gram1445_run8 : Option (Grid 11) := box17503_9_gram1445_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1445_run8_eq : (box17503_9_gram1445_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a981908182a0)) = box17503_9_gram1445_run8 := by decide +kernel

private def box17503_9_gram1445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1445_run8.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_9_gram1445_run16 : Option (Grid 11) := box17503_9_gram1445_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1445_run16_eq : (box17503_9_gram1445_run8.bind (run row17503Orientation.signs 1 0xa941)) = box17503_9_gram1445_run16 := by decide +kernel

private theorem box17503_9_gram1445_run : box17503_9_gram1444_left.bind (run row17503Orientation.signs 17 0xa9419180a920a285905292a1a981908182a021a09184954384a193814381a0818031) = box17503_9_gram1445_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa9419180a920a285905292a1a981908182a021a09184954384a193814381a0818031 box17503_9_gram1445_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa9419180a920a285905292a1a981908182a0 box17503_9_gram1445_run8_eq (box17503_9_gram1445_run16_eq))

def box17503_9_gram1445 : Tree 11 := .close 17 0xa9419180a920a285905292a1a981908182a021a09184954384a193814381a0818031
private theorem box17503_9_gram1445_checked : box17503_9_gram1445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1444_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1445_run (by decide +kernel)

private def box17503_9_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1444_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a9a285a943905292a193814381908182a021a091a891a4a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1446_run0 : Option (Grid 11) := box17503_9_gram1446_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1446_run0_eq : (box17503_9_gram1444_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a9a285a943905292a193814381908182a021a091a891a4a943954384a1a38193814381a0818031)) = box17503_9_gram1446_run0 := by decide +kernel

private def box17503_9_gram1446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1446_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a9a285a943905292a193814381908182a021a091a891a4))).map Grid.toRows)
private def box17503_9_gram1446_run8 : Option (Grid 11) := box17503_9_gram1446_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1446_run8_eq : (box17503_9_gram1446_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a9a285a943905292a193814381908182a021a091a891a4)) = box17503_9_gram1446_run8 := by decide +kernel

private def box17503_9_gram1446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1446_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a9a285a9439052))).map Grid.toRows)
private def box17503_9_gram1446_run16 : Option (Grid 11) := box17503_9_gram1446_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1446_run16_eq : (box17503_9_gram1446_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a9a285a9439052)) = box17503_9_gram1446_run16 := by decide +kernel

private def box17503_9_gram1446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1446_run16.bind (run row17503Orientation.signs 5 0xa092905292a19081a941))).map Grid.toRows)
private def box17503_9_gram1446_run24 : Option (Grid 11) := box17503_9_gram1446_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1446_run24_eq : (box17503_9_gram1446_run16.bind (run row17503Orientation.signs 5 0xa092905292a19081a941)) = box17503_9_gram1446_run24 := by decide +kernel

private theorem box17503_9_gram1446_run : box17503_9_gram1444_right.bind (run row17503Orientation.signs 29 0xa092905292a19081a94191802130a920321032a9a285a943905292a193814381908182a021a091a891a4a943954384a1a38193814381a0818031) = box17503_9_gram1446_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa092905292a19081a94191802130a920321032a9a285a943905292a193814381908182a021a091a891a4a943954384a1a38193814381a0818031 box17503_9_gram1446_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa092905292a19081a94191802130a920321032a9a285a943905292a193814381908182a021a091a891a4 box17503_9_gram1446_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa092905292a19081a94191802130a920321032a9a285a9439052 box17503_9_gram1446_run16_eq (box17503_9_gram1446_run24_eq)))

def box17503_9_gram1446 : Tree 11 := .close 29 0xa092905292a19081a94191802130a920321032a9a285a943905292a193814381908182a021a091a891a4a943954384a1a38193814381a0818031
private theorem box17503_9_gram1446_checked : box17503_9_gram1446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1444_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1446_run (by decide +kernel)

def box17503_9_gram1444 : Tree 11 := .split 18 0xa285904182a0a28582a091a454a1a9814081a251215053a851a850a891a484a1a981a381 1 8 (113152862739230) box17503_9_gram1445 box17503_9_gram1446
private theorem box17503_9_gram1444_checked : box17503_9_gram1444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1443_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1444_run box17503_9_gram1444_left_eq box17503_9_gram1444_right_eq box17503_9_gram1445_checked box17503_9_gram1446_checked

private def box17503_9_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1443_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0605254a1a25153a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_9_gram1447_run0 : Option (Grid 11) := box17503_9_gram1447_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1447_run0_eq : (box17503_9_gram1443_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0605254a1a25153a851a850a884a1a381a081)) = box17503_9_gram1447_run0 := by decide +kernel

private def box17503_9_gram1447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1447_run0.bind (run row17503Orientation.signs 6 0x21a0a28582a0a28582a06052))).map Grid.toRows)
private def box17503_9_gram1447_run8 : Option (Grid 11) := box17503_9_gram1447_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1447_run8_eq : (box17503_9_gram1447_run0.bind (run row17503Orientation.signs 6 0x21a0a28582a0a28582a06052)) = box17503_9_gram1447_run8 := by decide +kernel

private theorem box17503_9_gram1447_run : box17503_9_gram1443_right.bind (run row17503Orientation.signs 14 0x21a0a28582a0a28582a0605254a1a25153a851a850a884a1a381a081) = box17503_9_gram1447_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a0a28582a0a28582a0605254a1a25153a851a850a884a1a381a081 box17503_9_gram1447_run0_eq (box17503_9_gram1447_run8_eq)

private def box17503_9_gram1447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1447_run8 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram1447_left : Option (Grid 11) := box17503_9_gram1447_leftRows.map Grid.ofRows
private theorem box17503_9_gram1447_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1447_run8 0 0 1 8 (113152862739230) false = box17503_9_gram1447_left := by decide +kernel

private def box17503_9_gram1447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1447_run8 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram1447_right : Option (Grid 11) := box17503_9_gram1447_rightRows.map Grid.ofRows
private theorem box17503_9_gram1447_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1447_run8 0 0 1 8 (113152862739230) true = box17503_9_gram1447_right := by decide +kernel

private def box17503_9_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1447_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908121a050a891849083954384a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1448_run0 : Option (Grid 11) := box17503_9_gram1448_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1448_run0_eq : (box17503_9_gram1447_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908121a050a891849083954384a193814381a0818031)) = box17503_9_gram1448_run0 := by decide +kernel

private def box17503_9_gram1448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1448_run0.bind (run row17503Orientation.signs 7 0x90a2905292a1a981908121a050a8))).map Grid.toRows)
private def box17503_9_gram1448_run8 : Option (Grid 11) := box17503_9_gram1448_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1448_run8_eq : (box17503_9_gram1448_run0.bind (run row17503Orientation.signs 7 0x90a2905292a1a981908121a050a8)) = box17503_9_gram1448_run8 := by decide +kernel

private theorem box17503_9_gram1448_run : box17503_9_gram1447_left.bind (run row17503Orientation.signs 15 0x90a2905292a1a981908121a050a891849083954384a193814381a0818031) = box17503_9_gram1448_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a2905292a1a981908121a050a891849083954384a193814381a0818031 box17503_9_gram1448_run0_eq (box17503_9_gram1448_run8_eq)

def box17503_9_gram1448 : Tree 11 := .close 15 0x90a2905292a1a981908121a050a891849083954384a193814381a0818031
private theorem box17503_9_gram1448_checked : box17503_9_gram1448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1447_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1448_run (by decide +kernel)

private def box17503_9_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1447_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0a92092859184908490839543906284a192a1a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_9_gram1449_run0 : Option (Grid 11) := box17503_9_gram1449_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1449_run0_eq : (box17503_9_gram1447_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0a92092859184908490839543906284a192a1a981a38193814381a08140818031)) = box17503_9_gram1449_run0 := by decide +kernel

private def box17503_9_gram1449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1449_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0a92092859184908490839543906284a1))).map Grid.toRows)
private def box17503_9_gram1449_run8 : Option (Grid 11) := box17503_9_gram1449_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1449_run8_eq : (box17503_9_gram1449_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0a92092859184908490839543906284a1)) = box17503_9_gram1449_run8 := by decide +kernel

private def box17503_9_gram1449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1449_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0))).map Grid.toRows)
private def box17503_9_gram1449_run16 : Option (Grid 11) := box17503_9_gram1449_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1449_run16_eq : (box17503_9_gram1449_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0)) = box17503_9_gram1449_run16 := by decide +kernel

private def box17503_9_gram1449_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1449_run16.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_9_gram1449_run24 : Option (Grid 11) := box17503_9_gram1449_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1449_run24_eq : (box17503_9_gram1449_run16.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_9_gram1449_run24 := by decide +kernel

private theorem box17503_9_gram1449_run : box17503_9_gram1447_right.bind (run row17503Orientation.signs 26 0x312032a921a993a8a28591a4a9439381438182a0a92092859184908490839543906284a192a1a981a38193814381a08140818031) = box17503_9_gram1449_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312032a921a993a8a28591a4a9439381438182a0a92092859184908490839543906284a192a1a981a38193814381a08140818031 box17503_9_gram1449_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a993a8a28591a4a9439381438182a0a92092859184908490839543906284a1 box17503_9_gram1449_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a993a8a28591a4a9439381438182a0 box17503_9_gram1449_run16_eq (box17503_9_gram1449_run24_eq)))

def box17503_9_gram1449 : Tree 11 := .close 26 0x312032a921a993a8a28591a4a9439381438182a0a92092859184908490839543906284a192a1a981a38193814381a08140818031
private theorem box17503_9_gram1449_checked : box17503_9_gram1449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1447_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1449_run (by decide +kernel)

def box17503_9_gram1447 : Tree 11 := .split 14 0x21a0a28582a0a28582a0605254a1a25153a851a850a884a1a381a081 1 8 (113152862739230) box17503_9_gram1448 box17503_9_gram1449
private theorem box17503_9_gram1447_checked : box17503_9_gram1447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1443_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1447_run box17503_9_gram1447_left_eq box17503_9_gram1447_right_eq box17503_9_gram1448_checked box17503_9_gram1449_checked

def box17503_9_gram1443 : Tree 11 := .split 6 0x91a451a4a98191a4a081a041 8 10 (-85348871611687) box17503_9_gram1444 box17503_9_gram1447
private theorem box17503_9_gram1443_checked : box17503_9_gram1443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1439_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1443_run box17503_9_gram1443_left_eq box17503_9_gram1443_right_eq box17503_9_gram1444_checked box17503_9_gram1447_checked

def box17503_9_gram1439 : Tree 11 := .split 1 0x8031 1 10 (160793880264098) box17503_9_gram1440 box17503_9_gram1443
private theorem box17503_9_gram1439_checked : box17503_9_gram1439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1438_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1439_run box17503_9_gram1439_left_eq box17503_9_gram1439_right_eq box17503_9_gram1440_checked box17503_9_gram1443_checked

private def box17503_9_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1438_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram1450_run0 : Option (Grid 11) := box17503_9_gram1450_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1450_run0_eq : (box17503_9_gram1438_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram1450_run0 := by decide +kernel

private theorem box17503_9_gram1450_run : box17503_9_gram1438_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram1450_run0 :=
  box17503_9_gram1450_run0_eq

private def box17503_9_gram1450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1450_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram1450_left : Option (Grid 11) := box17503_9_gram1450_leftRows.map Grid.ofRows
private theorem box17503_9_gram1450_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1450_run0 0 0 1 10 (160793880264098) false = box17503_9_gram1450_left := by decide +kernel

private def box17503_9_gram1450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1450_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram1450_right : Option (Grid 11) := box17503_9_gram1450_rightRows.map Grid.ofRows
private theorem box17503_9_gram1450_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1450_run0 0 0 1 10 (160793880264098) true = box17503_9_gram1450_right := by decide +kernel

private def box17503_9_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1450_left.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_9_gram1451_run0 : Option (Grid 11) := box17503_9_gram1451_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1451_run0_eq : (box17503_9_gram1450_left.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram1451_run0 := by decide +kernel

private theorem box17503_9_gram1451_run : box17503_9_gram1450_left.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram1451_run0 :=
  box17503_9_gram1451_run0_eq

private def box17503_9_gram1451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1451_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1451_left : Option (Grid 11) := box17503_9_gram1451_leftRows.map Grid.ofRows
private theorem box17503_9_gram1451_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1451_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1451_left := by decide +kernel

private def box17503_9_gram1451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1451_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1451_right : Option (Grid 11) := box17503_9_gram1451_rightRows.map Grid.ofRows
private theorem box17503_9_gram1451_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1451_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1451_right := by decide +kernel

private def box17503_9_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1451_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_9_gram1452_run0 : Option (Grid 11) := box17503_9_gram1452_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1452_run0_eq : (box17503_9_gram1451_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_9_gram1452_run0 := by decide +kernel

private theorem box17503_9_gram1452_run : box17503_9_gram1451_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_9_gram1452_run0 :=
  box17503_9_gram1452_run0_eq

private def box17503_9_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1452_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1452_left : Option (Grid 11) := box17503_9_gram1452_leftRows.map Grid.ofRows
private theorem box17503_9_gram1452_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1452_run0 0 0 1 8 (137542440410966) false = box17503_9_gram1452_left := by decide +kernel

private def box17503_9_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1452_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1452_right : Option (Grid 11) := box17503_9_gram1452_rightRows.map Grid.ofRows
private theorem box17503_9_gram1452_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1452_run0 0 0 1 8 (137542440410966) true = box17503_9_gram1452_right := by decide +kernel

private def box17503_9_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1452_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a095a8a28591a4a943954354a19381438182a0a25053a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram1453_run0 : Option (Grid 11) := box17503_9_gram1453_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1453_run0_eq : (box17503_9_gram1452_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a095a8a28591a4a943954354a19381438182a0a25053a851a850a884a1a981a381a0818031)) = box17503_9_gram1453_run0 := by decide +kernel

private def box17503_9_gram1453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1453_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a095a8a28591a4a943954354a19381438182a0a250))).map Grid.toRows)
private def box17503_9_gram1453_run8 : Option (Grid 11) := box17503_9_gram1453_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1453_run8_eq : (box17503_9_gram1453_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a095a8a28591a4a943954354a19381438182a0a250)) = box17503_9_gram1453_run8 := by decide +kernel

private def box17503_9_gram1453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1453_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a095a8a285))).map Grid.toRows)
private def box17503_9_gram1453_run16 : Option (Grid 11) := box17503_9_gram1453_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1453_run16_eq : (box17503_9_gram1453_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a095a8a285)) = box17503_9_gram1453_run16 := by decide +kernel

private def box17503_9_gram1453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1453_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920))).map Grid.toRows)
private def box17503_9_gram1453_run24 : Option (Grid 11) := box17503_9_gram1453_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1453_run24_eq : (box17503_9_gram1453_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920)) = box17503_9_gram1453_run24 := by decide +kernel

private theorem box17503_9_gram1453_run : box17503_9_gram1452_left.bind (run row17503Orientation.signs 32 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a095a8a28591a4a943954354a19381438182a0a25053a851a850a884a1a981a381a0818031) = box17503_9_gram1453_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a095a8a28591a4a943954354a19381438182a0a25053a851a850a884a1a981a381a0818031 box17503_9_gram1453_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a095a8a28591a4a943954354a19381438182a0a250 box17503_9_gram1453_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a095a8a285 box17503_9_gram1453_run16_eq (box17503_9_gram1453_run24_eq)))

def box17503_9_gram1453 : Tree 11 := .close 32 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a095a8a28591a4a943954354a19381438182a0a25053a851a850a884a1a981a381a0818031
private theorem box17503_9_gram1453_checked : box17503_9_gram1453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1452_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1453_run (by decide +kernel)

private def box17503_9_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1452_right.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a1908182a095a891a4a9439543605254a193814381a251215075a853a891a851a850a891a4718387a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram1454_run0 : Option (Grid 11) := box17503_9_gram1454_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1454_run0_eq : (box17503_9_gram1452_right.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a1908182a095a891a4a9439543605254a193814381a251215075a853a891a851a850a891a4718387a184a1a981a381a0818031)) = box17503_9_gram1454_run0 := by decide +kernel

private def box17503_9_gram1454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1454_run0.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a1908182a095a891a4a9439543605254a193814381a251215075a853a891a851a850a8))).map Grid.toRows)
private def box17503_9_gram1454_run8 : Option (Grid 11) := box17503_9_gram1454_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1454_run8_eq : (box17503_9_gram1454_run0.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a1908182a095a891a4a9439543605254a193814381a251215075a853a891a851a850a8)) = box17503_9_gram1454_run8 := by decide +kernel

private def box17503_9_gram1454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1454_run8.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a1908182a095a891a4a9439543605254a19381))).map Grid.toRows)
private def box17503_9_gram1454_run16 : Option (Grid 11) := box17503_9_gram1454_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1454_run16_eq : (box17503_9_gram1454_run8.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a1908182a095a891a4a9439543605254a19381)) = box17503_9_gram1454_run16 := by decide +kernel

private def box17503_9_gram1454_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1454_run16.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a19081))).map Grid.toRows)
private def box17503_9_gram1454_run24 : Option (Grid 11) := box17503_9_gram1454_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1454_run24_eq : (box17503_9_gram1454_run16.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a19081)) = box17503_9_gram1454_run24 := by decide +kernel

private def box17503_9_gram1454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1454_run24.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a8519890529381))).map Grid.toRows)
private def box17503_9_gram1454_run32 : Option (Grid 11) := box17503_9_gram1454_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1454_run32_eq : (box17503_9_gram1454_run24.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a8519890529381)) = box17503_9_gram1454_run32 := by decide +kernel

private def box17503_9_gram1454_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1454_run32.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a9419180))).map Grid.toRows)
private def box17503_9_gram1454_run40 : Option (Grid 11) := box17503_9_gram1454_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1454_run40_eq : (box17503_9_gram1454_run32.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a9419180)) = box17503_9_gram1454_run40 := by decide +kernel

private def box17503_9_gram1454_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1454_run40.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a95198))).map Grid.toRows)
private def box17503_9_gram1454_run48 : Option (Grid 11) := box17503_9_gram1454_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1454_run48_eq : (box17503_9_gram1454_run40.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a95198)) = box17503_9_gram1454_run48 := by decide +kernel

private def box17503_9_gram1454_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1454_run48.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a251))).map Grid.toRows)
private def box17503_9_gram1454_run56 : Option (Grid 11) := box17503_9_gram1454_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1454_run56_eq : (box17503_9_gram1454_run48.bind (run row17503Orientation.signs 8 0x321032a92197976292a19381a2717261a251)) = box17503_9_gram1454_run56 := by decide +kernel

private def box17503_9_gram1454_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1454_run56.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_9_gram1454_run64 : Option (Grid 11) := box17503_9_gram1454_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1454_run64_eq : (box17503_9_gram1454_run56.bind (run row17503Orientation.signs 1 0x3210)) = box17503_9_gram1454_run64 := by decide +kernel

private theorem box17503_9_gram1454_run : box17503_9_gram1452_right.bind (run row17503Orientation.signs 65 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a1908182a095a891a4a9439543605254a193814381a251215075a853a891a851a850a891a4718387a184a1a981a381a0818031) = box17503_9_gram1454_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a1908182a095a891a4a9439543605254a193814381a251215075a853a891a851a850a891a4718387a184a1a981a381a0818031 box17503_9_gram1454_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a1908182a095a891a4a9439543605254a193814381a251215075a853a891a851a850a8 box17503_9_gram1454_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a1908182a095a891a4a9439543605254a19381 box17503_9_gram1454_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a19081 box17503_9_gram1454_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a8519890529381 box17503_9_gram1454_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a9419180 box17503_9_gram1454_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a95198 box17503_9_gram1454_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a92197976292a19381a2717261a251 box17503_9_gram1454_run56_eq (box17503_9_gram1454_run64_eq))))))))

def box17503_9_gram1454 : Tree 11 := .close 65 0x321032a92197976292a19381a2717261a2517251a941918021306120321032a9519891a46194905275a192a19381a94191802130321064a932a995a85198905293819081a9419180a2859285905292a1908182a095a891a4a9439543605254a193814381a251215075a853a891a851a850a891a4718387a184a1a981a381a0818031
private theorem box17503_9_gram1454_checked : box17503_9_gram1454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1452_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1454_run (by decide +kernel)

def box17503_9_gram1452 : Tree 11 := .split 3 0x9031938191a8 1 8 (137542440410966) box17503_9_gram1453 box17503_9_gram1454
private theorem box17503_9_gram1452_checked : box17503_9_gram1452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1451_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1452_run box17503_9_gram1452_left_eq box17503_9_gram1452_right_eq box17503_9_gram1453_checked box17503_9_gram1454_checked

private def box17503_9_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1451_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_9_gram1455_run0 : Option (Grid 11) := box17503_9_gram1455_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1455_run0_eq : (box17503_9_gram1451_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_9_gram1455_run0 := by decide +kernel

private theorem box17503_9_gram1455_run : box17503_9_gram1451_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_9_gram1455_run0 :=
  box17503_9_gram1455_run0_eq

private def box17503_9_gram1455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1455_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1455_left : Option (Grid 11) := box17503_9_gram1455_leftRows.map Grid.ofRows
private theorem box17503_9_gram1455_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1455_run0 0 0 1 8 (137542440410966) false = box17503_9_gram1455_left := by decide +kernel

private def box17503_9_gram1455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1455_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1455_right : Option (Grid 11) := box17503_9_gram1455_rightRows.map Grid.ofRows
private theorem box17503_9_gram1455_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1455_run0 0 0 1 8 (137542440410966) true = box17503_9_gram1455_right := by decide +kernel

private def box17503_9_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1455_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285905292a182a095a8a285a943954354a193814381908182a053a850a89184908484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram1456_run0 : Option (Grid 11) := box17503_9_gram1456_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1456_run0_eq : (box17503_9_gram1455_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285905292a182a095a8a285a943954354a193814381908182a053a850a89184908484a140a1a981a381a0818031)) = box17503_9_gram1456_run0 := by decide +kernel

private def box17503_9_gram1456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1456_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285905292a182a095a8a285a943954354a193814381908182a053a850a8))).map Grid.toRows)
private def box17503_9_gram1456_run8 : Option (Grid 11) := box17503_9_gram1456_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1456_run8_eq : (box17503_9_gram1456_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285905292a182a095a8a285a943954354a193814381908182a053a850a8)) = box17503_9_gram1456_run8 := by decide +kernel

private def box17503_9_gram1456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1456_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285905292a182a095a8a285a943))).map Grid.toRows)
private def box17503_9_gram1456_run16 : Option (Grid 11) := box17503_9_gram1456_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1456_run16_eq : (box17503_9_gram1456_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285905292a182a095a8a285a943)) = box17503_9_gram1456_run16 := by decide +kernel

private def box17503_9_gram1456_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1456_run16.bind (run row17503Orientation.signs 4 0x90a2a0929052a920))).map Grid.toRows)
private def box17503_9_gram1456_run24 : Option (Grid 11) := box17503_9_gram1456_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1456_run24_eq : (box17503_9_gram1456_run16.bind (run row17503Orientation.signs 4 0x90a2a0929052a920)) = box17503_9_gram1456_run24 := by decide +kernel

private theorem box17503_9_gram1456_run : box17503_9_gram1455_left.bind (run row17503Orientation.signs 28 0x90a2a0929052a920a2859285905292a182a095a8a285a943954354a193814381908182a053a850a89184908484a140a1a981a381a0818031) = box17503_9_gram1456_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90a2a0929052a920a2859285905292a182a095a8a285a943954354a193814381908182a053a850a89184908484a140a1a981a381a0818031 box17503_9_gram1456_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90a2a0929052a920a2859285905292a182a095a8a285a943954354a193814381908182a053a850a8 box17503_9_gram1456_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2a0929052a920a2859285905292a182a095a8a285a943 box17503_9_gram1456_run16_eq (box17503_9_gram1456_run24_eq)))

def box17503_9_gram1456 : Tree 11 := .close 28 0x90a2a0929052a920a2859285905292a182a095a8a285a943954354a193814381908182a053a850a89184908484a140a1a981a381a0818031
private theorem box17503_9_gram1456_checked : box17503_9_gram1456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1455_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1456_run (by decide +kernel)

private def box17503_9_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1455_right.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram1457_run0 : Option (Grid 11) := box17503_9_gram1457_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1457_run0_eq : (box17503_9_gram1455_right.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031)) = box17503_9_gram1457_run0 := by decide +kernel

private def box17503_9_gram1457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1457_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a8))).map Grid.toRows)
private def box17503_9_gram1457_run8 : Option (Grid 11) := box17503_9_gram1457_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1457_run8_eq : (box17503_9_gram1457_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a8)) = box17503_9_gram1457_run8 := by decide +kernel

private def box17503_9_gram1457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1457_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a095a8))).map Grid.toRows)
private def box17503_9_gram1457_run16 : Option (Grid 11) := box17503_9_gram1457_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1457_run16_eq : (box17503_9_gram1457_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a095a8)) = box17503_9_gram1457_run16 := by decide +kernel

private theorem box17503_9_gram1457_run : box17503_9_gram1455_right.bind (run row17503Orientation.signs 23 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031) = box17503_9_gram1457_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031 box17503_9_gram1457_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a8 box17503_9_gram1457_run8_eq (box17503_9_gram1457_run16_eq))

def box17503_9_gram1457 : Tree 11 := .close 23 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031
private theorem box17503_9_gram1457_checked : box17503_9_gram1457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1455_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1457_run (by decide +kernel)

def box17503_9_gram1455 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (137542440410966) box17503_9_gram1456 box17503_9_gram1457
private theorem box17503_9_gram1455_checked : box17503_9_gram1455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1451_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1455_run box17503_9_gram1455_left_eq box17503_9_gram1455_right_eq box17503_9_gram1456_checked box17503_9_gram1457_checked

def box17503_9_gram1451 : Tree 11 := .split 2 0x91a451a4 8 10 (-85348871611687) box17503_9_gram1452 box17503_9_gram1455
private theorem box17503_9_gram1451_checked : box17503_9_gram1451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1450_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1451_run box17503_9_gram1451_left_eq box17503_9_gram1451_right_eq box17503_9_gram1452_checked box17503_9_gram1455_checked

private def box17503_9_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1450_right.bind (run row17503Orientation.signs 8 0x54a191a451a454a1a981438153a851a851a484a1a381a031))).map Grid.toRows)
private def box17503_9_gram1458_run0 : Option (Grid 11) := box17503_9_gram1458_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1458_run0_eq : (box17503_9_gram1450_right.bind (run row17503Orientation.signs 8 0x54a191a451a454a1a981438153a851a851a484a1a381a031)) = box17503_9_gram1458_run0 := by decide +kernel

private def box17503_9_gram1458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1458_run0.bind (run row17503Orientation.signs 4 0x54a191a451a454a1))).map Grid.toRows)
private def box17503_9_gram1458_run8 : Option (Grid 11) := box17503_9_gram1458_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1458_run8_eq : (box17503_9_gram1458_run0.bind (run row17503Orientation.signs 4 0x54a191a451a454a1)) = box17503_9_gram1458_run8 := by decide +kernel

private theorem box17503_9_gram1458_run : box17503_9_gram1450_right.bind (run row17503Orientation.signs 12 0x54a191a451a454a1a981438153a851a851a484a1a381a031) = box17503_9_gram1458_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x54a191a451a454a1a981438153a851a851a484a1a381a031 box17503_9_gram1458_run0_eq (box17503_9_gram1458_run8_eq)

private def box17503_9_gram1458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1458_run8 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1458_left : Option (Grid 11) := box17503_9_gram1458_leftRows.map Grid.ofRows
private theorem box17503_9_gram1458_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1458_run8 0 0 8 10 (-85348871611687) false = box17503_9_gram1458_left := by decide +kernel

private def box17503_9_gram1458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1458_run8 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1458_right : Option (Grid 11) := box17503_9_gram1458_rightRows.map Grid.ofRows
private theorem box17503_9_gram1458_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1458_run8 0 0 8 10 (-85348871611687) true = box17503_9_gram1458_right := by decide +kernel

private def box17503_9_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1458_left.bind (run row17503Orientation.signs 6 0x91a4a94191a8504340a1a081))).map Grid.toRows)
private def box17503_9_gram1459_run0 : Option (Grid 11) := box17503_9_gram1459_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1459_run0_eq : (box17503_9_gram1458_left.bind (run row17503Orientation.signs 6 0x91a4a94191a8504340a1a081)) = box17503_9_gram1459_run0 := by decide +kernel

private theorem box17503_9_gram1459_run : box17503_9_gram1458_left.bind (run row17503Orientation.signs 6 0x91a4a94191a8504340a1a081) = box17503_9_gram1459_run0 :=
  box17503_9_gram1459_run0_eq

private def box17503_9_gram1459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1459_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1459_left : Option (Grid 11) := box17503_9_gram1459_leftRows.map Grid.ofRows
private theorem box17503_9_gram1459_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1459_run0 0 0 1 8 (137542440410966) false = box17503_9_gram1459_left := by decide +kernel

private def box17503_9_gram1459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1459_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1459_right : Option (Grid 11) := box17503_9_gram1459_rightRows.map Grid.ofRows
private theorem box17503_9_gram1459_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1459_run0 0 0 1 8 (137542440410966) true = box17503_9_gram1459_right := by decide +kernel

private def box17503_9_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1459_left.bind (run row17503Orientation.signs 8 0x953292818241218082403240213032a842968295a285928591a482a06480425095a854a3a943605243814081a2514251215053a851a850a886a795a3a94387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1460_run0 : Option (Grid 11) := box17503_9_gram1460_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1460_run0_eq : (box17503_9_gram1459_left.bind (run row17503Orientation.signs 8 0x953292818241218082403240213032a842968295a285928591a482a06480425095a854a3a943605243814081a2514251215053a851a850a886a795a3a94387a184a1a38193814381a0818031)) = box17503_9_gram1460_run0 := by decide +kernel

private def box17503_9_gram1460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1460_run0.bind (run row17503Orientation.signs 8 0x953292818241218082403240213032a842968295a285928591a482a06480425095a854a3a943605243814081a2514251215053a851a850a886a795a3))).map Grid.toRows)
private def box17503_9_gram1460_run8 : Option (Grid 11) := box17503_9_gram1460_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1460_run8_eq : (box17503_9_gram1460_run0.bind (run row17503Orientation.signs 8 0x953292818241218082403240213032a842968295a285928591a482a06480425095a854a3a943605243814081a2514251215053a851a850a886a795a3)) = box17503_9_gram1460_run8 := by decide +kernel

private def box17503_9_gram1460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1460_run8.bind (run row17503Orientation.signs 8 0x953292818241218082403240213032a842968295a285928591a482a06480425095a854a3a943605243814081))).map Grid.toRows)
private def box17503_9_gram1460_run16 : Option (Grid 11) := box17503_9_gram1460_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1460_run16_eq : (box17503_9_gram1460_run8.bind (run row17503Orientation.signs 8 0x953292818241218082403240213032a842968295a285928591a482a06480425095a854a3a943605243814081)) = box17503_9_gram1460_run16 := by decide +kernel

private def box17503_9_gram1460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1460_run16.bind (run row17503Orientation.signs 8 0x953292818241218082403240213032a842968295a285928591a482a0))).map Grid.toRows)
private def box17503_9_gram1460_run24 : Option (Grid 11) := box17503_9_gram1460_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1460_run24_eq : (box17503_9_gram1460_run16.bind (run row17503Orientation.signs 8 0x953292818241218082403240213032a842968295a285928591a482a0)) = box17503_9_gram1460_run24 := by decide +kernel

private def box17503_9_gram1460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1460_run24.bind (run row17503Orientation.signs 6 0x953292818241218082403240))).map Grid.toRows)
private def box17503_9_gram1460_run32 : Option (Grid 11) := box17503_9_gram1460_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1460_run32_eq : (box17503_9_gram1460_run24.bind (run row17503Orientation.signs 6 0x953292818241218082403240)) = box17503_9_gram1460_run32 := by decide +kernel

private theorem box17503_9_gram1460_run : box17503_9_gram1459_left.bind (run row17503Orientation.signs 38 0x953292818241218082403240213032a842968295a285928591a482a06480425095a854a3a943605243814081a2514251215053a851a850a886a795a3a94387a184a1a38193814381a0818031) = box17503_9_gram1460_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x953292818241218082403240213032a842968295a285928591a482a06480425095a854a3a943605243814081a2514251215053a851a850a886a795a3a94387a184a1a38193814381a0818031 box17503_9_gram1460_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x953292818241218082403240213032a842968295a285928591a482a06480425095a854a3a943605243814081a2514251215053a851a850a886a795a3 box17503_9_gram1460_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x953292818241218082403240213032a842968295a285928591a482a06480425095a854a3a943605243814081 box17503_9_gram1460_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x953292818241218082403240213032a842968295a285928591a482a0 box17503_9_gram1460_run24_eq (box17503_9_gram1460_run32_eq))))

def box17503_9_gram1460 : Tree 11 := .close 38 0x953292818241218082403240213032a842968295a285928591a482a06480425095a854a3a943605243814081a2514251215053a851a850a886a795a3a94387a184a1a38193814381a0818031
private theorem box17503_9_gram1460_checked : box17503_9_gram1460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1459_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1460_run (by decide +kernel)

private def box17503_9_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1459_right.bind (run row17503Orientation.signs 8 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a9436052849193814381a371215095a875a891a851a850a886a791a451a495a354a3718387a184a18491a981a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1461_run0 : Option (Grid 11) := box17503_9_gram1461_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1461_run0_eq : (box17503_9_gram1459_right.bind (run row17503Orientation.signs 8 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a9436052849193814381a371215095a875a891a851a850a886a791a451a495a354a3718387a184a18491a981a38193814381a0818031)) = box17503_9_gram1461_run0 := by decide +kernel

private def box17503_9_gram1461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1461_run0.bind (run row17503Orientation.signs 8 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a9436052849193814381a371215095a875a891a851a850a886a791a451a495a354a3718387a1))).map Grid.toRows)
private def box17503_9_gram1461_run8 : Option (Grid 11) := box17503_9_gram1461_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1461_run8_eq : (box17503_9_gram1461_run0.bind (run row17503Orientation.signs 8 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a9436052849193814381a371215095a875a891a851a850a886a791a451a495a354a3718387a1)) = box17503_9_gram1461_run8 := by decide +kernel

private def box17503_9_gram1461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1461_run8.bind (run row17503Orientation.signs 8 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a9436052849193814381a371215095a875a891a851a8))).map Grid.toRows)
private def box17503_9_gram1461_run16 : Option (Grid 11) := box17503_9_gram1461_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1461_run16_eq : (box17503_9_gram1461_run8.bind (run row17503Orientation.signs 8 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a9436052849193814381a371215095a875a891a851a8)) = box17503_9_gram1461_run16 := by decide +kernel

private def box17503_9_gram1461_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1461_run16.bind (run row17503Orientation.signs 8 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a94360528491))).map Grid.toRows)
private def box17503_9_gram1461_run24 : Option (Grid 11) := box17503_9_gram1461_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1461_run24_eq : (box17503_9_gram1461_run16.bind (run row17503Orientation.signs 8 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a94360528491)) = box17503_9_gram1461_run24 := by decide +kernel

private def box17503_9_gram1461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1461_run24.bind (run row17503Orientation.signs 8 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150))).map Grid.toRows)
private def box17503_9_gram1461_run32 : Option (Grid 11) := box17503_9_gram1461_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1461_run32_eq : (box17503_9_gram1461_run24.bind (run row17503Orientation.signs 8 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150)) = box17503_9_gram1461_run32 := by decide +kernel

private def box17503_9_gram1461_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1461_run32.bind (run row17503Orientation.signs 8 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a943))).map Grid.toRows)
private def box17503_9_gram1461_run40 : Option (Grid 11) := box17503_9_gram1461_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1461_run40_eq : (box17503_9_gram1461_run32.bind (run row17503Orientation.signs 8 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a943)) = box17503_9_gram1461_run40 := by decide +kernel

private def box17503_9_gram1461_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1461_run40.bind (run row17503Orientation.signs 8 0x95329381927172617251218082403240423021306120))).map Grid.toRows)
private def box17503_9_gram1461_run48 : Option (Grid 11) := box17503_9_gram1461_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1461_run48_eq : (box17503_9_gram1461_run40.bind (run row17503Orientation.signs 8 0x95329381927172617251218082403240423021306120)) = box17503_9_gram1461_run48 := by decide +kernel

private def box17503_9_gram1461_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1461_run48.bind (run row17503Orientation.signs 3 0x953293819271))).map Grid.toRows)
private def box17503_9_gram1461_run56 : Option (Grid 11) := box17503_9_gram1461_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1461_run56_eq : (box17503_9_gram1461_run48.bind (run row17503Orientation.signs 3 0x953293819271)) = box17503_9_gram1461_run56 := by decide +kernel

private theorem box17503_9_gram1461_run : box17503_9_gram1459_right.bind (run row17503Orientation.signs 59 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a9436052849193814381a371215095a875a891a851a850a886a791a451a495a354a3718387a184a18491a981a38193814381a0818031) = box17503_9_gram1461_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a9436052849193814381a371215095a875a891a851a850a886a791a451a495a354a3718387a184a18491a981a38193814381a0818031 box17503_9_gram1461_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a9436052849193814381a371215095a875a891a851a850a886a791a451a495a354a3718387a1 box17503_9_gram1461_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a9436052849193814381a371215095a875a891a851a8 box17503_9_gram1461_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a94360528491 box17503_9_gram1461_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150 box17503_9_gram1461_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a943 box17503_9_gram1461_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x95329381927172617251218082403240423021306120 box17503_9_gram1461_run48_eq (box17503_9_gram1461_run56_eq)))))))

def box17503_9_gram1461 : Tree 11 := .close 59 0x9532938192717261725121808240324042302130612032a94296829591a4619492a3a253a94375a1978193814381a251425164802150321095a853a8519891a4a9436052849193814381a371215095a875a891a851a850a886a791a451a495a354a3718387a184a18491a981a38193814381a0818031
private theorem box17503_9_gram1461_checked : box17503_9_gram1461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1459_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1461_run (by decide +kernel)

def box17503_9_gram1459 : Tree 11 := .split 6 0x91a4a94191a8504340a1a081 1 8 (137542440410966) box17503_9_gram1460 box17503_9_gram1461
private theorem box17503_9_gram1459_checked : box17503_9_gram1459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1458_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1459_run box17503_9_gram1459_left_eq box17503_9_gram1459_right_eq box17503_9_gram1460_checked box17503_9_gram1461_checked

private def box17503_9_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1458_right.bind (run row17503Orientation.signs 5 0x9031938191a8504340a1))).map Grid.toRows)
private def box17503_9_gram1462_run0 : Option (Grid 11) := box17503_9_gram1462_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1462_run0_eq : (box17503_9_gram1458_right.bind (run row17503Orientation.signs 5 0x9031938191a8504340a1)) = box17503_9_gram1462_run0 := by decide +kernel

private theorem box17503_9_gram1462_run : box17503_9_gram1458_right.bind (run row17503Orientation.signs 5 0x9031938191a8504340a1) = box17503_9_gram1462_run0 :=
  box17503_9_gram1462_run0_eq

private def box17503_9_gram1462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1462_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1462_left : Option (Grid 11) := box17503_9_gram1462_leftRows.map Grid.ofRows
private theorem box17503_9_gram1462_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1462_run0 0 0 1 8 (137542440410966) false = box17503_9_gram1462_left := by decide +kernel

private def box17503_9_gram1462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1462_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1462_right : Option (Grid 11) := box17503_9_gram1462_rightRows.map Grid.ofRows
private theorem box17503_9_gram1462_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1462_run0 0 0 1 8 (137542440410966) true = box17503_9_gram1462_right := by decide +kernel

private def box17503_9_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1462_left.bind (run row17503Orientation.signs 8 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8a285a9439543605254a193814381408182a0a250215053a851a890a850a891a4a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1463_run0 : Option (Grid 11) := box17503_9_gram1463_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1463_run0_eq : (box17503_9_gram1462_left.bind (run row17503Orientation.signs 8 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8a285a9439543605254a193814381408182a0a250215053a851a890a850a891a4a94384a1a981a38193814381a0818031)) = box17503_9_gram1463_run0 := by decide +kernel

private def box17503_9_gram1463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1463_run0.bind (run row17503Orientation.signs 8 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8a285a9439543605254a193814381408182a0a250215053a851a890a850a891a4))).map Grid.toRows)
private def box17503_9_gram1463_run8 : Option (Grid 11) := box17503_9_gram1463_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1463_run8_eq : (box17503_9_gram1463_run0.bind (run row17503Orientation.signs 8 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8a285a9439543605254a193814381408182a0a250215053a851a890a850a891a4)) = box17503_9_gram1463_run8 := by decide +kernel

private def box17503_9_gram1463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1463_run8.bind (run row17503Orientation.signs 8 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8a285a9439543605254a1938143814081))).map Grid.toRows)
private def box17503_9_gram1463_run16 : Option (Grid 11) := box17503_9_gram1463_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1463_run16_eq : (box17503_9_gram1463_run8.bind (run row17503Orientation.signs 8 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8a285a9439543605254a1938143814081)) = box17503_9_gram1463_run16 := by decide +kernel

private def box17503_9_gram1463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1463_run16.bind (run row17503Orientation.signs 8 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8))).map Grid.toRows)
private def box17503_9_gram1463_run24 : Option (Grid 11) := box17503_9_gram1463_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1463_run24_eq : (box17503_9_gram1463_run16.bind (run row17503Orientation.signs 8 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8)) = box17503_9_gram1463_run24 := by decide +kernel

private def box17503_9_gram1463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1463_run24.bind (run row17503Orientation.signs 8 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943))).map Grid.toRows)
private def box17503_9_gram1463_run32 : Option (Grid 11) := box17503_9_gram1463_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1463_run32_eq : (box17503_9_gram1463_run24.bind (run row17503Orientation.signs 8 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943)) = box17503_9_gram1463_run32 := by decide +kernel

private def box17503_9_gram1463_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1463_run32.bind (run row17503Orientation.signs 8 0x80644093645390a2869265926092905292a19381438190814081a9418490))).map Grid.toRows)
private def box17503_9_gram1463_run40 : Option (Grid 11) := box17503_9_gram1463_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1463_run40_eq : (box17503_9_gram1463_run32.bind (run row17503Orientation.signs 8 0x80644093645390a2869265926092905292a19381438190814081a9418490)) = box17503_9_gram1463_run40 := by decide +kernel

private def box17503_9_gram1463_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1463_run40.bind (run row17503Orientation.signs 7 0x80644093645390a2869265926092))).map Grid.toRows)
private def box17503_9_gram1463_run48 : Option (Grid 11) := box17503_9_gram1463_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1463_run48_eq : (box17503_9_gram1463_run40.bind (run row17503Orientation.signs 7 0x80644093645390a2869265926092)) = box17503_9_gram1463_run48 := by decide +kernel

private theorem box17503_9_gram1463_run : box17503_9_gram1462_left.bind (run row17503Orientation.signs 55 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8a285a9439543605254a193814381408182a0a250215053a851a890a850a891a4a94384a1a981a38193814381a0818031) = box17503_9_gram1463_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8a285a9439543605254a193814381408182a0a250215053a851a890a850a891a4a94384a1a981a38193814381a0818031 box17503_9_gram1463_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8a285a9439543605254a193814381408182a0a250215053a851a890a850a891a4 box17503_9_gram1463_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8a285a9439543605254a1938143814081 box17503_9_gram1463_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8 box17503_9_gram1463_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943 box17503_9_gram1463_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x80644093645390a2869265926092905292a19381438190814081a9418490 box17503_9_gram1463_run40_eq (box17503_9_gram1463_run48_eq))))))

def box17503_9_gram1463 : Tree 11 := .close 55 0x80644093645390a2869265926092905292a19381438190814081a94184909180213032a993a88295a28591a4a943905292a1908182a06380321095a893a8a285a9439543605254a193814381408182a0a250215053a851a890a850a891a4a94384a1a981a38193814381a0818031
private theorem box17503_9_gram1463_checked : box17503_9_gram1463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1462_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1463_run (by decide +kernel)

private def box17503_9_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1462_right.bind (run row17503Orientation.signs 8 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a0321095a891a4a9439543605284a154a193814381a251215091a851a850a886a791a484a387a184a1a981a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1464_run0 : Option (Grid 11) := box17503_9_gram1464_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1464_run0_eq : (box17503_9_gram1462_right.bind (run row17503Orientation.signs 8 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a0321095a891a4a9439543605284a154a193814381a251215091a851a850a886a791a484a387a184a1a981a3814381a0818031)) = box17503_9_gram1464_run0 := by decide +kernel

private def box17503_9_gram1464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1464_run0.bind (run row17503Orientation.signs 8 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a0321095a891a4a9439543605284a154a193814381a251215091a851a850a886a791a4))).map Grid.toRows)
private def box17503_9_gram1464_run8 : Option (Grid 11) := box17503_9_gram1464_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1464_run8_eq : (box17503_9_gram1464_run0.bind (run row17503Orientation.signs 8 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a0321095a891a4a9439543605284a154a193814381a251215091a851a850a886a791a4)) = box17503_9_gram1464_run8 := by decide +kernel

private def box17503_9_gram1464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1464_run8.bind (run row17503Orientation.signs 8 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a0321095a891a4a9439543605284a154a19381))).map Grid.toRows)
private def box17503_9_gram1464_run16 : Option (Grid 11) := box17503_9_gram1464_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1464_run16_eq : (box17503_9_gram1464_run8.bind (run row17503Orientation.signs 8 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a0321095a891a4a9439543605284a154a19381)) = box17503_9_gram1464_run16 := by decide +kernel

private def box17503_9_gram1464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1464_run16.bind (run row17503Orientation.signs 8 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a03210))).map Grid.toRows)
private def box17503_9_gram1464_run24 : Option (Grid 11) := box17503_9_gram1464_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1464_run24_eq : (box17503_9_gram1464_run16.bind (run row17503Orientation.signs 8 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a03210)) = box17503_9_gram1464_run24 := by decide +kernel

private def box17503_9_gram1464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1464_run24.bind (run row17503Orientation.signs 8 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a285))).map Grid.toRows)
private def box17503_9_gram1464_run32 : Option (Grid 11) := box17503_9_gram1464_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1464_run32_eq : (box17503_9_gram1464_run24.bind (run row17503Orientation.signs 8 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a285)) = box17503_9_gram1464_run32 := by decide +kernel

private def box17503_9_gram1464_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1464_run32.bind (run row17503Orientation.signs 8 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3))).map Grid.toRows)
private def box17503_9_gram1464_run40 : Option (Grid 11) := box17503_9_gram1464_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1464_run40_eq : (box17503_9_gram1464_run32.bind (run row17503Orientation.signs 8 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3)) = box17503_9_gram1464_run40 := by decide +kernel

private def box17503_9_gram1464_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1464_run40.bind (run row17503Orientation.signs 7 0xa2919281a241a921a28091802180))).map Grid.toRows)
private def box17503_9_gram1464_run48 : Option (Grid 11) := box17503_9_gram1464_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1464_run48_eq : (box17503_9_gram1464_run40.bind (run row17503Orientation.signs 7 0xa2919281a241a921a28091802180)) = box17503_9_gram1464_run48 := by decide +kernel

private theorem box17503_9_gram1464_run : box17503_9_gram1462_right.bind (run row17503Orientation.signs 55 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a0321095a891a4a9439543605284a154a193814381a251215091a851a850a886a791a484a387a184a1a981a3814381a0818031) = box17503_9_gram1464_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a0321095a891a4a9439543605284a154a193814381a251215091a851a850a886a791a484a387a184a1a981a3814381a0818031 box17503_9_gram1464_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a0321095a891a4a9439543605284a154a193814381a251215091a851a850a886a791a4 box17503_9_gram1464_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a0321095a891a4a9439543605284a154a19381 box17503_9_gram1464_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a03210 box17503_9_gram1464_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a285 box17503_9_gram1464_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3 box17503_9_gram1464_run40_eq (box17503_9_gram1464_run48_eq))))))

def box17503_9_gram1464 : Tree 11 := .close 55 0xa2919281a241a921a2809180218082404230213032a84296829591a492a3a94390529081648064a995a893a8a2859285a943938143814081425182a0321095a891a4a9439543605284a154a193814381a251215091a851a850a886a791a484a387a184a1a981a3814381a0818031
private theorem box17503_9_gram1464_checked : box17503_9_gram1464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1462_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1464_run (by decide +kernel)

def box17503_9_gram1462 : Tree 11 := .split 5 0x9031938191a8504340a1 1 8 (137542440410966) box17503_9_gram1463 box17503_9_gram1464
private theorem box17503_9_gram1462_checked : box17503_9_gram1462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1458_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1462_run box17503_9_gram1462_left_eq box17503_9_gram1462_right_eq box17503_9_gram1463_checked box17503_9_gram1464_checked

def box17503_9_gram1458 : Tree 11 := .split 12 0x54a191a451a454a1a981438153a851a851a484a1a381a031 8 10 (-85348871611687) box17503_9_gram1459 box17503_9_gram1462
private theorem box17503_9_gram1458_checked : box17503_9_gram1458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1450_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1458_run box17503_9_gram1458_left_eq box17503_9_gram1458_right_eq box17503_9_gram1459_checked box17503_9_gram1462_checked

def box17503_9_gram1450 : Tree 11 := .split 1 0x8031 1 10 (160793880264098) box17503_9_gram1451 box17503_9_gram1458
private theorem box17503_9_gram1450_checked : box17503_9_gram1450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1438_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1450_run box17503_9_gram1450_left_eq box17503_9_gram1450_right_eq box17503_9_gram1451_checked box17503_9_gram1458_checked

def box17503_9_gram1438 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram1439 box17503_9_gram1450
theorem box17503_9_gram1438_checked : box17503_9_gram1438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1437_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1438_run box17503_9_gram1438_left_eq box17503_9_gram1438_right_eq box17503_9_gram1439_checked box17503_9_gram1450_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
