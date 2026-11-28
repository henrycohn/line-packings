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
private theorem box17503_9_gram1506_run : box17503_9_gram1486_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1486_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1486_right

private def box17503_9_gram1506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1486_right 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1506_left : Option (Grid 11) := box17503_9_gram1506_leftRows.map Grid.ofRows
private theorem box17503_9_gram1506_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1486_right 0 0 1 8 (125347651575098) false = box17503_9_gram1506_left := by decide +kernel

private def box17503_9_gram1506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1486_right 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1506_right : Option (Grid 11) := box17503_9_gram1506_rightRows.map Grid.ofRows
private theorem box17503_9_gram1506_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1486_right 0 0 1 8 (125347651575098) true = box17503_9_gram1506_right := by decide +kernel

private def box17503_9_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1506_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_9_gram1507_run0 : Option (Grid 11) := box17503_9_gram1507_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1507_run0_eq : (box17503_9_gram1506_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_9_gram1507_run0 := by decide +kernel

private theorem box17503_9_gram1507_run : box17503_9_gram1506_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_9_gram1507_run0 :=
  box17503_9_gram1507_run0_eq

private def box17503_9_gram1507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1507_run0 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram1507_left : Option (Grid 11) := box17503_9_gram1507_leftRows.map Grid.ofRows
private theorem box17503_9_gram1507_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1507_run0 0 0 1 10 (185942216481569) false = box17503_9_gram1507_left := by decide +kernel

private def box17503_9_gram1507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1507_run0 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram1507_right : Option (Grid 11) := box17503_9_gram1507_rightRows.map Grid.ofRows
private theorem box17503_9_gram1507_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1507_run0 0 0 1 10 (185942216481569) true = box17503_9_gram1507_right := by decide +kernel

private def box17503_9_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1507_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28551a454a182a051a4a081))).map Grid.toRows)
private def box17503_9_gram1508_run0 : Option (Grid 11) := box17503_9_gram1508_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1508_run0_eq : (box17503_9_gram1507_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28551a454a182a051a4a081)) = box17503_9_gram1508_run0 := by decide +kernel

private def box17503_9_gram1508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1508_run0.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_9_gram1508_run8 : Option (Grid 11) := box17503_9_gram1508_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1508_run8_eq : (box17503_9_gram1508_run0.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_9_gram1508_run8 := by decide +kernel

private theorem box17503_9_gram1508_run : box17503_9_gram1507_left.bind (run row17503Orientation.signs 9 0x82a0a28582a0a28551a454a182a051a4a081) = box17503_9_gram1508_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x82a0a28582a0a28551a454a182a051a4a081 box17503_9_gram1508_run0_eq (box17503_9_gram1508_run8_eq)

private def box17503_9_gram1508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1508_run8 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1508_left : Option (Grid 11) := box17503_9_gram1508_leftRows.map Grid.ofRows
private theorem box17503_9_gram1508_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1508_run8 0 0 8 10 (-60200535394216) false = box17503_9_gram1508_left := by decide +kernel

private def box17503_9_gram1508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1508_run8 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1508_right : Option (Grid 11) := box17503_9_gram1508_rightRows.map Grid.ofRows
private theorem box17503_9_gram1508_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1508_run8 0 0 8 10 (-60200535394216) true = box17503_9_gram1508_right := by decide +kernel

private def box17503_9_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1508_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_9_gram1509_run0 : Option (Grid 11) := box17503_9_gram1509_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1509_run0_eq : (box17503_9_gram1508_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_9_gram1509_run0 := by decide +kernel

private theorem box17503_9_gram1509_run : box17503_9_gram1508_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_9_gram1509_run0 :=
  box17503_9_gram1509_run0_eq

private def box17503_9_gram1509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1509_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram1509_left : Option (Grid 11) := box17503_9_gram1509_leftRows.map Grid.ofRows
private theorem box17503_9_gram1509_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1509_run0 0 0 1 8 (113152862739230) false = box17503_9_gram1509_left := by decide +kernel

private def box17503_9_gram1509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1509_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram1509_right : Option (Grid 11) := box17503_9_gram1509_rightRows.map Grid.ofRows
private theorem box17503_9_gram1509_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1509_run0 0 0 1 8 (113152862739230) true = box17503_9_gram1509_right := by decide +kernel

private def box17503_9_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1509_left.bind (run row17503Orientation.signs 8 0x312032a92198a285928591a4a9439543a93254a1a9819381438184a082a032a053a851a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1510_run0 : Option (Grid 11) := box17503_9_gram1510_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1510_run0_eq : (box17503_9_gram1509_left.bind (run row17503Orientation.signs 8 0x312032a92198a285928591a4a9439543a93254a1a9819381438184a082a032a053a851a8918484a140a1a381a0818031)) = box17503_9_gram1510_run0 := by decide +kernel

private def box17503_9_gram1510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1510_run0.bind (run row17503Orientation.signs 8 0x312032a92198a285928591a4a9439543a93254a1a9819381438184a082a032a0))).map Grid.toRows)
private def box17503_9_gram1510_run8 : Option (Grid 11) := box17503_9_gram1510_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1510_run8_eq : (box17503_9_gram1510_run0.bind (run row17503Orientation.signs 8 0x312032a92198a285928591a4a9439543a93254a1a9819381438184a082a032a0)) = box17503_9_gram1510_run8 := by decide +kernel

private def box17503_9_gram1510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1510_run8.bind (run row17503Orientation.signs 8 0x312032a92198a285928591a4a9439543))).map Grid.toRows)
private def box17503_9_gram1510_run16 : Option (Grid 11) := box17503_9_gram1510_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1510_run16_eq : (box17503_9_gram1510_run8.bind (run row17503Orientation.signs 8 0x312032a92198a285928591a4a9439543)) = box17503_9_gram1510_run16 := by decide +kernel

private theorem box17503_9_gram1510_run : box17503_9_gram1509_left.bind (run row17503Orientation.signs 24 0x312032a92198a285928591a4a9439543a93254a1a9819381438184a082a032a053a851a8918484a140a1a381a0818031) = box17503_9_gram1510_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a92198a285928591a4a9439543a93254a1a9819381438184a082a032a053a851a8918484a140a1a381a0818031 box17503_9_gram1510_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a92198a285928591a4a9439543a93254a1a9819381438184a082a032a0 box17503_9_gram1510_run8_eq (box17503_9_gram1510_run16_eq))

def box17503_9_gram1510 : Tree 11 := .close 24 0x312032a92198a285928591a4a9439543a93254a1a9819381438184a082a032a053a851a8918484a140a1a381a0818031
private theorem box17503_9_gram1510_checked : box17503_9_gram1510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1509_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1510_run (by decide +kernel)

private def box17503_9_gram1511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1509_right.bind (run row17503Orientation.signs 8 0x809490a290529285a943954354a1a98193814381408153a851a850a8918484a1a381))).map Grid.toRows)
private def box17503_9_gram1511_run0 : Option (Grid 11) := box17503_9_gram1511_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1511_run0_eq : (box17503_9_gram1509_right.bind (run row17503Orientation.signs 8 0x809490a290529285a943954354a1a98193814381408153a851a850a8918484a1a381)) = box17503_9_gram1511_run0 := by decide +kernel

private def box17503_9_gram1511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1511_run0.bind (run row17503Orientation.signs 8 0x809490a290529285a943954354a1a9819381))).map Grid.toRows)
private def box17503_9_gram1511_run8 : Option (Grid 11) := box17503_9_gram1511_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1511_run8_eq : (box17503_9_gram1511_run0.bind (run row17503Orientation.signs 8 0x809490a290529285a943954354a1a9819381)) = box17503_9_gram1511_run8 := by decide +kernel

private def box17503_9_gram1511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1511_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram1511_run16 : Option (Grid 11) := box17503_9_gram1511_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1511_run16_eq : (box17503_9_gram1511_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram1511_run16 := by decide +kernel

private theorem box17503_9_gram1511_run : box17503_9_gram1509_right.bind (run row17503Orientation.signs 17 0x809490a290529285a943954354a1a98193814381408153a851a850a8918484a1a381) = box17503_9_gram1511_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a290529285a943954354a1a98193814381408153a851a850a8918484a1a381 box17503_9_gram1511_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a290529285a943954354a1a9819381 box17503_9_gram1511_run8_eq (box17503_9_gram1511_run16_eq))

def box17503_9_gram1511 : Tree 11 := .close 17 0x809490a290529285a943954354a1a98193814381408153a851a850a8918484a1a381
private theorem box17503_9_gram1511_checked : box17503_9_gram1511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1509_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1511_run (by decide +kernel)

def box17503_9_gram1509 : Tree 11 := .split 1 0xa285 1 8 (113152862739230) box17503_9_gram1510 box17503_9_gram1511
private theorem box17503_9_gram1509_checked : box17503_9_gram1509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1508_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1509_run box17503_9_gram1509_left_eq box17503_9_gram1509_right_eq box17503_9_gram1510_checked box17503_9_gram1511_checked

private def box17503_9_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1508_right.bind (run row17503Orientation.signs 8 0xa9419180a92091a490a4a980a92090529081a285928591849084954354a193814381904184a082a0431053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1512_run0 : Option (Grid 11) := box17503_9_gram1512_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1512_run0_eq : (box17503_9_gram1508_right.bind (run row17503Orientation.signs 8 0xa9419180a92091a490a4a980a92090529081a285928591849084954354a193814381904184a082a0431053a851a850a8918484a140a1a381a081)) = box17503_9_gram1512_run0 := by decide +kernel

private def box17503_9_gram1512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1512_run0.bind (run row17503Orientation.signs 8 0xa9419180a92091a490a4a980a92090529081a285928591849084954354a193814381904184a082a04310))).map Grid.toRows)
private def box17503_9_gram1512_run8 : Option (Grid 11) := box17503_9_gram1512_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1512_run8_eq : (box17503_9_gram1512_run0.bind (run row17503Orientation.signs 8 0xa9419180a92091a490a4a980a92090529081a285928591849084954354a193814381904184a082a04310)) = box17503_9_gram1512_run8 := by decide +kernel

private def box17503_9_gram1512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1512_run8.bind (run row17503Orientation.signs 8 0xa9419180a92091a490a4a980a92090529081a285928591849084))).map Grid.toRows)
private def box17503_9_gram1512_run16 : Option (Grid 11) := box17503_9_gram1512_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1512_run16_eq : (box17503_9_gram1512_run8.bind (run row17503Orientation.signs 8 0xa9419180a92091a490a4a980a92090529081a285928591849084)) = box17503_9_gram1512_run16 := by decide +kernel

private def box17503_9_gram1512_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1512_run16.bind (run row17503Orientation.signs 5 0xa9419180a92091a490a4))).map Grid.toRows)
private def box17503_9_gram1512_run24 : Option (Grid 11) := box17503_9_gram1512_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1512_run24_eq : (box17503_9_gram1512_run16.bind (run row17503Orientation.signs 5 0xa9419180a92091a490a4)) = box17503_9_gram1512_run24 := by decide +kernel

private theorem box17503_9_gram1512_run : box17503_9_gram1508_right.bind (run row17503Orientation.signs 29 0xa9419180a92091a490a4a980a92090529081a285928591849084954354a193814381904184a082a0431053a851a850a8918484a140a1a381a081) = box17503_9_gram1512_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa9419180a92091a490a4a980a92090529081a285928591849084954354a193814381904184a082a0431053a851a850a8918484a140a1a381a081 box17503_9_gram1512_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa9419180a92091a490a4a980a92090529081a285928591849084954354a193814381904184a082a04310 box17503_9_gram1512_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa9419180a92091a490a4a980a92090529081a285928591849084 box17503_9_gram1512_run16_eq (box17503_9_gram1512_run24_eq)))

def box17503_9_gram1512 : Tree 11 := .close 29 0xa9419180a92091a490a4a980a92090529081a285928591849084954354a193814381904184a082a0431053a851a850a8918484a140a1a381a081
private theorem box17503_9_gram1512_checked : box17503_9_gram1512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1508_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1512_run (by decide +kernel)

def box17503_9_gram1508 : Tree 11 := .split 9 0x82a0a28582a0a28551a454a182a051a4a081 8 10 (-60200535394216) box17503_9_gram1509 box17503_9_gram1512
private theorem box17503_9_gram1508_checked : box17503_9_gram1508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1507_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1508_run box17503_9_gram1508_left_eq box17503_9_gram1508_right_eq box17503_9_gram1509_checked box17503_9_gram1512_checked

private def box17503_9_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1507_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a482a040a1a041))).map Grid.toRows)
private def box17503_9_gram1513_run0 : Option (Grid 11) := box17503_9_gram1513_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1513_run0_eq : (box17503_9_gram1507_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a482a040a1a041)) = box17503_9_gram1513_run0 := by decide +kernel

private theorem box17503_9_gram1513_run : box17503_9_gram1507_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a482a040a1a041) = box17503_9_gram1513_run0 :=
  box17503_9_gram1513_run0_eq

private def box17503_9_gram1513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1513_run0 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1513_left : Option (Grid 11) := box17503_9_gram1513_leftRows.map Grid.ofRows
private theorem box17503_9_gram1513_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1513_run0 0 0 8 10 (-60200535394216) false = box17503_9_gram1513_left := by decide +kernel

private def box17503_9_gram1513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1513_run0 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1513_right : Option (Grid 11) := box17503_9_gram1513_rightRows.map Grid.ofRows
private theorem box17503_9_gram1513_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1513_run0 0 0 8 10 (-60200535394216) true = box17503_9_gram1513_right := by decide +kernel

private def box17503_9_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1513_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a981605250a8a28591a484a1))).map Grid.toRows)
private def box17503_9_gram1514_run0 : Option (Grid 11) := box17503_9_gram1514_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1514_run0_eq : (box17503_9_gram1513_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a981605250a8a28591a484a1)) = box17503_9_gram1514_run0 := by decide +kernel

private def box17503_9_gram1514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1514_run0.bind (run row17503Orientation.signs 3 0x91a4a98191a4))).map Grid.toRows)
private def box17503_9_gram1514_run8 : Option (Grid 11) := box17503_9_gram1514_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1514_run8_eq : (box17503_9_gram1514_run0.bind (run row17503Orientation.signs 3 0x91a4a98191a4)) = box17503_9_gram1514_run8 := by decide +kernel

private theorem box17503_9_gram1514_run : box17503_9_gram1513_left.bind (run row17503Orientation.signs 11 0x91a4a98191a4a98191a4a981605250a8a28591a484a1) = box17503_9_gram1514_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a4a98191a4a98191a4a981605250a8a28591a484a1 box17503_9_gram1514_run0_eq (box17503_9_gram1514_run8_eq)

private def box17503_9_gram1514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1514_run8 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram1514_left : Option (Grid 11) := box17503_9_gram1514_leftRows.map Grid.ofRows
private theorem box17503_9_gram1514_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1514_run8 0 0 1 8 (113152862739230) false = box17503_9_gram1514_left := by decide +kernel

private def box17503_9_gram1514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1514_run8 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram1514_right : Option (Grid 11) := box17503_9_gram1514_rightRows.map Grid.ofRows
private theorem box17503_9_gram1514_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1514_run8 0 0 1 8 (113152862739230) true = box17503_9_gram1514_right := by decide +kernel

private def box17503_9_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1514_left.bind (run row17503Orientation.signs 8 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a285928591a495a3a9439062938143819081408182a032a053a850a886a79184908487a3908387a184a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1515_run0 : Option (Grid 11) := box17503_9_gram1515_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1515_run0_eq : (box17503_9_gram1514_left.bind (run row17503Orientation.signs 8 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a285928591a495a3a9439062938143819081408182a032a053a850a886a79184908487a3908387a184a140a1a3819381a0818031)) = box17503_9_gram1515_run0 := by decide +kernel

private def box17503_9_gram1515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1515_run0.bind (run row17503Orientation.signs 8 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a285928591a495a3a9439062938143819081408182a032a053a850a886a79184908487a3))).map Grid.toRows)
private def box17503_9_gram1515_run8 : Option (Grid 11) := box17503_9_gram1515_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1515_run8_eq : (box17503_9_gram1515_run0.bind (run row17503Orientation.signs 8 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a285928591a495a3a9439062938143819081408182a032a053a850a886a79184908487a3)) = box17503_9_gram1515_run8 := by decide +kernel

private def box17503_9_gram1515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1515_run8.bind (run row17503Orientation.signs 8 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a285928591a495a3a94390629381438190814081))).map Grid.toRows)
private def box17503_9_gram1515_run16 : Option (Grid 11) := box17503_9_gram1515_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1515_run16_eq : (box17503_9_gram1515_run8.bind (run row17503Orientation.signs 8 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a285928591a495a3a94390629381438190814081)) = box17503_9_gram1515_run16 := by decide +kernel

private def box17503_9_gram1515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1515_run16.bind (run row17503Orientation.signs 8 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a2859285))).map Grid.toRows)
private def box17503_9_gram1515_run24 : Option (Grid 11) := box17503_9_gram1515_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1515_run24_eq : (box17503_9_gram1515_run16.bind (run row17503Orientation.signs 8 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a2859285)) = box17503_9_gram1515_run24 := by decide +kernel

private def box17503_9_gram1515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1515_run24.bind (run row17503Orientation.signs 8 0x6094409393a290a2a092905260529081a921a3216480))).map Grid.toRows)
private def box17503_9_gram1515_run32 : Option (Grid 11) := box17503_9_gram1515_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1515_run32_eq : (box17503_9_gram1515_run24.bind (run row17503Orientation.signs 8 0x6094409393a290a2a092905260529081a921a3216480)) = box17503_9_gram1515_run32 := by decide +kernel

private def box17503_9_gram1515_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1515_run32.bind (run row17503Orientation.signs 3 0x6094409393a2))).map Grid.toRows)
private def box17503_9_gram1515_run40 : Option (Grid 11) := box17503_9_gram1515_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1515_run40_eq : (box17503_9_gram1515_run32.bind (run row17503Orientation.signs 3 0x6094409393a2)) = box17503_9_gram1515_run40 := by decide +kernel

private theorem box17503_9_gram1515_run : box17503_9_gram1514_left.bind (run row17503Orientation.signs 43 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a285928591a495a3a9439062938143819081408182a032a053a850a886a79184908487a3908387a184a140a1a3819381a0818031) = box17503_9_gram1515_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a285928591a495a3a9439062938143819081408182a032a053a850a886a79184908487a3908387a184a140a1a3819381a0818031 box17503_9_gram1515_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a285928591a495a3a9439062938143819081408182a032a053a850a886a79184908487a3 box17503_9_gram1515_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a285928591a495a3a94390629381438190814081 box17503_9_gram1515_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a2859285 box17503_9_gram1515_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x6094409393a290a2a092905260529081a921a3216480 box17503_9_gram1515_run32_eq (box17503_9_gram1515_run40_eq)))))

def box17503_9_gram1515 : Tree 11 := .close 43 0x6094409393a290a2a092905260529081a921a321648032802130a92032a993a892a8a285928591a495a3a9439062938143819081408182a032a053a850a886a79184908487a3908387a184a140a1a3819381a0818031
private theorem box17503_9_gram1515_checked : box17503_9_gram1515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1514_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1515_run (by decide +kernel)

private def box17503_9_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1514_right.bind (run row17503Orientation.signs 8 0x432032a993a8429692a3a94343814081648093a886a7a94387a184a1a38193814381))).map Grid.toRows)
private def box17503_9_gram1516_run0 : Option (Grid 11) := box17503_9_gram1516_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1516_run0_eq : (box17503_9_gram1514_right.bind (run row17503Orientation.signs 8 0x432032a993a8429692a3a94343814081648093a886a7a94387a184a1a38193814381)) = box17503_9_gram1516_run0 := by decide +kernel

private def box17503_9_gram1516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1516_run0.bind (run row17503Orientation.signs 8 0x432032a993a8429692a3a943438140816480))).map Grid.toRows)
private def box17503_9_gram1516_run8 : Option (Grid 11) := box17503_9_gram1516_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1516_run8_eq : (box17503_9_gram1516_run0.bind (run row17503Orientation.signs 8 0x432032a993a8429692a3a943438140816480)) = box17503_9_gram1516_run8 := by decide +kernel

private def box17503_9_gram1516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1516_run8.bind (run row17503Orientation.signs 1 0x4320))).map Grid.toRows)
private def box17503_9_gram1516_run16 : Option (Grid 11) := box17503_9_gram1516_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1516_run16_eq : (box17503_9_gram1516_run8.bind (run row17503Orientation.signs 1 0x4320)) = box17503_9_gram1516_run16 := by decide +kernel

private theorem box17503_9_gram1516_run : box17503_9_gram1514_right.bind (run row17503Orientation.signs 17 0x432032a993a8429692a3a94343814081648093a886a7a94387a184a1a38193814381) = box17503_9_gram1516_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x432032a993a8429692a3a94343814081648093a886a7a94387a184a1a38193814381 box17503_9_gram1516_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x432032a993a8429692a3a943438140816480 box17503_9_gram1516_run8_eq (box17503_9_gram1516_run16_eq))

def box17503_9_gram1516 : Tree 11 := .close 17 0x432032a993a8429692a3a94343814081648093a886a7a94387a184a1a38193814381
private theorem box17503_9_gram1516_checked : box17503_9_gram1516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1514_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1516_run (by decide +kernel)

def box17503_9_gram1514 : Tree 11 := .split 11 0x91a4a98191a4a98191a4a981605250a8a28591a484a1 1 8 (113152862739230) box17503_9_gram1515 box17503_9_gram1516
private theorem box17503_9_gram1514_checked : box17503_9_gram1514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1513_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1514_run box17503_9_gram1514_left_eq box17503_9_gram1514_right_eq box17503_9_gram1515_checked box17503_9_gram1516_checked

private def box17503_9_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1513_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_9_gram1517_run0 : Option (Grid 11) := box17503_9_gram1517_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1517_run0_eq : (box17503_9_gram1513_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_9_gram1517_run0 := by decide +kernel

private theorem box17503_9_gram1517_run : box17503_9_gram1513_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_9_gram1517_run0 :=
  box17503_9_gram1517_run0_eq

private def box17503_9_gram1517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1517_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram1517_left : Option (Grid 11) := box17503_9_gram1517_leftRows.map Grid.ofRows
private theorem box17503_9_gram1517_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1517_run0 0 0 1 8 (113152862739230) false = box17503_9_gram1517_left := by decide +kernel

private def box17503_9_gram1517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1517_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram1517_right : Option (Grid 11) := box17503_9_gram1517_rightRows.map Grid.ofRows
private theorem box17503_9_gram1517_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1517_run0 0 0 1 8 (113152862739230) true = box17503_9_gram1517_right := by decide +kernel

private def box17503_9_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1517_left.bind (run row17503Orientation.signs 8 0x82a992a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1518_run0 : Option (Grid 11) := box17503_9_gram1518_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1518_run0_eq : (box17503_9_gram1517_left.bind (run row17503Orientation.signs 8 0x82a992a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031)) = box17503_9_gram1518_run0 := by decide +kernel

private def box17503_9_gram1518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1518_run0.bind (run row17503Orientation.signs 8 0x82a992a8a28592a3a943a98193814381))).map Grid.toRows)
private def box17503_9_gram1518_run8 : Option (Grid 11) := box17503_9_gram1518_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1518_run8_eq : (box17503_9_gram1518_run0.bind (run row17503Orientation.signs 8 0x82a992a8a28592a3a943a98193814381)) = box17503_9_gram1518_run8 := by decide +kernel

private theorem box17503_9_gram1518_run : box17503_9_gram1517_left.bind (run row17503Orientation.signs 16 0x82a992a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031) = box17503_9_gram1518_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a992a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031 box17503_9_gram1518_run0_eq (box17503_9_gram1518_run8_eq)

def box17503_9_gram1518 : Tree 11 := .close 16 0x82a992a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031
private theorem box17503_9_gram1518_checked : box17503_9_gram1518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1517_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1518_run (by decide +kernel)

private def box17503_9_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1517_right.bind (run row17503Orientation.signs 8 0x809490a2905292a8a285928595a3a943a9819381438182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1519_run0 : Option (Grid 11) := box17503_9_gram1519_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1519_run0_eq : (box17503_9_gram1517_right.bind (run row17503Orientation.signs 8 0x809490a2905292a8a285928595a3a943a9819381438182a053a850a8918484a1a381a0818031)) = box17503_9_gram1519_run0 := by decide +kernel

private def box17503_9_gram1519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1519_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a8a285928595a3a943a98193814381))).map Grid.toRows)
private def box17503_9_gram1519_run8 : Option (Grid 11) := box17503_9_gram1519_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1519_run8_eq : (box17503_9_gram1519_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a8a285928595a3a943a98193814381)) = box17503_9_gram1519_run8 := by decide +kernel

private def box17503_9_gram1519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1519_run8.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_9_gram1519_run16 : Option (Grid 11) := box17503_9_gram1519_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1519_run16_eq : (box17503_9_gram1519_run8.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_9_gram1519_run16 := by decide +kernel

private theorem box17503_9_gram1519_run : box17503_9_gram1517_right.bind (run row17503Orientation.signs 19 0x809490a2905292a8a285928595a3a943a9819381438182a053a850a8918484a1a381a0818031) = box17503_9_gram1519_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a8a285928595a3a943a9819381438182a053a850a8918484a1a381a0818031 box17503_9_gram1519_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a8a285928595a3a943a98193814381 box17503_9_gram1519_run8_eq (box17503_9_gram1519_run16_eq))

def box17503_9_gram1519 : Tree 11 := .close 19 0x809490a2905292a8a285928595a3a943a9819381438182a053a850a8918484a1a381a0818031
private theorem box17503_9_gram1519_checked : box17503_9_gram1519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1517_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1519_run (by decide +kernel)

def box17503_9_gram1517 : Tree 11 := .split 1 0xa285 1 8 (113152862739230) box17503_9_gram1518 box17503_9_gram1519
private theorem box17503_9_gram1517_checked : box17503_9_gram1517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1513_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1517_run box17503_9_gram1517_left_eq box17503_9_gram1517_right_eq box17503_9_gram1518_checked box17503_9_gram1519_checked

def box17503_9_gram1513 : Tree 11 := .split 8 0x82a0a28582a0a28550a482a040a1a041 8 10 (-60200535394216) box17503_9_gram1514 box17503_9_gram1517
private theorem box17503_9_gram1513_checked : box17503_9_gram1513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1507_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1513_run box17503_9_gram1513_left_eq box17503_9_gram1513_right_eq box17503_9_gram1514_checked box17503_9_gram1517_checked

def box17503_9_gram1507 : Tree 11 := .split 2 0xa0818031 1 10 (185942216481569) box17503_9_gram1508 box17503_9_gram1513
private theorem box17503_9_gram1507_checked : box17503_9_gram1507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1506_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1507_run box17503_9_gram1507_left_eq box17503_9_gram1507_right_eq box17503_9_gram1508_checked box17503_9_gram1513_checked

private def box17503_9_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1506_right.bind (run row17503Orientation.signs 2 0x91a48031))).map Grid.toRows)
private def box17503_9_gram1520_run0 : Option (Grid 11) := box17503_9_gram1520_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1520_run0_eq : (box17503_9_gram1506_right.bind (run row17503Orientation.signs 2 0x91a48031)) = box17503_9_gram1520_run0 := by decide +kernel

private theorem box17503_9_gram1520_run : box17503_9_gram1506_right.bind (run row17503Orientation.signs 2 0x91a48031) = box17503_9_gram1520_run0 :=
  box17503_9_gram1520_run0_eq

private def box17503_9_gram1520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1520_run0 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram1520_left : Option (Grid 11) := box17503_9_gram1520_leftRows.map Grid.ofRows
private theorem box17503_9_gram1520_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1520_run0 0 0 1 10 (185942216481569) false = box17503_9_gram1520_left := by decide +kernel

private def box17503_9_gram1520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1520_run0 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram1520_right : Option (Grid 11) := box17503_9_gram1520_rightRows.map Grid.ofRows
private theorem box17503_9_gram1520_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1520_run0 0 0 1 10 (185942216481569) true = box17503_9_gram1520_right := by decide +kernel

private def box17503_9_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1520_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a031))).map Grid.toRows)
private def box17503_9_gram1521_run0 : Option (Grid 11) := box17503_9_gram1521_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1521_run0_eq : (box17503_9_gram1520_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a031)) = box17503_9_gram1521_run0 := by decide +kernel

private theorem box17503_9_gram1521_run : box17503_9_gram1520_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a031) = box17503_9_gram1521_run0 :=
  box17503_9_gram1521_run0_eq

private def box17503_9_gram1521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1521_run0 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1521_left : Option (Grid 11) := box17503_9_gram1521_leftRows.map Grid.ofRows
private theorem box17503_9_gram1521_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1521_run0 0 0 8 10 (-60200535394216) false = box17503_9_gram1521_left := by decide +kernel

private def box17503_9_gram1521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1521_run0 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1521_right : Option (Grid 11) := box17503_9_gram1521_rightRows.map Grid.ofRows
private theorem box17503_9_gram1521_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1521_run0 0 0 8 10 (-60200535394216) true = box17503_9_gram1521_right := by decide +kernel

private def box17503_9_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1521_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94384a1438193a884a3a943438187a384a3504354a193814381a371a94153a891a851a891a490a4718387a184a140a1a981a381))).map Grid.toRows)
private def box17503_9_gram1522_run0 : Option (Grid 11) := box17503_9_gram1522_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1522_run0_eq : (box17503_9_gram1521_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94384a1438193a884a3a943438187a384a3504354a193814381a371a94153a891a851a891a490a4718387a184a140a1a981a381)) = box17503_9_gram1522_run0 := by decide +kernel

private def box17503_9_gram1522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1522_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94384a1438193a884a3a943438187a384a3504354a193814381a371a94153a891a851a8))).map Grid.toRows)
private def box17503_9_gram1522_run8 : Option (Grid 11) := box17503_9_gram1522_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1522_run8_eq : (box17503_9_gram1522_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94384a1438193a884a3a943438187a384a3504354a193814381a371a94153a891a851a8)) = box17503_9_gram1522_run8 := by decide +kernel

private def box17503_9_gram1522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1522_run8.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94384a1438193a884a3a943438187a384a35043))).map Grid.toRows)
private def box17503_9_gram1522_run16 : Option (Grid 11) := box17503_9_gram1522_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1522_run16_eq : (box17503_9_gram1522_run8.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94384a1438193a884a3a943438187a384a35043)) = box17503_9_gram1522_run16 := by decide +kernel

private def box17503_9_gram1522_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1522_run16.bind (run row17503Orientation.signs 5 0x93a8a94393a8a94384a1))).map Grid.toRows)
private def box17503_9_gram1522_run24 : Option (Grid 11) := box17503_9_gram1522_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1522_run24_eq : (box17503_9_gram1522_run16.bind (run row17503Orientation.signs 5 0x93a8a94393a8a94384a1)) = box17503_9_gram1522_run24 := by decide +kernel

private theorem box17503_9_gram1522_run : box17503_9_gram1521_left.bind (run row17503Orientation.signs 29 0x93a8a94393a8a94384a1438193a884a3a943438187a384a3504354a193814381a371a94153a891a851a891a490a4718387a184a140a1a981a381) = box17503_9_gram1522_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x93a8a94393a8a94384a1438193a884a3a943438187a384a3504354a193814381a371a94153a891a851a891a490a4718387a184a140a1a981a381 box17503_9_gram1522_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x93a8a94393a8a94384a1438193a884a3a943438187a384a3504354a193814381a371a94153a891a851a8 box17503_9_gram1522_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x93a8a94393a8a94384a1438193a884a3a943438187a384a35043 box17503_9_gram1522_run16_eq (box17503_9_gram1522_run24_eq)))

private def box17503_9_gram1522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1522_run24 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1522_left : Option (Grid 11) := box17503_9_gram1522_leftRows.map Grid.ofRows
private theorem box17503_9_gram1522_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1522_run24 0 0 1 8 (137542440410966) false = box17503_9_gram1522_left := by decide +kernel

private def box17503_9_gram1522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1522_run24 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1522_right : Option (Grid 11) := box17503_9_gram1522_rightRows.map Grid.ofRows
private theorem box17503_9_gram1522_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1522_run24 0 0 1 8 (137542440410966) true = box17503_9_gram1522_right := by decide +kernel

private def box17503_9_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1522_left.bind (run row17503Orientation.signs 8 0x312032a921988295a285928591a482a095a893a8a285a943438182a0a25050a895a384a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1523_run0 : Option (Grid 11) := box17503_9_gram1523_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1523_run0_eq : (box17503_9_gram1522_left.bind (run row17503Orientation.signs 8 0x312032a921988295a285928591a482a095a893a8a285a943438182a0a25050a895a384a1a381a0818031)) = box17503_9_gram1523_run0 := by decide +kernel

private def box17503_9_gram1523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1523_run0.bind (run row17503Orientation.signs 8 0x312032a921988295a285928591a482a095a893a8a285a9434381))).map Grid.toRows)
private def box17503_9_gram1523_run8 : Option (Grid 11) := box17503_9_gram1523_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1523_run8_eq : (box17503_9_gram1523_run0.bind (run row17503Orientation.signs 8 0x312032a921988295a285928591a482a095a893a8a285a9434381)) = box17503_9_gram1523_run8 := by decide +kernel

private def box17503_9_gram1523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1523_run8.bind (run row17503Orientation.signs 5 0x312032a921988295a285))).map Grid.toRows)
private def box17503_9_gram1523_run16 : Option (Grid 11) := box17503_9_gram1523_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1523_run16_eq : (box17503_9_gram1523_run8.bind (run row17503Orientation.signs 5 0x312032a921988295a285)) = box17503_9_gram1523_run16 := by decide +kernel

private theorem box17503_9_gram1523_run : box17503_9_gram1522_left.bind (run row17503Orientation.signs 21 0x312032a921988295a285928591a482a095a893a8a285a943438182a0a25050a895a384a1a381a0818031) = box17503_9_gram1523_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a921988295a285928591a482a095a893a8a285a943438182a0a25050a895a384a1a381a0818031 box17503_9_gram1523_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921988295a285928591a482a095a893a8a285a9434381 box17503_9_gram1523_run8_eq (box17503_9_gram1523_run16_eq))

def box17503_9_gram1523 : Tree 11 := .close 21 0x312032a921988295a285928591a482a095a893a8a285a943438182a0a25050a895a384a1a381a0818031
private theorem box17503_9_gram1523_checked : box17503_9_gram1523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1522_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1523_run (by decide +kernel)

private def box17503_9_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1522_right.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381a37192719231215097a895a893a853a891a851a850a891a451a495a354a37183a94387a184a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1524_run0 : Option (Grid 11) := box17503_9_gram1524_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1524_run0_eq : (box17503_9_gram1522_right.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381a37192719231215097a895a893a853a891a851a850a891a451a495a354a37183a94387a184a140a1a3814381a0818031)) = box17503_9_gram1524_run0 := by decide +kernel

private def box17503_9_gram1524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1524_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381a37192719231215097a895a893a853a891a851a850a891a451a495a354a37183))).map Grid.toRows)
private def box17503_9_gram1524_run8 : Option (Grid 11) := box17503_9_gram1524_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1524_run8_eq : (box17503_9_gram1524_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381a37192719231215097a895a893a853a891a851a850a891a451a495a354a37183)) = box17503_9_gram1524_run8 := by decide +kernel

private def box17503_9_gram1524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1524_run8.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381a37192719231215097a895a893a853a8))).map Grid.toRows)
private def box17503_9_gram1524_run16 : Option (Grid 11) := box17503_9_gram1524_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1524_run16_eq : (box17503_9_gram1524_run8.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381a37192719231215097a895a893a853a8)) = box17503_9_gram1524_run16 := by decide +kernel

private def box17503_9_gram1524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1524_run16.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381))).map Grid.toRows)
private def box17503_9_gram1524_run24 : Option (Grid 11) := box17503_9_gram1524_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1524_run24_eq : (box17503_9_gram1524_run16.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381)) = box17503_9_gram1524_run24 := by decide +kernel

private def box17503_9_gram1524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1524_run24.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253a9434381a25184902130321093a8))).map Grid.toRows)
private def box17503_9_gram1524_run32 : Option (Grid 11) := box17503_9_gram1524_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1524_run32_eq : (box17503_9_gram1524_run24.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253a9434381a25184902130321093a8)) = box17503_9_gram1524_run32 := by decide +kernel

private def box17503_9_gram1524_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1524_run32.bind (run row17503Orientation.signs 6 0x321032a8219882a582a3a293))).map Grid.toRows)
private def box17503_9_gram1524_run40 : Option (Grid 11) := box17503_9_gram1524_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1524_run40_eq : (box17503_9_gram1524_run32.bind (run row17503Orientation.signs 6 0x321032a8219882a582a3a293)) = box17503_9_gram1524_run40 := by decide +kernel

private theorem box17503_9_gram1524_run : box17503_9_gram1522_right.bind (run row17503Orientation.signs 46 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381a37192719231215097a895a893a853a891a851a850a891a451a495a354a37183a94387a184a140a1a3814381a0818031) = box17503_9_gram1524_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381a37192719231215097a895a893a853a891a851a850a891a451a495a354a37183a94387a184a140a1a3814381a0818031 box17503_9_gram1524_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381a37192719231215097a895a893a853a891a851a850a891a451a495a354a37183 box17503_9_gram1524_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381a37192719231215097a895a893a853a8 box17503_9_gram1524_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381 box17503_9_gram1524_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a8219882a582a3a293a253a9434381a25184902130321093a8 box17503_9_gram1524_run32_eq (box17503_9_gram1524_run40_eq)))))

def box17503_9_gram1524 : Tree 11 := .close 46 0x321032a8219882a582a3a293a253a9434381a25184902130321093a853a8329591a451a454a3a94390524381a37192719231215097a895a893a853a891a851a850a891a451a495a354a37183a94387a184a140a1a3814381a0818031
private theorem box17503_9_gram1524_checked : box17503_9_gram1524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1522_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1524_run (by decide +kernel)

def box17503_9_gram1522 : Tree 11 := .split 29 0x93a8a94393a8a94384a1438193a884a3a943438187a384a3504354a193814381a371a94153a891a851a891a490a4718387a184a140a1a981a381 1 8 (137542440410966) box17503_9_gram1523 box17503_9_gram1524
private theorem box17503_9_gram1522_checked : box17503_9_gram1522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1521_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1522_run box17503_9_gram1522_left_eq box17503_9_gram1522_right_eq box17503_9_gram1523_checked box17503_9_gram1524_checked

private def box17503_9_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1521_right.bind (run row17503Orientation.signs 4 0x91a484a1a98184a0))).map Grid.toRows)
private def box17503_9_gram1525_run0 : Option (Grid 11) := box17503_9_gram1525_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1525_run0_eq : (box17503_9_gram1521_right.bind (run row17503Orientation.signs 4 0x91a484a1a98184a0)) = box17503_9_gram1525_run0 := by decide +kernel

private theorem box17503_9_gram1525_run : box17503_9_gram1521_right.bind (run row17503Orientation.signs 4 0x91a484a1a98184a0) = box17503_9_gram1525_run0 :=
  box17503_9_gram1525_run0_eq

private def box17503_9_gram1525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1525_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1525_left : Option (Grid 11) := box17503_9_gram1525_leftRows.map Grid.ofRows
private theorem box17503_9_gram1525_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1525_run0 0 0 1 8 (137542440410966) false = box17503_9_gram1525_left := by decide +kernel

private def box17503_9_gram1525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1525_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1525_right : Option (Grid 11) := box17503_9_gram1525_rightRows.map Grid.ofRows
private theorem box17503_9_gram1525_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1525_run0 0 0 1 8 (137542440410966) true = box17503_9_gram1525_right := by decide +kernel

private def box17503_9_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1525_left.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a943954354a1a981938143814081a25153a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1526_run0 : Option (Grid 11) := box17503_9_gram1526_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1526_run0_eq : (box17503_9_gram1525_left.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a943954354a1a981938143814081a25153a851a850a8918484a1a381a0818031)) = box17503_9_gram1526_run0 := by decide +kernel

private def box17503_9_gram1526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1526_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a943954354a1a981938143814081a251))).map Grid.toRows)
private def box17503_9_gram1526_run8 : Option (Grid 11) := box17503_9_gram1526_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1526_run8_eq : (box17503_9_gram1526_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a943954354a1a981938143814081a251)) = box17503_9_gram1526_run8 := by decide +kernel

private def box17503_9_gram1526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1526_run8.bind (run row17503Orientation.signs 5 0x80949052928582a095a8))).map Grid.toRows)
private def box17503_9_gram1526_run16 : Option (Grid 11) := box17503_9_gram1526_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1526_run16_eq : (box17503_9_gram1526_run8.bind (run row17503Orientation.signs 5 0x80949052928582a095a8)) = box17503_9_gram1526_run16 := by decide +kernel

private theorem box17503_9_gram1526_run : box17503_9_gram1525_left.bind (run row17503Orientation.signs 21 0x80949052928582a095a8a943954354a1a981938143814081a25153a851a850a8918484a1a381a0818031) = box17503_9_gram1526_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x80949052928582a095a8a943954354a1a981938143814081a25153a851a850a8918484a1a381a0818031 box17503_9_gram1526_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x80949052928582a095a8a943954354a1a981938143814081a251 box17503_9_gram1526_run8_eq (box17503_9_gram1526_run16_eq))

def box17503_9_gram1526 : Tree 11 := .close 21 0x80949052928582a095a8a943954354a1a981938143814081a25153a851a850a8918484a1a381a0818031
private theorem box17503_9_gram1526_checked : box17503_9_gram1526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1525_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1526_run (by decide +kernel)

private def box17503_9_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1525_right.bind (run row17503Orientation.signs 8 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a095a893a892a3a943954354a14381a2519031215093a853a891a851a850a8a94384a150a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1527_run0 : Option (Grid 11) := box17503_9_gram1527_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1527_run0_eq : (box17503_9_gram1525_right.bind (run row17503Orientation.signs 8 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a095a893a892a3a943954354a14381a2519031215093a853a891a851a850a8a94384a150a1a981a38193814381a0818031)) = box17503_9_gram1527_run0 := by decide +kernel

private def box17503_9_gram1527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1527_run0.bind (run row17503Orientation.signs 8 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a095a893a892a3a943954354a14381a2519031215093a853a891a851a850a8a943))).map Grid.toRows)
private def box17503_9_gram1527_run8 : Option (Grid 11) := box17503_9_gram1527_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1527_run8_eq : (box17503_9_gram1527_run0.bind (run row17503Orientation.signs 8 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a095a893a892a3a943954354a14381a2519031215093a853a891a851a850a8a943)) = box17503_9_gram1527_run8 := by decide +kernel

private def box17503_9_gram1527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1527_run8.bind (run row17503Orientation.signs 8 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a095a893a892a3a943954354a14381a251))).map Grid.toRows)
private def box17503_9_gram1527_run16 : Option (Grid 11) := box17503_9_gram1527_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1527_run16_eq : (box17503_9_gram1527_run8.bind (run row17503Orientation.signs 8 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a095a893a892a3a943954354a14381a251)) = box17503_9_gram1527_run16 := by decide +kernel

private def box17503_9_gram1527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1527_run16.bind (run row17503Orientation.signs 8 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a0))).map Grid.toRows)
private def box17503_9_gram1527_run24 : Option (Grid 11) := box17503_9_gram1527_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1527_run24_eq : (box17503_9_gram1527_run16.bind (run row17503Orientation.signs 8 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a0)) = box17503_9_gram1527_run24 := by decide +kernel

private def box17503_9_gram1527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1527_run24.bind (run row17503Orientation.signs 8 0xa932a921a28091802130321082a932a990a8a298))).map Grid.toRows)
private def box17503_9_gram1527_run32 : Option (Grid 11) := box17503_9_gram1527_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1527_run32_eq : (box17503_9_gram1527_run24.bind (run row17503Orientation.signs 8 0xa932a921a28091802130321082a932a990a8a298)) = box17503_9_gram1527_run32 := by decide +kernel

private def box17503_9_gram1527_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1527_run32.bind (run row17503Orientation.signs 2 0xa932a921))).map Grid.toRows)
private def box17503_9_gram1527_run40 : Option (Grid 11) := box17503_9_gram1527_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1527_run40_eq : (box17503_9_gram1527_run32.bind (run row17503Orientation.signs 2 0xa932a921)) = box17503_9_gram1527_run40 := by decide +kernel

private theorem box17503_9_gram1527_run : box17503_9_gram1525_right.bind (run row17503Orientation.signs 42 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a095a893a892a3a943954354a14381a2519031215093a853a891a851a850a8a94384a150a1a981a38193814381a0818031) = box17503_9_gram1527_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a095a893a892a3a943954354a14381a2519031215093a853a891a851a850a8a94384a150a1a981a38193814381a0818031 box17503_9_gram1527_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a095a893a892a3a943954354a14381a2519031215093a853a891a851a850a8a943 box17503_9_gram1527_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a095a893a892a3a943954354a14381a251 box17503_9_gram1527_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a0 box17503_9_gram1527_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa932a921a28091802130321082a932a990a8a298 box17503_9_gram1527_run32_eq (box17503_9_gram1527_run40_eq)))))

def box17503_9_gram1527 : Tree 11 := .close 42 0xa932a921a28091802130321082a932a990a8a29821988295a285928591a4a943905282a095a893a892a3a943954354a14381a2519031215093a853a891a851a850a8a94384a150a1a981a38193814381a0818031
private theorem box17503_9_gram1527_checked : box17503_9_gram1527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1525_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1527_run (by decide +kernel)

def box17503_9_gram1525 : Tree 11 := .split 4 0x91a484a1a98184a0 1 8 (137542440410966) box17503_9_gram1526 box17503_9_gram1527
private theorem box17503_9_gram1525_checked : box17503_9_gram1525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1521_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1525_run box17503_9_gram1525_left_eq box17503_9_gram1525_right_eq box17503_9_gram1526_checked box17503_9_gram1527_checked

def box17503_9_gram1521 : Tree 11 := .split 4 0x51a454a151a4a031 8 10 (-60200535394216) box17503_9_gram1522 box17503_9_gram1525
private theorem box17503_9_gram1521_checked : box17503_9_gram1521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1520_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1521_run box17503_9_gram1521_left_eq box17503_9_gram1521_right_eq box17503_9_gram1522_checked box17503_9_gram1525_checked

private def box17503_9_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1520_right.bind (run row17503Orientation.signs 8 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043903182a093a854a3a94354a193814381a371a271a94184a053a891a891a451a4718387a184a140a1a981a371a041a031))).map Grid.toRows)
private def box17503_9_gram1528_run0 : Option (Grid 11) := box17503_9_gram1528_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1528_run0_eq : (box17503_9_gram1520_right.bind (run row17503Orientation.signs 8 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043903182a093a854a3a94354a193814381a371a271a94184a053a891a891a451a4718387a184a140a1a981a371a041a031)) = box17503_9_gram1528_run0 := by decide +kernel

private def box17503_9_gram1528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1528_run0.bind (run row17503Orientation.signs 8 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043903182a093a854a3a94354a193814381a371a271a94184a053a891a891a451a4))).map Grid.toRows)
private def box17503_9_gram1528_run8 : Option (Grid 11) := box17503_9_gram1528_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1528_run8_eq : (box17503_9_gram1528_run0.bind (run row17503Orientation.signs 8 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043903182a093a854a3a94354a193814381a371a271a94184a053a891a891a451a4)) = box17503_9_gram1528_run8 := by decide +kernel

private def box17503_9_gram1528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1528_run8.bind (run row17503Orientation.signs 8 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043903182a093a854a3a94354a193814381))).map Grid.toRows)
private def box17503_9_gram1528_run16 : Option (Grid 11) := box17503_9_gram1528_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1528_run16_eq : (box17503_9_gram1528_run8.bind (run row17503Orientation.signs 8 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043903182a093a854a3a94354a193814381)) = box17503_9_gram1528_run16 := by decide +kernel

private def box17503_9_gram1528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1528_run16.bind (run row17503Orientation.signs 8 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043))).map Grid.toRows)
private def box17503_9_gram1528_run24 : Option (Grid 11) := box17503_9_gram1528_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1528_run24_eq : (box17503_9_gram1528_run16.bind (run row17503Orientation.signs 8 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043)) = box17503_9_gram1528_run24 := by decide +kernel

private def box17503_9_gram1528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1528_run24.bind (run row17503Orientation.signs 8 0x905295a89285a943a37182a095a8a2857183a9436052))).map Grid.toRows)
private def box17503_9_gram1528_run32 : Option (Grid 11) := box17503_9_gram1528_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1528_run32_eq : (box17503_9_gram1528_run24.bind (run row17503Orientation.signs 8 0x905295a89285a943a37182a095a8a2857183a9436052)) = box17503_9_gram1528_run32 := by decide +kernel

private def box17503_9_gram1528_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1528_run32.bind (run row17503Orientation.signs 3 0x905295a89285))).map Grid.toRows)
private def box17503_9_gram1528_run40 : Option (Grid 11) := box17503_9_gram1528_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1528_run40_eq : (box17503_9_gram1528_run32.bind (run row17503Orientation.signs 3 0x905295a89285)) = box17503_9_gram1528_run40 := by decide +kernel

private theorem box17503_9_gram1528_run : box17503_9_gram1520_right.bind (run row17503Orientation.signs 43 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043903182a093a854a3a94354a193814381a371a271a94184a053a891a891a451a4718387a184a140a1a981a371a041a031) = box17503_9_gram1528_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043903182a093a854a3a94354a193814381a371a271a94184a053a891a891a451a4718387a184a140a1a981a371a041a031 box17503_9_gram1528_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043903182a093a854a3a94354a193814381a371a271a94184a053a891a891a451a4 box17503_9_gram1528_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043903182a093a854a3a94354a193814381 box17503_9_gram1528_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043 box17503_9_gram1528_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x905295a89285a943a37182a095a8a2857183a9436052 box17503_9_gram1528_run32_eq (box17503_9_gram1528_run40_eq)))))

private def box17503_9_gram1528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1528_run40 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1528_left : Option (Grid 11) := box17503_9_gram1528_leftRows.map Grid.ofRows
private theorem box17503_9_gram1528_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1528_run40 0 0 8 10 (-60200535394216) false = box17503_9_gram1528_left := by decide +kernel

private def box17503_9_gram1528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1528_run40 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1528_right : Option (Grid 11) := box17503_9_gram1528_rightRows.map Grid.ofRows
private theorem box17503_9_gram1528_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1528_run40 0 0 8 10 (-60200535394216) true = box17503_9_gram1528_right := by decide +kernel

private def box17503_9_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1528_left.bind (run row17503Orientation.signs 8 0x432032a993a84296a285a9434381a37182a042a08490648093a886a7718387a184a140a1a081))).map Grid.toRows)
private def box17503_9_gram1529_run0 : Option (Grid 11) := box17503_9_gram1529_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1529_run0_eq : (box17503_9_gram1528_left.bind (run row17503Orientation.signs 8 0x432032a993a84296a285a9434381a37182a042a08490648093a886a7718387a184a140a1a081)) = box17503_9_gram1529_run0 := by decide +kernel

private def box17503_9_gram1529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1529_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a285a9434381a37182a042a08490))).map Grid.toRows)
private def box17503_9_gram1529_run8 : Option (Grid 11) := box17503_9_gram1529_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1529_run8_eq : (box17503_9_gram1529_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a285a9434381a37182a042a08490)) = box17503_9_gram1529_run8 := by decide +kernel

private def box17503_9_gram1529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1529_run8.bind (run row17503Orientation.signs 3 0x432032a993a8))).map Grid.toRows)
private def box17503_9_gram1529_run16 : Option (Grid 11) := box17503_9_gram1529_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1529_run16_eq : (box17503_9_gram1529_run8.bind (run row17503Orientation.signs 3 0x432032a993a8)) = box17503_9_gram1529_run16 := by decide +kernel

private theorem box17503_9_gram1529_run : box17503_9_gram1528_left.bind (run row17503Orientation.signs 19 0x432032a993a84296a285a9434381a37182a042a08490648093a886a7718387a184a140a1a081) = box17503_9_gram1529_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x432032a993a84296a285a9434381a37182a042a08490648093a886a7718387a184a140a1a081 box17503_9_gram1529_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x432032a993a84296a285a9434381a37182a042a08490 box17503_9_gram1529_run8_eq (box17503_9_gram1529_run16_eq))

def box17503_9_gram1529 : Tree 11 := .close 19 0x432032a993a84296a285a9434381a37182a042a08490648093a886a7718387a184a140a1a081
private theorem box17503_9_gram1529_checked : box17503_9_gram1529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1528_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1529_run (by decide +kernel)

private def box17503_9_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1528_right.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a495a3a9434381a37184907183905295a893a853a8a285928587a384a382a0))).map Grid.toRows)
private def box17503_9_gram1530_run0 : Option (Grid 11) := box17503_9_gram1530_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1530_run0_eq : (box17503_9_gram1528_right.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a495a3a9434381a37184907183905295a893a853a8a285928587a384a382a0)) = box17503_9_gram1530_run0 := by decide +kernel

private def box17503_9_gram1530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1530_run0.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a495a3a9434381a371849071839052))).map Grid.toRows)
private def box17503_9_gram1530_run8 : Option (Grid 11) := box17503_9_gram1530_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1530_run8_eq : (box17503_9_gram1530_run0.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a495a3a9434381a371849071839052)) = box17503_9_gram1530_run8 := by decide +kernel

private def box17503_9_gram1530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1530_run8.bind (run row17503Orientation.signs 5 0x321032a993a821988295))).map Grid.toRows)
private def box17503_9_gram1530_run16 : Option (Grid 11) := box17503_9_gram1530_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1530_run16_eq : (box17503_9_gram1530_run8.bind (run row17503Orientation.signs 5 0x321032a993a821988295)) = box17503_9_gram1530_run16 := by decide +kernel

private theorem box17503_9_gram1530_run : box17503_9_gram1528_right.bind (run row17503Orientation.signs 21 0x321032a993a82198829591a495a3a9434381a37184907183905295a893a853a8a285928587a384a382a0) = box17503_9_gram1530_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a993a82198829591a495a3a9434381a37184907183905295a893a853a8a285928587a384a382a0 box17503_9_gram1530_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a993a82198829591a495a3a9434381a371849071839052 box17503_9_gram1530_run8_eq (box17503_9_gram1530_run16_eq))

def box17503_9_gram1530 : Tree 11 := .close 21 0x321032a993a82198829591a495a3a9434381a37184907183905295a893a853a8a285928587a384a382a0
private theorem box17503_9_gram1530_checked : box17503_9_gram1530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1528_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1530_run (by decide +kernel)

def box17503_9_gram1528 : Tree 11 := .split 43 0x905295a89285a943a37182a095a8a2857183a943605282a093a850a8a28587a395a3a9435043903182a093a854a3a94354a193814381a371a271a94184a053a891a891a451a4718387a184a140a1a981a371a041a031 8 10 (-60200535394216) box17503_9_gram1529 box17503_9_gram1530
private theorem box17503_9_gram1528_checked : box17503_9_gram1528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1520_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1528_run box17503_9_gram1528_left_eq box17503_9_gram1528_right_eq box17503_9_gram1529_checked box17503_9_gram1530_checked

def box17503_9_gram1520 : Tree 11 := .split 2 0x91a48031 1 10 (185942216481569) box17503_9_gram1521 box17503_9_gram1528
private theorem box17503_9_gram1520_checked : box17503_9_gram1520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1506_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1520_run box17503_9_gram1520_left_eq box17503_9_gram1520_right_eq box17503_9_gram1521_checked box17503_9_gram1528_checked

def box17503_9_gram1506 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram1507 box17503_9_gram1520
theorem box17503_9_gram1506_checked : box17503_9_gram1506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1486_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1506_run box17503_9_gram1506_left_eq box17503_9_gram1506_right_eq box17503_9_gram1507_checked box17503_9_gram1520_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
