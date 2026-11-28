module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1390_left.bind (run row27686Orientation.signs 3 0x321021303271))).map Grid.toRows)
private def box27686_26_gram1391_run0 : Option (Grid 12) := box27686_26_gram1391_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1391_run0_eq : (box27686_26_gram1390_left.bind (run row27686Orientation.signs 3 0x321021303271)) = box27686_26_gram1391_run0 := by decide +kernel

private theorem box27686_26_gram1391_run : box27686_26_gram1390_left.bind (run row27686Orientation.signs 3 0x321021303271) = box27686_26_gram1391_run0 :=
  box27686_26_gram1391_run0_eq

private def box27686_26_gram1391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1391_run0 0 0 3 7 (90857651920362) false).map Grid.toRows)
private def box27686_26_gram1391_left : Option (Grid 12) := box27686_26_gram1391_leftRows.map Grid.ofRows
private theorem box27686_26_gram1391_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1391_run0 0 0 3 7 (90857651920362) false = box27686_26_gram1391_left := by decide +kernel

private def box27686_26_gram1391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1391_run0 0 0 3 7 (90857651920362) true).map Grid.toRows)
private def box27686_26_gram1391_right : Option (Grid 12) := box27686_26_gram1391_rightRows.map Grid.ofRows
private theorem box27686_26_gram1391_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1391_run0 0 0 3 7 (90857651920362) true = box27686_26_gram1391_right := by decide +kernel

private theorem box27686_26_gram1392_run : box27686_26_gram1391_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1391_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1391_left

private def box27686_26_gram1392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1391_left 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram1392_left : Option (Grid 12) := box27686_26_gram1392_leftRows.map Grid.ofRows
private theorem box27686_26_gram1392_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1391_left 0 0 1 10 (95592158019744) false = box27686_26_gram1392_left := by decide +kernel

private def box27686_26_gram1392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1391_left 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram1392_right : Option (Grid 12) := box27686_26_gram1392_rightRows.map Grid.ofRows
private theorem box27686_26_gram1392_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1391_left 0 0 1 10 (95592158019744) true = box27686_26_gram1392_right := by decide +kernel

private theorem box27686_26_gram1393_run : box27686_26_gram1392_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1392_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1392_left

private def box27686_26_gram1393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1392_left 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram1393_left : Option (Grid 12) := box27686_26_gram1393_leftRows.map Grid.ofRows
private theorem box27686_26_gram1393_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1392_left 0 0 1 7 (-95266550921493) false = box27686_26_gram1393_left := by decide +kernel

private def box27686_26_gram1393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1392_left 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram1393_right : Option (Grid 12) := box27686_26_gram1393_rightRows.map Grid.ofRows
private theorem box27686_26_gram1393_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1392_left 0 0 1 7 (-95266550921493) true = box27686_26_gram1393_right := by decide +kernel

private def box27686_26_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1393_left.bind (run row27686Orientation.signs 22 0x21303210a2714031213032104351a051a94121303210a2732173507375a154a1a471a3714371327187317031))).map Grid.toRows)
private def box27686_26_gram1394_run0 : Option (Grid 12) := box27686_26_gram1394_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1394_run0_eq : (box27686_26_gram1393_left.bind (run row27686Orientation.signs 22 0x21303210a2714031213032104351a051a94121303210a2732173507375a154a1a471a3714371327187317031)) = box27686_26_gram1394_run0 := by decide +kernel

private theorem box27686_26_gram1394_run : box27686_26_gram1393_left.bind (run row27686Orientation.signs 22 0x21303210a2714031213032104351a051a94121303210a2732173507375a154a1a471a3714371327187317031) = box27686_26_gram1394_run0 :=
  box27686_26_gram1394_run0_eq

private def box27686_26_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1394_run0 0 0 3 7 (79065890324188) false).map Grid.toRows)
private def box27686_26_gram1394_left : Option (Grid 12) := box27686_26_gram1394_leftRows.map Grid.ofRows
private theorem box27686_26_gram1394_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1394_run0 0 0 3 7 (79065890324188) false = box27686_26_gram1394_left := by decide +kernel

private def box27686_26_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1394_run0 0 0 3 7 (79065890324188) true).map Grid.toRows)
private def box27686_26_gram1394_right : Option (Grid 12) := box27686_26_gram1394_rightRows.map Grid.ofRows
private theorem box27686_26_gram1394_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1394_run0 0 0 3 7 (79065890324188) true = box27686_26_gram1394_right := by decide +kernel

private def box27686_26_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1394_left.bind (run row27686Orientation.signs 5 0x84939830827380737031))).map Grid.toRows)
private def box27686_26_gram1395_run0 : Option (Grid 12) := box27686_26_gram1395_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1395_run0_eq : (box27686_26_gram1394_left.bind (run row27686Orientation.signs 5 0x84939830827380737031)) = box27686_26_gram1395_run0 := by decide +kernel

private theorem box27686_26_gram1395_run : box27686_26_gram1394_left.bind (run row27686Orientation.signs 5 0x84939830827380737031) = box27686_26_gram1395_run0 :=
  box27686_26_gram1395_run0_eq

private def box27686_26_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1395_run0 0 0 1 10 (84273847033508) false).map Grid.toRows)
private def box27686_26_gram1395_left : Option (Grid 12) := box27686_26_gram1395_leftRows.map Grid.ofRows
private theorem box27686_26_gram1395_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1395_run0 0 0 1 10 (84273847033508) false = box27686_26_gram1395_left := by decide +kernel

private def box27686_26_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1395_run0 0 0 1 10 (84273847033508) true).map Grid.toRows)
private def box27686_26_gram1395_right : Option (Grid 12) := box27686_26_gram1395_rightRows.map Grid.ofRows
private theorem box27686_26_gram1395_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1395_run0 0 0 1 10 (84273847033508) true = box27686_26_gram1395_right := by decide +kernel

private def box27686_26_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1395_left.bind (run row27686Orientation.signs 10 0x907497839083807387a198308073873282a1a271))).map Grid.toRows)
private def box27686_26_gram1396_run0 : Option (Grid 12) := box27686_26_gram1396_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1396_run0_eq : (box27686_26_gram1395_left.bind (run row27686Orientation.signs 10 0x907497839083807387a198308073873282a1a271)) = box27686_26_gram1396_run0 := by decide +kernel

private theorem box27686_26_gram1396_run : box27686_26_gram1395_left.bind (run row27686Orientation.signs 10 0x907497839083807387a198308073873282a1a271) = box27686_26_gram1396_run0 :=
  box27686_26_gram1396_run0_eq

def box27686_26_gram1396 : Tree 12 := .close 10 0x907497839083807387a198308073873282a1a271
private theorem box27686_26_gram1396_checked : box27686_26_gram1396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1395_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1396_run (by decide +kernel)

private def box27686_26_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1395_right.bind (run row27686Orientation.signs 17 0x8174849387a1435198a084a0a940984084a787a3a983a07354a1a471a051a341a321))).map Grid.toRows)
private def box27686_26_gram1397_run0 : Option (Grid 12) := box27686_26_gram1397_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1397_run0_eq : (box27686_26_gram1395_right.bind (run row27686Orientation.signs 17 0x8174849387a1435198a084a0a940984084a787a3a983a07354a1a471a051a341a321)) = box27686_26_gram1397_run0 := by decide +kernel

private theorem box27686_26_gram1397_run : box27686_26_gram1395_right.bind (run row27686Orientation.signs 17 0x8174849387a1435198a084a0a940984084a787a3a983a07354a1a471a051a341a321) = box27686_26_gram1397_run0 :=
  box27686_26_gram1397_run0_eq

def box27686_26_gram1397 : Tree 12 := .close 17 0x8174849387a1435198a084a0a940984084a787a3a983a07354a1a471a051a341a321
private theorem box27686_26_gram1397_checked : box27686_26_gram1397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1395_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1397_run (by decide +kernel)

def box27686_26_gram1395 : Tree 12 := .split 5 0x84939830827380737031 1 10 (84273847033508) box27686_26_gram1396 box27686_26_gram1397
private theorem box27686_26_gram1395_checked : box27686_26_gram1395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1394_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1395_run box27686_26_gram1395_left_eq box27686_26_gram1395_right_eq box27686_26_gram1396_checked box27686_26_gram1397_checked

private def box27686_26_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1394_right.bind (run row27686Orientation.signs 18 0x907497839083807387a1984187a084a084a784939173a073807371324371327187317031))).map Grid.toRows)
private def box27686_26_gram1398_run0 : Option (Grid 12) := box27686_26_gram1398_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1398_run0_eq : (box27686_26_gram1394_right.bind (run row27686Orientation.signs 18 0x907497839083807387a1984187a084a084a784939173a073807371324371327187317031)) = box27686_26_gram1398_run0 := by decide +kernel

private theorem box27686_26_gram1398_run : box27686_26_gram1394_right.bind (run row27686Orientation.signs 18 0x907497839083807387a1984187a084a084a784939173a073807371324371327187317031) = box27686_26_gram1398_run0 :=
  box27686_26_gram1398_run0_eq

def box27686_26_gram1398 : Tree 12 := .close 18 0x907497839083807387a1984187a084a084a784939173a073807371324371327187317031
private theorem box27686_26_gram1398_checked : box27686_26_gram1398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1394_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1398_run (by decide +kernel)

def box27686_26_gram1394 : Tree 12 := .split 22 0x21303210a2714031213032104351a051a94121303210a2732173507375a154a1a471a3714371327187317031 3 7 (79065890324188) box27686_26_gram1395 box27686_26_gram1398
private theorem box27686_26_gram1394_checked : box27686_26_gram1394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1393_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1394_run box27686_26_gram1394_left_eq box27686_26_gram1394_right_eq box27686_26_gram1395_checked box27686_26_gram1398_checked

private def box27686_26_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1393_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
private def box27686_26_gram1399_run0 : Option (Grid 12) := box27686_26_gram1399_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1399_run0_eq : (box27686_26_gram1393_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_26_gram1399_run0 := by decide +kernel

private theorem box27686_26_gram1399_run : box27686_26_gram1393_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_26_gram1399_run0 :=
  box27686_26_gram1399_run0_eq

private def box27686_26_gram1399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1399_run0 0 0 3 7 (79065890324188) false).map Grid.toRows)
private def box27686_26_gram1399_left : Option (Grid 12) := box27686_26_gram1399_leftRows.map Grid.ofRows
private theorem box27686_26_gram1399_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1399_run0 0 0 3 7 (79065890324188) false = box27686_26_gram1399_left := by decide +kernel

private def box27686_26_gram1399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1399_run0 0 0 3 7 (79065890324188) true).map Grid.toRows)
private def box27686_26_gram1399_right : Option (Grid 12) := box27686_26_gram1399_rightRows.map Grid.ofRows
private theorem box27686_26_gram1399_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1399_run0 0 0 3 7 (79065890324188) true = box27686_26_gram1399_right := by decide +kernel

private def box27686_26_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1399_left.bind (run row27686Orientation.signs 5 0x40318493507343717031))).map Grid.toRows)
private def box27686_26_gram1400_run0 : Option (Grid 12) := box27686_26_gram1400_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1400_run0_eq : (box27686_26_gram1399_left.bind (run row27686Orientation.signs 5 0x40318493507343717031)) = box27686_26_gram1400_run0 := by decide +kernel

private theorem box27686_26_gram1400_run : box27686_26_gram1399_left.bind (run row27686Orientation.signs 5 0x40318493507343717031) = box27686_26_gram1400_run0 :=
  box27686_26_gram1400_run0_eq

private def box27686_26_gram1400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1400_run0 0 0 1 10 (84273847033508) false).map Grid.toRows)
private def box27686_26_gram1400_left : Option (Grid 12) := box27686_26_gram1400_leftRows.map Grid.ofRows
private theorem box27686_26_gram1400_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1400_run0 0 0 1 10 (84273847033508) false = box27686_26_gram1400_left := by decide +kernel

private def box27686_26_gram1400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1400_run0 0 0 1 10 (84273847033508) true).map Grid.toRows)
private def box27686_26_gram1400_right : Option (Grid 12) := box27686_26_gram1400_rightRows.map Grid.ofRows
private theorem box27686_26_gram1400_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1400_run0 0 0 1 10 (84273847033508) true = box27686_26_gram1400_right := by decide +kernel

private def box27686_26_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1400_left.bind (run row27686Orientation.signs 13 0x87a1874184a0849098308173a073807387a187a3a471a371a051))).map Grid.toRows)
private def box27686_26_gram1401_run0 : Option (Grid 12) := box27686_26_gram1401_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1401_run0_eq : (box27686_26_gram1400_left.bind (run row27686Orientation.signs 13 0x87a1874184a0849098308173a073807387a187a3a471a371a051)) = box27686_26_gram1401_run0 := by decide +kernel

private theorem box27686_26_gram1401_run : box27686_26_gram1400_left.bind (run row27686Orientation.signs 13 0x87a1874184a0849098308173a073807387a187a3a471a371a051) = box27686_26_gram1401_run0 :=
  box27686_26_gram1401_run0_eq

def box27686_26_gram1401 : Tree 12 := .close 13 0x87a1874184a0849098308173a073807387a187a3a471a371a051
private theorem box27686_26_gram1401_checked : box27686_26_gram1401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1400_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1401_run (by decide +kernel)

private def box27686_26_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1400_right.bind (run row27686Orientation.signs 12 0xa184817484a1a48184a084909830a073807387a187a3a341))).map Grid.toRows)
private def box27686_26_gram1402_run0 : Option (Grid 12) := box27686_26_gram1402_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1402_run0_eq : (box27686_26_gram1400_right.bind (run row27686Orientation.signs 12 0xa184817484a1a48184a084909830a073807387a187a3a341)) = box27686_26_gram1402_run0 := by decide +kernel

private theorem box27686_26_gram1402_run : box27686_26_gram1400_right.bind (run row27686Orientation.signs 12 0xa184817484a1a48184a084909830a073807387a187a3a341) = box27686_26_gram1402_run0 :=
  box27686_26_gram1402_run0_eq

def box27686_26_gram1402 : Tree 12 := .close 12 0xa184817484a1a48184a084909830a073807387a187a3a341
private theorem box27686_26_gram1402_checked : box27686_26_gram1402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1400_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1402_run (by decide +kernel)

def box27686_26_gram1400 : Tree 12 := .split 5 0x40318493507343717031 1 10 (84273847033508) box27686_26_gram1401 box27686_26_gram1402
private theorem box27686_26_gram1400_checked : box27686_26_gram1400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1399_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1400_run box27686_26_gram1400_left_eq box27686_26_gram1400_right_eq box27686_26_gram1401_checked box27686_26_gram1402_checked

private def box27686_26_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1399_right.bind (run row27686Orientation.signs 3 0x504343717031))).map Grid.toRows)
private def box27686_26_gram1403_run0 : Option (Grid 12) := box27686_26_gram1403_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1403_run0_eq : (box27686_26_gram1399_right.bind (run row27686Orientation.signs 3 0x504343717031)) = box27686_26_gram1403_run0 := by decide +kernel

private theorem box27686_26_gram1403_run : box27686_26_gram1399_right.bind (run row27686Orientation.signs 3 0x504343717031) = box27686_26_gram1403_run0 :=
  box27686_26_gram1403_run0_eq

private def box27686_26_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1403_run0 0 0 1 10 (84273847033508) false).map Grid.toRows)
private def box27686_26_gram1403_left : Option (Grid 12) := box27686_26_gram1403_leftRows.map Grid.ofRows
private theorem box27686_26_gram1403_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1403_run0 0 0 1 10 (84273847033508) false = box27686_26_gram1403_left := by decide +kernel

private def box27686_26_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1403_run0 0 0 1 10 (84273847033508) true).map Grid.toRows)
private def box27686_26_gram1403_right : Option (Grid 12) := box27686_26_gram1403_rightRows.map Grid.ofRows
private theorem box27686_26_gram1403_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1403_run0 0 0 1 10 (84273847033508) true = box27686_26_gram1403_right := by decide +kernel

private def box27686_26_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1403_left.bind (run row27686Orientation.signs 12 0x874184a08490983090838173807387a187a3a073a371a051))).map Grid.toRows)
private def box27686_26_gram1404_run0 : Option (Grid 12) := box27686_26_gram1404_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1404_run0_eq : (box27686_26_gram1403_left.bind (run row27686Orientation.signs 12 0x874184a08490983090838173807387a187a3a073a371a051)) = box27686_26_gram1404_run0 := by decide +kernel

private theorem box27686_26_gram1404_run : box27686_26_gram1403_left.bind (run row27686Orientation.signs 12 0x874184a08490983090838173807387a187a3a073a371a051) = box27686_26_gram1404_run0 :=
  box27686_26_gram1404_run0_eq

def box27686_26_gram1404 : Tree 12 := .close 12 0x874184a08490983090838173807387a187a3a073a371a051
private theorem box27686_26_gram1404_checked : box27686_26_gram1404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1403_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1404_run (by decide +kernel)

private def box27686_26_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1403_right.bind (run row27686Orientation.signs 4 0x98308073a051a941))).map Grid.toRows)
private def box27686_26_gram1405_run0 : Option (Grid 12) := box27686_26_gram1405_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1405_run0_eq : (box27686_26_gram1403_right.bind (run row27686Orientation.signs 4 0x98308073a051a941)) = box27686_26_gram1405_run0 := by decide +kernel

private theorem box27686_26_gram1405_run : box27686_26_gram1403_right.bind (run row27686Orientation.signs 4 0x98308073a051a941) = box27686_26_gram1405_run0 :=
  box27686_26_gram1405_run0_eq

private def box27686_26_gram1405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1405_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1405_left : Option (Grid 12) := box27686_26_gram1405_leftRows.map Grid.ofRows
private theorem box27686_26_gram1405_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1405_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1405_left := by decide +kernel

private def box27686_26_gram1405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1405_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1405_right : Option (Grid 12) := box27686_26_gram1405_rightRows.map Grid.ofRows
private theorem box27686_26_gram1405_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1405_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1405_right := by decide +kernel

private def box27686_26_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1405_left.bind (run row27686Orientation.signs 19 0x907497839083807387a1403198a0a940984084a787a38493a983a0738073a371437187317031))).map Grid.toRows)
private def box27686_26_gram1406_run0 : Option (Grid 12) := box27686_26_gram1406_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1406_run0_eq : (box27686_26_gram1405_left.bind (run row27686Orientation.signs 19 0x907497839083807387a1403198a0a940984084a787a38493a983a0738073a371437187317031)) = box27686_26_gram1406_run0 := by decide +kernel

private theorem box27686_26_gram1406_run : box27686_26_gram1405_left.bind (run row27686Orientation.signs 19 0x907497839083807387a1403198a0a940984084a787a38493a983a0738073a371437187317031) = box27686_26_gram1406_run0 :=
  box27686_26_gram1406_run0_eq

def box27686_26_gram1406 : Tree 12 := .close 19 0x907497839083807387a1403198a0a940984084a787a38493a983a0738073a371437187317031
private theorem box27686_26_gram1406_checked : box27686_26_gram1406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1405_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1406_run (by decide +kernel)

private def box27686_26_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1405_right.bind (run row27686Orientation.signs 18 0x81748493817387a198a0a940984084a787a380a38493a983a073a471a371437187317031))).map Grid.toRows)
private def box27686_26_gram1407_run0 : Option (Grid 12) := box27686_26_gram1407_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1407_run0_eq : (box27686_26_gram1405_right.bind (run row27686Orientation.signs 18 0x81748493817387a198a0a940984084a787a380a38493a983a073a471a371437187317031)) = box27686_26_gram1407_run0 := by decide +kernel

private theorem box27686_26_gram1407_run : box27686_26_gram1405_right.bind (run row27686Orientation.signs 18 0x81748493817387a198a0a940984084a787a380a38493a983a073a471a371437187317031) = box27686_26_gram1407_run0 :=
  box27686_26_gram1407_run0_eq

def box27686_26_gram1407 : Tree 12 := .close 18 0x81748493817387a198a0a940984084a787a380a38493a983a073a471a371437187317031
private theorem box27686_26_gram1407_checked : box27686_26_gram1407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1405_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1407_run (by decide +kernel)

def box27686_26_gram1405 : Tree 12 := .split 4 0x98308073a051a941 1 7 (-84002507784966) box27686_26_gram1406 box27686_26_gram1407
private theorem box27686_26_gram1405_checked : box27686_26_gram1405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1403_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1405_run box27686_26_gram1405_left_eq box27686_26_gram1405_right_eq box27686_26_gram1406_checked box27686_26_gram1407_checked

def box27686_26_gram1403 : Tree 12 := .split 3 0x504343717031 1 10 (84273847033508) box27686_26_gram1404 box27686_26_gram1405
private theorem box27686_26_gram1403_checked : box27686_26_gram1403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1399_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1403_run box27686_26_gram1403_left_eq box27686_26_gram1403_right_eq box27686_26_gram1404_checked box27686_26_gram1405_checked

def box27686_26_gram1399 : Tree 12 := .split 4 0x435175a154a1a471 3 7 (79065890324188) box27686_26_gram1400 box27686_26_gram1403
private theorem box27686_26_gram1399_checked : box27686_26_gram1399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1393_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1399_run box27686_26_gram1399_left_eq box27686_26_gram1399_right_eq box27686_26_gram1400_checked box27686_26_gram1403_checked

def box27686_26_gram1393 : Tree 12 := .split 0 0x0 1 7 (-95266550921493) box27686_26_gram1394 box27686_26_gram1399
private theorem box27686_26_gram1393_checked : box27686_26_gram1393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1392_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1393_run box27686_26_gram1393_left_eq box27686_26_gram1393_right_eq box27686_26_gram1394_checked box27686_26_gram1399_checked

private theorem box27686_26_gram1408_run : box27686_26_gram1392_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1392_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1392_right

private def box27686_26_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1392_right 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram1408_left : Option (Grid 12) := box27686_26_gram1408_leftRows.map Grid.ofRows
private theorem box27686_26_gram1408_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1392_right 0 0 1 7 (-95266550921493) false = box27686_26_gram1408_left := by decide +kernel

private def box27686_26_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1392_right 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram1408_right : Option (Grid 12) := box27686_26_gram1408_rightRows.map Grid.ofRows
private theorem box27686_26_gram1408_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1392_right 0 0 1 7 (-95266550921493) true = box27686_26_gram1408_right := by decide +kernel

private def box27686_26_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1408_left.bind (run row27686Orientation.signs 21 0x3210a3414031213032104351a051a94121303210a3752173507375a154a1a47143713271873175317031))).map Grid.toRows)
private def box27686_26_gram1409_run0 : Option (Grid 12) := box27686_26_gram1409_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1409_run0_eq : (box27686_26_gram1408_left.bind (run row27686Orientation.signs 21 0x3210a3414031213032104351a051a94121303210a3752173507375a154a1a47143713271873175317031)) = box27686_26_gram1409_run0 := by decide +kernel

private theorem box27686_26_gram1409_run : box27686_26_gram1408_left.bind (run row27686Orientation.signs 21 0x3210a3414031213032104351a051a94121303210a3752173507375a154a1a47143713271873175317031) = box27686_26_gram1409_run0 :=
  box27686_26_gram1409_run0_eq

private def box27686_26_gram1409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1409_run0 0 0 3 7 (79065890324188) false).map Grid.toRows)
private def box27686_26_gram1409_left : Option (Grid 12) := box27686_26_gram1409_leftRows.map Grid.ofRows
private theorem box27686_26_gram1409_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1409_run0 0 0 3 7 (79065890324188) false = box27686_26_gram1409_left := by decide +kernel

private def box27686_26_gram1409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1409_run0 0 0 3 7 (79065890324188) true).map Grid.toRows)
private def box27686_26_gram1409_right : Option (Grid 12) := box27686_26_gram1409_rightRows.map Grid.ofRows
private theorem box27686_26_gram1409_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1409_run0 0 0 3 7 (79065890324188) true = box27686_26_gram1409_right := by decide +kernel

private def box27686_26_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1409_left.bind (run row27686Orientation.signs 32 0xa194a17491749783917387a1874187a0a490a980a940984090a8a084807387a084a08490a98098408493a983807387a084a0983084a7807387a0a940a07380737031))).map Grid.toRows)
private def box27686_26_gram1410_run0 : Option (Grid 12) := box27686_26_gram1410_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1410_run0_eq : (box27686_26_gram1409_left.bind (run row27686Orientation.signs 32 0xa194a17491749783917387a1874187a0a490a980a940984090a8a084807387a084a08490a98098408493a983807387a084a0983084a7807387a0a940a07380737031)) = box27686_26_gram1410_run0 := by decide +kernel

private def box27686_26_gram1410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1410_run0.bind (run row27686Orientation.signs 1 0xa194))).map Grid.toRows)
private def box27686_26_gram1410_run32 : Option (Grid 12) := box27686_26_gram1410_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1410_run32_eq : (box27686_26_gram1410_run0.bind (run row27686Orientation.signs 1 0xa194)) = box27686_26_gram1410_run32 := by decide +kernel

private theorem box27686_26_gram1410_run : box27686_26_gram1409_left.bind (run row27686Orientation.signs 33 0xa194a17491749783917387a1874187a0a490a980a940984090a8a084807387a084a08490a98098408493a983807387a084a0983084a7807387a0a940a07380737031) = box27686_26_gram1410_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa194a17491749783917387a1874187a0a490a980a940984090a8a084807387a084a08490a98098408493a983807387a084a0983084a7807387a0a940a07380737031 box27686_26_gram1410_run0_eq (box27686_26_gram1410_run32_eq)

def box27686_26_gram1410 : Tree 12 := .close 33 0xa194a17491749783917387a1874187a0a490a980a940984090a8a084807387a084a08490a98098408493a983807387a084a0983084a7807387a0a940a07380737031
private theorem box27686_26_gram1410_checked : box27686_26_gram1410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1409_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1410_run (by decide +kernel)

private def box27686_26_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1409_right.bind (run row27686Orientation.signs 32 0x10a5a17550a4a08484938073713275a1a471547143713271a4519841753154317031403187a084a084a771a584939173a0738073713270324371327175317031))).map Grid.toRows)
private def box27686_26_gram1411_run0 : Option (Grid 12) := box27686_26_gram1411_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1411_run0_eq : (box27686_26_gram1409_right.bind (run row27686Orientation.signs 32 0x10a5a17550a4a08484938073713275a1a471547143713271a4519841753154317031403187a084a084a771a584939173a0738073713270324371327175317031)) = box27686_26_gram1411_run0 := by decide +kernel

private theorem box27686_26_gram1411_run : box27686_26_gram1409_right.bind (run row27686Orientation.signs 32 0x10a5a17550a4a08484938073713275a1a471547143713271a4519841753154317031403187a084a084a771a584939173a0738073713270324371327175317031) = box27686_26_gram1411_run0 :=
  box27686_26_gram1411_run0_eq

def box27686_26_gram1411 : Tree 12 := .close 32 0x10a5a17550a4a08484938073713275a1a471547143713271a4519841753154317031403187a084a084a771a584939173a0738073713270324371327175317031
private theorem box27686_26_gram1411_checked : box27686_26_gram1411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1409_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1411_run (by decide +kernel)

def box27686_26_gram1409 : Tree 12 := .split 21 0x3210a3414031213032104351a051a94121303210a3752173507375a154a1a47143713271873175317031 3 7 (79065890324188) box27686_26_gram1410 box27686_26_gram1411
private theorem box27686_26_gram1409_checked : box27686_26_gram1409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1408_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1409_run box27686_26_gram1409_left_eq box27686_26_gram1409_right_eq box27686_26_gram1410_checked box27686_26_gram1411_checked

private def box27686_26_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1408_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031))).map Grid.toRows)
private def box27686_26_gram1412_run0 : Option (Grid 12) := box27686_26_gram1412_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1412_run0_eq : (box27686_26_gram1408_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031)) = box27686_26_gram1412_run0 := by decide +kernel

private theorem box27686_26_gram1412_run : box27686_26_gram1408_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031) = box27686_26_gram1412_run0 :=
  box27686_26_gram1412_run0_eq

private def box27686_26_gram1412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1412_run0 0 0 3 7 (79065890324188) false).map Grid.toRows)
private def box27686_26_gram1412_left : Option (Grid 12) := box27686_26_gram1412_leftRows.map Grid.ofRows
private theorem box27686_26_gram1412_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1412_run0 0 0 3 7 (79065890324188) false = box27686_26_gram1412_left := by decide +kernel

private def box27686_26_gram1412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1412_run0 0 0 3 7 (79065890324188) true).map Grid.toRows)
private def box27686_26_gram1412_right : Option (Grid 12) := box27686_26_gram1412_rightRows.map Grid.ofRows
private theorem box27686_26_gram1412_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1412_run0 0 0 3 7 (79065890324188) true = box27686_26_gram1412_right := by decide +kernel

private def box27686_26_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1412_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_26_gram1413_run0 : Option (Grid 12) := box27686_26_gram1413_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1413_run0_eq : (box27686_26_gram1412_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_26_gram1413_run0 := by decide +kernel

private theorem box27686_26_gram1413_run : box27686_26_gram1412_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_26_gram1413_run0 :=
  box27686_26_gram1413_run0_eq

private def box27686_26_gram1413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1413_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram1413_left : Option (Grid 12) := box27686_26_gram1413_leftRows.map Grid.ofRows
private theorem box27686_26_gram1413_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1413_run0 0 0 1 10 (106910469005980) false = box27686_26_gram1413_left := by decide +kernel

private def box27686_26_gram1413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1413_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram1413_right : Option (Grid 12) := box27686_26_gram1413_rightRows.map Grid.ofRows
private theorem box27686_26_gram1413_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1413_run0 0 0 1 10 (106910469005980) true = box27686_26_gram1413_right := by decide +kernel

private def box27686_26_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1413_left.bind (run row27686Orientation.signs 21 0x7193978387a181909174978398a0a983807387a1a940983087a3a0738073a941a34187a3a471a371a051))).map Grid.toRows)
private def box27686_26_gram1414_run0 : Option (Grid 12) := box27686_26_gram1414_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1414_run0_eq : (box27686_26_gram1413_left.bind (run row27686Orientation.signs 21 0x7193978387a181909174978398a0a983807387a1a940983087a3a0738073a941a34187a3a471a371a051)) = box27686_26_gram1414_run0 := by decide +kernel

private theorem box27686_26_gram1414_run : box27686_26_gram1413_left.bind (run row27686Orientation.signs 21 0x7193978387a181909174978398a0a983807387a1a940983087a3a0738073a941a34187a3a471a371a051) = box27686_26_gram1414_run0 :=
  box27686_26_gram1414_run0_eq

def box27686_26_gram1414 : Tree 12 := .close 21 0x7193978387a181909174978398a0a983807387a1a940983087a3a0738073a941a34187a3a471a371a051
private theorem box27686_26_gram1414_checked : box27686_26_gram1414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1413_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1414_run (by decide +kernel)

private def box27686_26_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1413_right.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_26_gram1415_run0 : Option (Grid 12) := box27686_26_gram1415_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1415_run0_eq : (box27686_26_gram1413_right.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_26_gram1415_run0 := by decide +kernel

private theorem box27686_26_gram1415_run : box27686_26_gram1413_right.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_26_gram1415_run0 :=
  box27686_26_gram1415_run0_eq

private def box27686_26_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1415_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1415_left : Option (Grid 12) := box27686_26_gram1415_leftRows.map Grid.ofRows
private theorem box27686_26_gram1415_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1415_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1415_left := by decide +kernel

private def box27686_26_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1415_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1415_right : Option (Grid 12) := box27686_26_gram1415_rightRows.map Grid.ofRows
private theorem box27686_26_gram1415_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1415_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1415_right := by decide +kernel

private def box27686_26_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1415_left.bind (run row27686Orientation.signs 19 0x40a990a8a983807387a1a341403198a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1416_run0 : Option (Grid 12) := box27686_26_gram1416_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1416_run0_eq : (box27686_26_gram1415_left.bind (run row27686Orientation.signs 19 0x40a990a8a983807387a1a341403198a0a940984084a787a380a38493a073a471a37143717031)) = box27686_26_gram1416_run0 := by decide +kernel

private theorem box27686_26_gram1416_run : box27686_26_gram1415_left.bind (run row27686Orientation.signs 19 0x40a990a8a983807387a1a341403198a0a940984084a787a380a38493a073a471a37143717031) = box27686_26_gram1416_run0 :=
  box27686_26_gram1416_run0_eq

def box27686_26_gram1416 : Tree 12 := .close 19 0x40a990a8a983807387a1a341403198a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_26_gram1416_checked : box27686_26_gram1416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1415_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1416_run (by decide +kernel)

private def box27686_26_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1415_right.bind (run row27686Orientation.signs 32 0x81a78197917487937193978387a187419731917481939783917387a1874198a084a09174849381939783807387a198a0a940984084a787a380a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1417_run0 : Option (Grid 12) := box27686_26_gram1417_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1417_run0_eq : (box27686_26_gram1415_right.bind (run row27686Orientation.signs 32 0x81a78197917487937193978387a187419731917481939783917387a1874198a084a09174849381939783807387a198a0a940984084a787a380a38493a0739143a471a37143717031)) = box27686_26_gram1417_run0 := by decide +kernel

private def box27686_26_gram1417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1417_run0.bind (run row27686Orientation.signs 4 0x81a7819791748793))).map Grid.toRows)
private def box27686_26_gram1417_run32 : Option (Grid 12) := box27686_26_gram1417_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1417_run32_eq : (box27686_26_gram1417_run0.bind (run row27686Orientation.signs 4 0x81a7819791748793)) = box27686_26_gram1417_run32 := by decide +kernel

private theorem box27686_26_gram1417_run : box27686_26_gram1415_right.bind (run row27686Orientation.signs 36 0x81a78197917487937193978387a187419731917481939783917387a1874198a084a09174849381939783807387a198a0a940984084a787a380a38493a0739143a471a37143717031) = box27686_26_gram1417_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x81a78197917487937193978387a187419731917481939783917387a1874198a084a09174849381939783807387a198a0a940984084a787a380a38493a0739143a471a37143717031 box27686_26_gram1417_run0_eq (box27686_26_gram1417_run32_eq)

def box27686_26_gram1417 : Tree 12 := .close 36 0x81a78197917487937193978387a187419731917481939783917387a1874198a084a09174849381939783807387a198a0a940984084a787a380a38493a0739143a471a37143717031
private theorem box27686_26_gram1417_checked : box27686_26_gram1417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1415_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1417_run (by decide +kernel)

def box27686_26_gram1415 : Tree 12 := .split 2 0xa051a941 1 7 (-84002507784966) box27686_26_gram1416 box27686_26_gram1417
private theorem box27686_26_gram1415_checked : box27686_26_gram1415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1413_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1415_run box27686_26_gram1415_left_eq box27686_26_gram1415_right_eq box27686_26_gram1416_checked box27686_26_gram1417_checked

def box27686_26_gram1413 : Tree 12 := .split 2 0x40314371 1 10 (106910469005980) box27686_26_gram1414 box27686_26_gram1415
private theorem box27686_26_gram1413_checked : box27686_26_gram1413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1412_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1413_run box27686_26_gram1413_left_eq box27686_26_gram1413_right_eq box27686_26_gram1414_checked box27686_26_gram1415_checked

private def box27686_26_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1412_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_26_gram1418_run0 : Option (Grid 12) := box27686_26_gram1418_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1418_run0_eq : (box27686_26_gram1412_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_26_gram1418_run0 := by decide +kernel

private theorem box27686_26_gram1418_run : box27686_26_gram1412_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_26_gram1418_run0 :=
  box27686_26_gram1418_run0_eq

private def box27686_26_gram1418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1418_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram1418_left : Option (Grid 12) := box27686_26_gram1418_leftRows.map Grid.ofRows
private theorem box27686_26_gram1418_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1418_run0 0 0 1 10 (106910469005980) false = box27686_26_gram1418_left := by decide +kernel

private def box27686_26_gram1418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1418_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram1418_right : Option (Grid 12) := box27686_26_gram1418_rightRows.map Grid.ofRows
private theorem box27686_26_gram1418_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1418_run0 0 0 1 10 (106910469005980) true = box27686_26_gram1418_right := by decide +kernel

private def box27686_26_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1418_left.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_26_gram1419_run0 : Option (Grid 12) := box27686_26_gram1419_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1419_run0_eq : (box27686_26_gram1418_left.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_26_gram1419_run0 := by decide +kernel

private theorem box27686_26_gram1419_run : box27686_26_gram1418_left.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_26_gram1419_run0 :=
  box27686_26_gram1419_run0_eq

private def box27686_26_gram1419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1419_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1419_left : Option (Grid 12) := box27686_26_gram1419_leftRows.map Grid.ofRows
private theorem box27686_26_gram1419_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1419_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1419_left := by decide +kernel

private def box27686_26_gram1419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1419_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1419_right : Option (Grid 12) := box27686_26_gram1419_rightRows.map Grid.ofRows
private theorem box27686_26_gram1419_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1419_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1419_right := by decide +kernel

private def box27686_26_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1419_left.bind (run row27686Orientation.signs 19 0x81748493817387a1435198a0a9409840983084a787a3a073807354a1a471a371437187317031))).map Grid.toRows)
private def box27686_26_gram1420_run0 : Option (Grid 12) := box27686_26_gram1420_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1420_run0_eq : (box27686_26_gram1419_left.bind (run row27686Orientation.signs 19 0x81748493817387a1435198a0a9409840983084a787a3a073807354a1a471a371437187317031)) = box27686_26_gram1420_run0 := by decide +kernel

private theorem box27686_26_gram1420_run : box27686_26_gram1419_left.bind (run row27686Orientation.signs 19 0x81748493817387a1435198a0a9409840983084a787a3a073807354a1a471a371437187317031) = box27686_26_gram1420_run0 :=
  box27686_26_gram1420_run0_eq

def box27686_26_gram1420 : Tree 12 := .close 19 0x81748493817387a1435198a0a9409840983084a787a3a073807354a1a471a371437187317031
private theorem box27686_26_gram1420_checked : box27686_26_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1419_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1420_run (by decide +kernel)

private def box27686_26_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1419_right.bind (run row27686Orientation.signs 21 0x941040a8a084917484939783807387a198a0a940984084a787a380a38493a073a471a371437187317031))).map Grid.toRows)
private def box27686_26_gram1421_run0 : Option (Grid 12) := box27686_26_gram1421_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1421_run0_eq : (box27686_26_gram1419_right.bind (run row27686Orientation.signs 21 0x941040a8a084917484939783807387a198a0a940984084a787a380a38493a073a471a371437187317031)) = box27686_26_gram1421_run0 := by decide +kernel

private theorem box27686_26_gram1421_run : box27686_26_gram1419_right.bind (run row27686Orientation.signs 21 0x941040a8a084917484939783807387a198a0a940984084a787a380a38493a073a471a371437187317031) = box27686_26_gram1421_run0 :=
  box27686_26_gram1421_run0_eq

def box27686_26_gram1421 : Tree 12 := .close 21 0x941040a8a084917484939783807387a198a0a940984084a787a380a38493a073a471a371437187317031
private theorem box27686_26_gram1421_checked : box27686_26_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1419_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1421_run (by decide +kernel)

def box27686_26_gram1419 : Tree 12 := .split 2 0xa051a941 1 7 (-84002507784966) box27686_26_gram1420 box27686_26_gram1421
private theorem box27686_26_gram1419_checked : box27686_26_gram1419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1418_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1419_run box27686_26_gram1419_left_eq box27686_26_gram1419_right_eq box27686_26_gram1420_checked box27686_26_gram1421_checked

private def box27686_26_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1418_right.bind (run row27686Orientation.signs 5 0x4031435175a154a1a051))).map Grid.toRows)
private def box27686_26_gram1422_run0 : Option (Grid 12) := box27686_26_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1422_run0_eq : (box27686_26_gram1418_right.bind (run row27686Orientation.signs 5 0x4031435175a154a1a051)) = box27686_26_gram1422_run0 := by decide +kernel

private theorem box27686_26_gram1422_run : box27686_26_gram1418_right.bind (run row27686Orientation.signs 5 0x4031435175a154a1a051) = box27686_26_gram1422_run0 :=
  box27686_26_gram1422_run0_eq

private def box27686_26_gram1422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1422_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1422_left : Option (Grid 12) := box27686_26_gram1422_leftRows.map Grid.ofRows
private theorem box27686_26_gram1422_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1422_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1422_left := by decide +kernel

private def box27686_26_gram1422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1422_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1422_right : Option (Grid 12) := box27686_26_gram1422_rightRows.map Grid.ofRows
private theorem box27686_26_gram1422_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1422_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1422_right := by decide +kernel

private def box27686_26_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1422_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031))).map Grid.toRows)
private def box27686_26_gram1423_run0 : Option (Grid 12) := box27686_26_gram1423_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1423_run0_eq : (box27686_26_gram1422_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031)) = box27686_26_gram1423_run0 := by decide +kernel

private theorem box27686_26_gram1423_run : box27686_26_gram1422_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031) = box27686_26_gram1423_run0 :=
  box27686_26_gram1423_run0_eq

def box27686_26_gram1423 : Tree 12 := .close 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031
private theorem box27686_26_gram1423_checked : box27686_26_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1422_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1423_run (by decide +kernel)

private def box27686_26_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1422_right.bind (run row27686Orientation.signs 31 0x8174817387a1849090a88193807387a1a9409840a0849174849381939783807387a1403198a084a0a940983084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1424_run0 : Option (Grid 12) := box27686_26_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1424_run0_eq : (box27686_26_gram1422_right.bind (run row27686Orientation.signs 31 0x8174817387a1849090a88193807387a1a9409840a0849174849381939783807387a1403198a084a0a940983084a787a380a3a0739143a471a37143717031)) = box27686_26_gram1424_run0 := by decide +kernel

private theorem box27686_26_gram1424_run : box27686_26_gram1422_right.bind (run row27686Orientation.signs 31 0x8174817387a1849090a88193807387a1a9409840a0849174849381939783807387a1403198a084a0a940983084a787a380a3a0739143a471a37143717031) = box27686_26_gram1424_run0 :=
  box27686_26_gram1424_run0_eq

def box27686_26_gram1424 : Tree 12 := .close 31 0x8174817387a1849090a88193807387a1a9409840a0849174849381939783807387a1403198a084a0a940983084a787a380a3a0739143a471a37143717031
private theorem box27686_26_gram1424_checked : box27686_26_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1422_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1424_run (by decide +kernel)

def box27686_26_gram1422 : Tree 12 := .split 5 0x4031435175a154a1a051 1 7 (-84002507784966) box27686_26_gram1423 box27686_26_gram1424
private theorem box27686_26_gram1422_checked : box27686_26_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1418_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1422_run box27686_26_gram1422_left_eq box27686_26_gram1422_right_eq box27686_26_gram1423_checked box27686_26_gram1424_checked

def box27686_26_gram1418 : Tree 12 := .split 1 0x4371 1 10 (106910469005980) box27686_26_gram1419 box27686_26_gram1422
private theorem box27686_26_gram1418_checked : box27686_26_gram1418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1412_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1418_run box27686_26_gram1418_left_eq box27686_26_gram1418_right_eq box27686_26_gram1419_checked box27686_26_gram1422_checked

def box27686_26_gram1412 : Tree 12 := .split 6 0x5073435175a154a1a4717031 3 7 (79065890324188) box27686_26_gram1413 box27686_26_gram1418
private theorem box27686_26_gram1412_checked : box27686_26_gram1412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1408_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1412_run box27686_26_gram1412_left_eq box27686_26_gram1412_right_eq box27686_26_gram1413_checked box27686_26_gram1418_checked

def box27686_26_gram1408 : Tree 12 := .split 0 0x0 1 7 (-95266550921493) box27686_26_gram1409 box27686_26_gram1412
private theorem box27686_26_gram1408_checked : box27686_26_gram1408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1392_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1408_run box27686_26_gram1408_left_eq box27686_26_gram1408_right_eq box27686_26_gram1409_checked box27686_26_gram1412_checked

def box27686_26_gram1392 : Tree 12 := .split 0 0x0 1 10 (95592158019744) box27686_26_gram1393 box27686_26_gram1408
private theorem box27686_26_gram1392_checked : box27686_26_gram1392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1391_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1392_run box27686_26_gram1392_left_eq box27686_26_gram1392_right_eq box27686_26_gram1393_checked box27686_26_gram1408_checked

private def box27686_26_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1391_right.bind (run row27686Orientation.signs 18 0x7132602150212130321082732130321021303210a2738230213032109173217332717031))).map Grid.toRows)
private def box27686_26_gram1425_run0 : Option (Grid 12) := box27686_26_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1425_run0_eq : (box27686_26_gram1391_right.bind (run row27686Orientation.signs 18 0x7132602150212130321082732130321021303210a2738230213032109173217332717031)) = box27686_26_gram1425_run0 := by decide +kernel

private theorem box27686_26_gram1425_run : box27686_26_gram1391_right.bind (run row27686Orientation.signs 18 0x7132602150212130321082732130321021303210a2738230213032109173217332717031) = box27686_26_gram1425_run0 :=
  box27686_26_gram1425_run0_eq

private def box27686_26_gram1425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1425_run0 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram1425_left : Option (Grid 12) := box27686_26_gram1425_leftRows.map Grid.ofRows
private theorem box27686_26_gram1425_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1425_run0 0 0 1 10 (95592158019744) false = box27686_26_gram1425_left := by decide +kernel

private def box27686_26_gram1425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1425_run0 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram1425_right : Option (Grid 12) := box27686_26_gram1425_rightRows.map Grid.ofRows
private theorem box27686_26_gram1425_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1425_run0 0 0 1 10 (95592158019744) true = box27686_26_gram1425_right := by decide +kernel

private def box27686_26_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1425_left.bind (run row27686Orientation.signs 3 0xa321a271a051))).map Grid.toRows)
private def box27686_26_gram1426_run0 : Option (Grid 12) := box27686_26_gram1426_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1426_run0_eq : (box27686_26_gram1425_left.bind (run row27686Orientation.signs 3 0xa321a271a051)) = box27686_26_gram1426_run0 := by decide +kernel

private theorem box27686_26_gram1426_run : box27686_26_gram1425_left.bind (run row27686Orientation.signs 3 0xa321a271a051) = box27686_26_gram1426_run0 :=
  box27686_26_gram1426_run0_eq

private def box27686_26_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1426_run0 0 0 1 7 (-93229041256627) false).map Grid.toRows)
private def box27686_26_gram1426_left : Option (Grid 12) := box27686_26_gram1426_leftRows.map Grid.ofRows
private theorem box27686_26_gram1426_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1426_run0 0 0 1 7 (-93229041256627) false = box27686_26_gram1426_left := by decide +kernel

private def box27686_26_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1426_run0 0 0 1 7 (-93229041256627) true).map Grid.toRows)
private def box27686_26_gram1426_right : Option (Grid 12) := box27686_26_gram1426_rightRows.map Grid.ofRows
private theorem box27686_26_gram1426_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1426_run0 0 0 1 7 (-93229041256627) true = box27686_26_gram1426_right := by decide +kernel

private def box27686_26_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1426_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_26_gram1427_run0 : Option (Grid 12) := box27686_26_gram1427_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1427_run0_eq : (box27686_26_gram1426_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_26_gram1427_run0 := by decide +kernel

private theorem box27686_26_gram1427_run : box27686_26_gram1426_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_26_gram1427_run0 :=
  box27686_26_gram1427_run0_eq

def box27686_26_gram1427 : Tree 12 := .close 1 0x3271
private theorem box27686_26_gram1427_checked : box27686_26_gram1427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1426_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1427_run (by decide +kernel)

private def box27686_26_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1426_right.bind (run row27686Orientation.signs 20 0x917497839183817387a1984184a08490984084a7a073807387a282a1a4718471a371a27187317031))).map Grid.toRows)
private def box27686_26_gram1428_run0 : Option (Grid 12) := box27686_26_gram1428_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1428_run0_eq : (box27686_26_gram1426_right.bind (run row27686Orientation.signs 20 0x917497839183817387a1984184a08490984084a7a073807387a282a1a4718471a371a27187317031)) = box27686_26_gram1428_run0 := by decide +kernel

private theorem box27686_26_gram1428_run : box27686_26_gram1426_right.bind (run row27686Orientation.signs 20 0x917497839183817387a1984184a08490984084a7a073807387a282a1a4718471a371a27187317031) = box27686_26_gram1428_run0 :=
  box27686_26_gram1428_run0_eq

def box27686_26_gram1428 : Tree 12 := .close 20 0x917497839183817387a1984184a08490984084a7a073807387a282a1a4718471a371a27187317031
private theorem box27686_26_gram1428_checked : box27686_26_gram1428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1426_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1428_run (by decide +kernel)

def box27686_26_gram1426 : Tree 12 := .split 3 0xa321a271a051 1 7 (-93229041256627) box27686_26_gram1427 box27686_26_gram1428
private theorem box27686_26_gram1426_checked : box27686_26_gram1426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1425_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1426_run box27686_26_gram1426_left_eq box27686_26_gram1426_right_eq box27686_26_gram1427_checked box27686_26_gram1428_checked

private def box27686_26_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1425_right.bind (run row27686Orientation.signs 7 0x6320a05160216173507375a16320))).map Grid.toRows)
private def box27686_26_gram1429_run0 : Option (Grid 12) := box27686_26_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1429_run0_eq : (box27686_26_gram1425_right.bind (run row27686Orientation.signs 7 0x6320a05160216173507375a16320)) = box27686_26_gram1429_run0 := by decide +kernel

private theorem box27686_26_gram1429_run : box27686_26_gram1425_right.bind (run row27686Orientation.signs 7 0x6320a05160216173507375a16320) = box27686_26_gram1429_run0 :=
  box27686_26_gram1429_run0_eq

private def box27686_26_gram1429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1429_run0 0 0 1 7 (-93229041256627) false).map Grid.toRows)
private def box27686_26_gram1429_left : Option (Grid 12) := box27686_26_gram1429_leftRows.map Grid.ofRows
private theorem box27686_26_gram1429_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1429_run0 0 0 1 7 (-93229041256627) false = box27686_26_gram1429_left := by decide +kernel

private def box27686_26_gram1429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1429_run0 0 0 1 7 (-93229041256627) true).map Grid.toRows)
private def box27686_26_gram1429_right : Option (Grid 12) := box27686_26_gram1429_rightRows.map Grid.ofRows
private theorem box27686_26_gram1429_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1429_run0 0 0 1 7 (-93229041256627) true = box27686_26_gram1429_right := by decide +kernel

private def box27686_26_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1429_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_26_gram1430_run0 : Option (Grid 12) := box27686_26_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1430_run0_eq : (box27686_26_gram1429_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_26_gram1430_run0 := by decide +kernel

private theorem box27686_26_gram1430_run : box27686_26_gram1429_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_26_gram1430_run0 :=
  box27686_26_gram1430_run0_eq

def box27686_26_gram1430 : Tree 12 := .close 1 0x3271
private theorem box27686_26_gram1430_checked : box27686_26_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1429_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1430_run (by decide +kernel)

private def box27686_26_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1429_right.bind (run row27686Orientation.signs 9 0x403143517653547184a775a1a4714371a271))).map Grid.toRows)
private def box27686_26_gram1431_run0 : Option (Grid 12) := box27686_26_gram1431_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1431_run0_eq : (box27686_26_gram1429_right.bind (run row27686Orientation.signs 9 0x403143517653547184a775a1a4714371a271)) = box27686_26_gram1431_run0 := by decide +kernel

private theorem box27686_26_gram1431_run : box27686_26_gram1429_right.bind (run row27686Orientation.signs 9 0x403143517653547184a775a1a4714371a271) = box27686_26_gram1431_run0 :=
  box27686_26_gram1431_run0_eq

private def box27686_26_gram1431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1431_run0 0 0 3 7 (102649413516536) false).map Grid.toRows)
private def box27686_26_gram1431_left : Option (Grid 12) := box27686_26_gram1431_leftRows.map Grid.ofRows
private theorem box27686_26_gram1431_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1431_run0 0 0 3 7 (102649413516536) false = box27686_26_gram1431_left := by decide +kernel

private def box27686_26_gram1431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1431_run0 0 0 3 7 (102649413516536) true).map Grid.toRows)
private def box27686_26_gram1431_right : Option (Grid 12) := box27686_26_gram1431_rightRows.map Grid.ofRows
private theorem box27686_26_gram1431_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1431_run0 0 0 3 7 (102649413516536) true = box27686_26_gram1431_right := by decide +kernel

private def box27686_26_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1431_left.bind (run row27686Orientation.signs 32 0x98b69671974186217621984086b996b861a581939173408196719741a6218621762184a08490984061a5917497838273807387a1a62187a084a08490984061a58073a62187a084a061a58073a62187a061a58073a62187a061a58073a62187a061a58073a62187a06173a0738073a3717031))).map Grid.toRows)
private def box27686_26_gram1432_run0 : Option (Grid 12) := box27686_26_gram1432_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1432_run0_eq : (box27686_26_gram1431_left.bind (run row27686Orientation.signs 32 0x98b69671974186217621984086b996b861a581939173408196719741a6218621762184a08490984061a5917497838273807387a1a62187a084a08490984061a58073a62187a084a061a58073a62187a061a58073a62187a061a58073a62187a061a58073a62187a06173a0738073a3717031)) = box27686_26_gram1432_run0 := by decide +kernel

private def box27686_26_gram1432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1432_run0.bind (run row27686Orientation.signs 25 0x98b69671974186217621984086b996b861a581939173408196719741a6218621762184a08490984061a59174978382738073))).map Grid.toRows)
private def box27686_26_gram1432_run32 : Option (Grid 12) := box27686_26_gram1432_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1432_run32_eq : (box27686_26_gram1432_run0.bind (run row27686Orientation.signs 25 0x98b69671974186217621984086b996b861a581939173408196719741a6218621762184a08490984061a59174978382738073)) = box27686_26_gram1432_run32 := by decide +kernel

private theorem box27686_26_gram1432_run : box27686_26_gram1431_left.bind (run row27686Orientation.signs 57 0x98b69671974186217621984086b996b861a581939173408196719741a6218621762184a08490984061a5917497838273807387a1a62187a084a08490984061a58073a62187a084a061a58073a62187a061a58073a62187a061a58073a62187a061a58073a62187a06173a0738073a3717031) = box27686_26_gram1432_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x98b69671974186217621984086b996b861a581939173408196719741a6218621762184a08490984061a5917497838273807387a1a62187a084a08490984061a58073a62187a084a061a58073a62187a061a58073a62187a061a58073a62187a061a58073a62187a06173a0738073a3717031 box27686_26_gram1432_run0_eq (box27686_26_gram1432_run32_eq)

def box27686_26_gram1432 : Tree 12 := .close 57 0x98b69671974186217621984086b996b861a581939173408196719741a6218621762184a08490984061a5917497838273807387a1a62187a084a08490984061a58073a62187a084a061a58073a62187a061a58073a62187a061a58073a62187a061a58073a62187a06173a0738073a3717031
private theorem box27686_26_gram1432_checked : box27686_26_gram1432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1431_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1432_run (by decide +kernel)

private def box27686_26_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1431_right.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_26_gram1433_run0 : Option (Grid 12) := box27686_26_gram1433_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1433_run0_eq : (box27686_26_gram1431_right.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_26_gram1433_run0 := by decide +kernel

private theorem box27686_26_gram1433_run : box27686_26_gram1431_right.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_26_gram1433_run0 :=
  box27686_26_gram1433_run0_eq

def box27686_26_gram1433 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_26_gram1433_checked : box27686_26_gram1433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1431_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1433_run (by decide +kernel)

def box27686_26_gram1431 : Tree 12 := .split 9 0x403143517653547184a775a1a4714371a271 3 7 (102649413516536) box27686_26_gram1432 box27686_26_gram1433
private theorem box27686_26_gram1431_checked : box27686_26_gram1431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1429_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1431_run box27686_26_gram1431_left_eq box27686_26_gram1431_right_eq box27686_26_gram1432_checked box27686_26_gram1433_checked

def box27686_26_gram1429 : Tree 12 := .split 7 0x6320a05160216173507375a16320 1 7 (-93229041256627) box27686_26_gram1430 box27686_26_gram1431
private theorem box27686_26_gram1429_checked : box27686_26_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1425_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1429_run box27686_26_gram1429_left_eq box27686_26_gram1429_right_eq box27686_26_gram1430_checked box27686_26_gram1431_checked

def box27686_26_gram1425 : Tree 12 := .split 18 0x7132602150212130321082732130321021303210a2738230213032109173217332717031 1 10 (95592158019744) box27686_26_gram1426 box27686_26_gram1429
private theorem box27686_26_gram1425_checked : box27686_26_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1391_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1425_run box27686_26_gram1425_left_eq box27686_26_gram1425_right_eq box27686_26_gram1426_checked box27686_26_gram1429_checked

def box27686_26_gram1391 : Tree 12 := .split 3 0x321021303271 3 7 (90857651920362) box27686_26_gram1392 box27686_26_gram1425
theorem box27686_26_gram1391_checked : box27686_26_gram1391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1390_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1391_run box27686_26_gram1391_left_eq box27686_26_gram1391_right_eq box27686_26_gram1392_checked box27686_26_gram1425_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
