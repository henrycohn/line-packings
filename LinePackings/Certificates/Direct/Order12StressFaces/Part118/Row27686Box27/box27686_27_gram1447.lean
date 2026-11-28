module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1446_left.bind (run row27686Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box27686_27_gram1447_run0 : Option (Grid 12) := box27686_27_gram1447_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1447_run0_eq : (box27686_27_gram1446_left.bind (run row27686Orientation.signs 2 0x32102130)) = box27686_27_gram1447_run0 := by decide +kernel

private theorem box27686_27_gram1447_run : box27686_27_gram1446_left.bind (run row27686Orientation.signs 2 0x32102130) = box27686_27_gram1447_run0 :=
  box27686_27_gram1447_run0_eq

private def box27686_27_gram1447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1447_run0 0 0 3 7 (91191764884487) false).map Grid.toRows)
private def box27686_27_gram1447_left : Option (Grid 12) := box27686_27_gram1447_leftRows.map Grid.ofRows
private theorem box27686_27_gram1447_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1447_run0 0 0 3 7 (91191764884487) false = box27686_27_gram1447_left := by decide +kernel

private def box27686_27_gram1447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1447_run0 0 0 3 7 (91191764884487) true).map Grid.toRows)
private def box27686_27_gram1447_right : Option (Grid 12) := box27686_27_gram1447_rightRows.map Grid.ofRows
private theorem box27686_27_gram1447_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1447_run0 0 0 3 7 (91191764884487) true = box27686_27_gram1447_right := by decide +kernel

private theorem box27686_27_gram1448_run : box27686_27_gram1447_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1447_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1447_left

private def box27686_27_gram1448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1447_left 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram1448_left : Option (Grid 12) := box27686_27_gram1448_leftRows.map Grid.ofRows
private theorem box27686_27_gram1448_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1447_left 0 0 1 10 (96003797649717) false = box27686_27_gram1448_left := by decide +kernel

private def box27686_27_gram1448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1447_left 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram1448_right : Option (Grid 12) := box27686_27_gram1448_rightRows.map Grid.ofRows
private theorem box27686_27_gram1448_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1447_left 0 0 1 10 (96003797649717) true = box27686_27_gram1448_right := by decide +kernel

private theorem box27686_27_gram1449_run : box27686_27_gram1448_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1448_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1448_left

private def box27686_27_gram1449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1448_left 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram1449_left : Option (Grid 12) := box27686_27_gram1449_leftRows.map Grid.ofRows
private theorem box27686_27_gram1449_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1448_left 0 0 1 7 (-95348848973888) false = box27686_27_gram1449_left := by decide +kernel

private def box27686_27_gram1449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1448_left 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram1449_right : Option (Grid 12) := box27686_27_gram1449_rightRows.map Grid.ofRows
private theorem box27686_27_gram1449_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1448_left 0 0 1 7 (-95348848973888) true = box27686_27_gram1449_right := by decide +kernel

private def box27686_27_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1449_left.bind (run row27686Orientation.signs 22 0xa271213032104031213032104351a051a94121303210a2732173507375a154a1a471a3714371327187317031))).map Grid.toRows)
private def box27686_27_gram1450_run0 : Option (Grid 12) := box27686_27_gram1450_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1450_run0_eq : (box27686_27_gram1449_left.bind (run row27686Orientation.signs 22 0xa271213032104031213032104351a051a94121303210a2732173507375a154a1a471a3714371327187317031)) = box27686_27_gram1450_run0 := by decide +kernel

private theorem box27686_27_gram1450_run : box27686_27_gram1449_left.bind (run row27686Orientation.signs 22 0xa271213032104031213032104351a051a94121303210a2732173507375a154a1a471a3714371327187317031) = box27686_27_gram1450_run0 :=
  box27686_27_gram1450_run0_eq

private def box27686_27_gram1450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1450_run0 0 0 3 7 (79414942789378) false).map Grid.toRows)
private def box27686_27_gram1450_left : Option (Grid 12) := box27686_27_gram1450_leftRows.map Grid.ofRows
private theorem box27686_27_gram1450_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1450_run0 0 0 3 7 (79414942789378) false = box27686_27_gram1450_left := by decide +kernel

private def box27686_27_gram1450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1450_run0 0 0 3 7 (79414942789378) true).map Grid.toRows)
private def box27686_27_gram1450_right : Option (Grid 12) := box27686_27_gram1450_rightRows.map Grid.ofRows
private theorem box27686_27_gram1450_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1450_run0 0 0 3 7 (79414942789378) true = box27686_27_gram1450_right := by decide +kernel

private def box27686_27_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1450_left.bind (run row27686Orientation.signs 5 0x84939830827380737031))).map Grid.toRows)
private def box27686_27_gram1451_run0 : Option (Grid 12) := box27686_27_gram1451_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1451_run0_eq : (box27686_27_gram1450_left.bind (run row27686Orientation.signs 5 0x84939830827380737031)) = box27686_27_gram1451_run0 := by decide +kernel

private theorem box27686_27_gram1451_run : box27686_27_gram1450_left.bind (run row27686Orientation.signs 5 0x84939830827380737031) = box27686_27_gram1451_run0 :=
  box27686_27_gram1451_run0_eq

private def box27686_27_gram1451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1451_run0 0 0 1 10 (84708178831131) false).map Grid.toRows)
private def box27686_27_gram1451_left : Option (Grid 12) := box27686_27_gram1451_leftRows.map Grid.ofRows
private theorem box27686_27_gram1451_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1451_run0 0 0 1 10 (84708178831131) false = box27686_27_gram1451_left := by decide +kernel

private def box27686_27_gram1451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1451_run0 0 0 1 10 (84708178831131) true).map Grid.toRows)
private def box27686_27_gram1451_right : Option (Grid 12) := box27686_27_gram1451_rightRows.map Grid.ofRows
private theorem box27686_27_gram1451_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1451_run0 0 0 1 10 (84708178831131) true = box27686_27_gram1451_right := by decide +kernel

private def box27686_27_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1451_left.bind (run row27686Orientation.signs 10 0x907497839083807387a198308073873282a1a271))).map Grid.toRows)
private def box27686_27_gram1452_run0 : Option (Grid 12) := box27686_27_gram1452_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1452_run0_eq : (box27686_27_gram1451_left.bind (run row27686Orientation.signs 10 0x907497839083807387a198308073873282a1a271)) = box27686_27_gram1452_run0 := by decide +kernel

private theorem box27686_27_gram1452_run : box27686_27_gram1451_left.bind (run row27686Orientation.signs 10 0x907497839083807387a198308073873282a1a271) = box27686_27_gram1452_run0 :=
  box27686_27_gram1452_run0_eq

def box27686_27_gram1452 : Tree 12 := .close 10 0x907497839083807387a198308073873282a1a271
private theorem box27686_27_gram1452_checked : box27686_27_gram1452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1451_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1452_run (by decide +kernel)

private def box27686_27_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1451_right.bind (run row27686Orientation.signs 17 0x8174849387a1435198a084a0a940984084a787a3a983a07354a1a471a051a341a321))).map Grid.toRows)
private def box27686_27_gram1453_run0 : Option (Grid 12) := box27686_27_gram1453_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1453_run0_eq : (box27686_27_gram1451_right.bind (run row27686Orientation.signs 17 0x8174849387a1435198a084a0a940984084a787a3a983a07354a1a471a051a341a321)) = box27686_27_gram1453_run0 := by decide +kernel

private theorem box27686_27_gram1453_run : box27686_27_gram1451_right.bind (run row27686Orientation.signs 17 0x8174849387a1435198a084a0a940984084a787a3a983a07354a1a471a051a341a321) = box27686_27_gram1453_run0 :=
  box27686_27_gram1453_run0_eq

def box27686_27_gram1453 : Tree 12 := .close 17 0x8174849387a1435198a084a0a940984084a787a3a983a07354a1a471a051a341a321
private theorem box27686_27_gram1453_checked : box27686_27_gram1453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1451_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1453_run (by decide +kernel)

def box27686_27_gram1451 : Tree 12 := .split 5 0x84939830827380737031 1 10 (84708178831131) box27686_27_gram1452 box27686_27_gram1453
private theorem box27686_27_gram1451_checked : box27686_27_gram1451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1450_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1451_run box27686_27_gram1451_left_eq box27686_27_gram1451_right_eq box27686_27_gram1452_checked box27686_27_gram1453_checked

private def box27686_27_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1450_right.bind (run row27686Orientation.signs 19 0x907497839083807387a19841403187a084a084a784939173a073807371324371327187317031))).map Grid.toRows)
private def box27686_27_gram1454_run0 : Option (Grid 12) := box27686_27_gram1454_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1454_run0_eq : (box27686_27_gram1450_right.bind (run row27686Orientation.signs 19 0x907497839083807387a19841403187a084a084a784939173a073807371324371327187317031)) = box27686_27_gram1454_run0 := by decide +kernel

private theorem box27686_27_gram1454_run : box27686_27_gram1450_right.bind (run row27686Orientation.signs 19 0x907497839083807387a19841403187a084a084a784939173a073807371324371327187317031) = box27686_27_gram1454_run0 :=
  box27686_27_gram1454_run0_eq

def box27686_27_gram1454 : Tree 12 := .close 19 0x907497839083807387a19841403187a084a084a784939173a073807371324371327187317031
private theorem box27686_27_gram1454_checked : box27686_27_gram1454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1450_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1454_run (by decide +kernel)

def box27686_27_gram1450 : Tree 12 := .split 22 0xa271213032104031213032104351a051a94121303210a2732173507375a154a1a471a3714371327187317031 3 7 (79414942789378) box27686_27_gram1451 box27686_27_gram1454
private theorem box27686_27_gram1450_checked : box27686_27_gram1450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1449_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1450_run box27686_27_gram1450_left_eq box27686_27_gram1450_right_eq box27686_27_gram1451_checked box27686_27_gram1454_checked

private def box27686_27_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1449_right.bind (run row27686Orientation.signs 3 0x4351547175a1))).map Grid.toRows)
private def box27686_27_gram1455_run0 : Option (Grid 12) := box27686_27_gram1455_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1455_run0_eq : (box27686_27_gram1449_right.bind (run row27686Orientation.signs 3 0x4351547175a1)) = box27686_27_gram1455_run0 := by decide +kernel

private theorem box27686_27_gram1455_run : box27686_27_gram1449_right.bind (run row27686Orientation.signs 3 0x4351547175a1) = box27686_27_gram1455_run0 :=
  box27686_27_gram1455_run0_eq

private def box27686_27_gram1455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1455_run0 0 0 3 7 (79414942789378) false).map Grid.toRows)
private def box27686_27_gram1455_left : Option (Grid 12) := box27686_27_gram1455_leftRows.map Grid.ofRows
private theorem box27686_27_gram1455_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1455_run0 0 0 3 7 (79414942789378) false = box27686_27_gram1455_left := by decide +kernel

private def box27686_27_gram1455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1455_run0 0 0 3 7 (79414942789378) true).map Grid.toRows)
private def box27686_27_gram1455_right : Option (Grid 12) := box27686_27_gram1455_rightRows.map Grid.ofRows
private theorem box27686_27_gram1455_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1455_run0 0 0 3 7 (79414942789378) true = box27686_27_gram1455_right := by decide +kernel

private def box27686_27_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1455_left.bind (run row27686Orientation.signs 4 0x4031849343717031))).map Grid.toRows)
private def box27686_27_gram1456_run0 : Option (Grid 12) := box27686_27_gram1456_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1456_run0_eq : (box27686_27_gram1455_left.bind (run row27686Orientation.signs 4 0x4031849343717031)) = box27686_27_gram1456_run0 := by decide +kernel

private theorem box27686_27_gram1456_run : box27686_27_gram1455_left.bind (run row27686Orientation.signs 4 0x4031849343717031) = box27686_27_gram1456_run0 :=
  box27686_27_gram1456_run0_eq

private def box27686_27_gram1456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1456_run0 0 0 1 10 (84708178831131) false).map Grid.toRows)
private def box27686_27_gram1456_left : Option (Grid 12) := box27686_27_gram1456_leftRows.map Grid.ofRows
private theorem box27686_27_gram1456_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1456_run0 0 0 1 10 (84708178831131) false = box27686_27_gram1456_left := by decide +kernel

private def box27686_27_gram1456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1456_run0 0 0 1 10 (84708178831131) true).map Grid.toRows)
private def box27686_27_gram1456_right : Option (Grid 12) := box27686_27_gram1456_rightRows.map Grid.ofRows
private theorem box27686_27_gram1456_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1456_run0 0 0 1 10 (84708178831131) true = box27686_27_gram1456_right := by decide +kernel

private def box27686_27_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1456_left.bind (run row27686Orientation.signs 9 0x81748741849098308473807387a187a3a371))).map Grid.toRows)
private def box27686_27_gram1457_run0 : Option (Grid 12) := box27686_27_gram1457_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1457_run0_eq : (box27686_27_gram1456_left.bind (run row27686Orientation.signs 9 0x81748741849098308473807387a187a3a371)) = box27686_27_gram1457_run0 := by decide +kernel

private theorem box27686_27_gram1457_run : box27686_27_gram1456_left.bind (run row27686Orientation.signs 9 0x81748741849098308473807387a187a3a371) = box27686_27_gram1457_run0 :=
  box27686_27_gram1457_run0_eq

def box27686_27_gram1457 : Tree 12 := .close 9 0x81748741849098308473807387a187a3a371
private theorem box27686_27_gram1457_checked : box27686_27_gram1457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1456_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1457_run (by decide +kernel)

private def box27686_27_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1456_right.bind (run row27686Orientation.signs 13 0xa1848174a481847184a084909830a073807387a187a3a471a371))).map Grid.toRows)
private def box27686_27_gram1458_run0 : Option (Grid 12) := box27686_27_gram1458_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1458_run0_eq : (box27686_27_gram1456_right.bind (run row27686Orientation.signs 13 0xa1848174a481847184a084909830a073807387a187a3a471a371)) = box27686_27_gram1458_run0 := by decide +kernel

private theorem box27686_27_gram1458_run : box27686_27_gram1456_right.bind (run row27686Orientation.signs 13 0xa1848174a481847184a084909830a073807387a187a3a471a371) = box27686_27_gram1458_run0 :=
  box27686_27_gram1458_run0_eq

def box27686_27_gram1458 : Tree 12 := .close 13 0xa1848174a481847184a084909830a073807387a187a3a471a371
private theorem box27686_27_gram1458_checked : box27686_27_gram1458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1456_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1458_run (by decide +kernel)

def box27686_27_gram1456 : Tree 12 := .split 4 0x4031849343717031 1 10 (84708178831131) box27686_27_gram1457 box27686_27_gram1458
private theorem box27686_27_gram1456_checked : box27686_27_gram1456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1455_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1456_run box27686_27_gram1456_left_eq box27686_27_gram1456_right_eq box27686_27_gram1457_checked box27686_27_gram1458_checked

private def box27686_27_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1455_right.bind (run row27686Orientation.signs 3 0x507387317031))).map Grid.toRows)
private def box27686_27_gram1459_run0 : Option (Grid 12) := box27686_27_gram1459_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1459_run0_eq : (box27686_27_gram1455_right.bind (run row27686Orientation.signs 3 0x507387317031)) = box27686_27_gram1459_run0 := by decide +kernel

private theorem box27686_27_gram1459_run : box27686_27_gram1455_right.bind (run row27686Orientation.signs 3 0x507387317031) = box27686_27_gram1459_run0 :=
  box27686_27_gram1459_run0_eq

private def box27686_27_gram1459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1459_run0 0 0 1 10 (84708178831131) false).map Grid.toRows)
private def box27686_27_gram1459_left : Option (Grid 12) := box27686_27_gram1459_leftRows.map Grid.ofRows
private theorem box27686_27_gram1459_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1459_run0 0 0 1 10 (84708178831131) false = box27686_27_gram1459_left := by decide +kernel

private def box27686_27_gram1459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1459_run0 0 0 1 10 (84708178831131) true).map Grid.toRows)
private def box27686_27_gram1459_right : Option (Grid 12) := box27686_27_gram1459_rightRows.map Grid.ofRows
private theorem box27686_27_gram1459_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1459_run0 0 0 1 10 (84708178831131) true = box27686_27_gram1459_right := by decide +kernel

private def box27686_27_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1459_left.bind (run row27686Orientation.signs 13 0x874184a08490983090838173807387a187a3a073a471a371a051))).map Grid.toRows)
private def box27686_27_gram1460_run0 : Option (Grid 12) := box27686_27_gram1460_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1460_run0_eq : (box27686_27_gram1459_left.bind (run row27686Orientation.signs 13 0x874184a08490983090838173807387a187a3a073a471a371a051)) = box27686_27_gram1460_run0 := by decide +kernel

private theorem box27686_27_gram1460_run : box27686_27_gram1459_left.bind (run row27686Orientation.signs 13 0x874184a08490983090838173807387a187a3a073a471a371a051) = box27686_27_gram1460_run0 :=
  box27686_27_gram1460_run0_eq

def box27686_27_gram1460 : Tree 12 := .close 13 0x874184a08490983090838173807387a187a3a073a471a371a051
private theorem box27686_27_gram1460_checked : box27686_27_gram1460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1459_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1460_run (by decide +kernel)

private def box27686_27_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1459_right.bind (run row27686Orientation.signs 3 0xa941a471a051))).map Grid.toRows)
private def box27686_27_gram1461_run0 : Option (Grid 12) := box27686_27_gram1461_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1461_run0_eq : (box27686_27_gram1459_right.bind (run row27686Orientation.signs 3 0xa941a471a051)) = box27686_27_gram1461_run0 := by decide +kernel

private theorem box27686_27_gram1461_run : box27686_27_gram1459_right.bind (run row27686Orientation.signs 3 0xa941a471a051) = box27686_27_gram1461_run0 :=
  box27686_27_gram1461_run0_eq

private def box27686_27_gram1461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1461_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1461_left : Option (Grid 12) := box27686_27_gram1461_leftRows.map Grid.ofRows
private theorem box27686_27_gram1461_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1461_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1461_left := by decide +kernel

private def box27686_27_gram1461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1461_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1461_right : Option (Grid 12) := box27686_27_gram1461_rightRows.map Grid.ofRows
private theorem box27686_27_gram1461_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1461_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1461_right := by decide +kernel

private def box27686_27_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1461_left.bind (run row27686Orientation.signs 18 0x907497839083807387a1403198a0a940984084a787a38493a983a0738073a37143717031))).map Grid.toRows)
private def box27686_27_gram1462_run0 : Option (Grid 12) := box27686_27_gram1462_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1462_run0_eq : (box27686_27_gram1461_left.bind (run row27686Orientation.signs 18 0x907497839083807387a1403198a0a940984084a787a38493a983a0738073a37143717031)) = box27686_27_gram1462_run0 := by decide +kernel

private theorem box27686_27_gram1462_run : box27686_27_gram1461_left.bind (run row27686Orientation.signs 18 0x907497839083807387a1403198a0a940984084a787a38493a983a0738073a37143717031) = box27686_27_gram1462_run0 :=
  box27686_27_gram1462_run0_eq

def box27686_27_gram1462 : Tree 12 := .close 18 0x907497839083807387a1403198a0a940984084a787a38493a983a0738073a37143717031
private theorem box27686_27_gram1462_checked : box27686_27_gram1462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1461_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1462_run (by decide +kernel)

private def box27686_27_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1461_right.bind (run row27686Orientation.signs 16 0x81748493817387a198a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1463_run0 : Option (Grid 12) := box27686_27_gram1463_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1463_run0_eq : (box27686_27_gram1461_right.bind (run row27686Orientation.signs 16 0x81748493817387a198a0a940984084a787a380a38493a073a471a37143717031)) = box27686_27_gram1463_run0 := by decide +kernel

private theorem box27686_27_gram1463_run : box27686_27_gram1461_right.bind (run row27686Orientation.signs 16 0x81748493817387a198a0a940984084a787a380a38493a073a471a37143717031) = box27686_27_gram1463_run0 :=
  box27686_27_gram1463_run0_eq

def box27686_27_gram1463 : Tree 12 := .close 16 0x81748493817387a198a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_27_gram1463_checked : box27686_27_gram1463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1461_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1463_run (by decide +kernel)

def box27686_27_gram1461 : Tree 12 := .split 3 0xa941a471a051 1 7 (-84162388267941) box27686_27_gram1462 box27686_27_gram1463
private theorem box27686_27_gram1461_checked : box27686_27_gram1461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1459_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1461_run box27686_27_gram1461_left_eq box27686_27_gram1461_right_eq box27686_27_gram1462_checked box27686_27_gram1463_checked

def box27686_27_gram1459 : Tree 12 := .split 3 0x507387317031 1 10 (84708178831131) box27686_27_gram1460 box27686_27_gram1461
private theorem box27686_27_gram1459_checked : box27686_27_gram1459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1455_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1459_run box27686_27_gram1459_left_eq box27686_27_gram1459_right_eq box27686_27_gram1460_checked box27686_27_gram1461_checked

def box27686_27_gram1455 : Tree 12 := .split 3 0x4351547175a1 3 7 (79414942789378) box27686_27_gram1456 box27686_27_gram1459
private theorem box27686_27_gram1455_checked : box27686_27_gram1455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1449_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1455_run box27686_27_gram1455_left_eq box27686_27_gram1455_right_eq box27686_27_gram1456_checked box27686_27_gram1459_checked

def box27686_27_gram1449 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram1450 box27686_27_gram1455
private theorem box27686_27_gram1449_checked : box27686_27_gram1449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1448_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1449_run box27686_27_gram1449_left_eq box27686_27_gram1449_right_eq box27686_27_gram1450_checked box27686_27_gram1455_checked

private theorem box27686_27_gram1464_run : box27686_27_gram1448_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1448_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1448_right

private def box27686_27_gram1464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1448_right 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram1464_left : Option (Grid 12) := box27686_27_gram1464_leftRows.map Grid.ofRows
private theorem box27686_27_gram1464_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1448_right 0 0 1 7 (-95348848973888) false = box27686_27_gram1464_left := by decide +kernel

private def box27686_27_gram1464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1448_right 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram1464_right : Option (Grid 12) := box27686_27_gram1464_rightRows.map Grid.ofRows
private theorem box27686_27_gram1464_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1448_right 0 0 1 7 (-95348848973888) true = box27686_27_gram1464_right := by decide +kernel

private def box27686_27_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1464_left.bind (run row27686Orientation.signs 16 0xa34140313210435121303210a0512130507375a154a1a4714371327187317031))).map Grid.toRows)
private def box27686_27_gram1465_run0 : Option (Grid 12) := box27686_27_gram1465_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1465_run0_eq : (box27686_27_gram1464_left.bind (run row27686Orientation.signs 16 0xa34140313210435121303210a0512130507375a154a1a4714371327187317031)) = box27686_27_gram1465_run0 := by decide +kernel

private theorem box27686_27_gram1465_run : box27686_27_gram1464_left.bind (run row27686Orientation.signs 16 0xa34140313210435121303210a0512130507375a154a1a4714371327187317031) = box27686_27_gram1465_run0 :=
  box27686_27_gram1465_run0_eq

private def box27686_27_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1465_run0 0 0 3 7 (79414942789378) false).map Grid.toRows)
private def box27686_27_gram1465_left : Option (Grid 12) := box27686_27_gram1465_leftRows.map Grid.ofRows
private theorem box27686_27_gram1465_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1465_run0 0 0 3 7 (79414942789378) false = box27686_27_gram1465_left := by decide +kernel

private def box27686_27_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1465_run0 0 0 3 7 (79414942789378) true).map Grid.toRows)
private def box27686_27_gram1465_right : Option (Grid 12) := box27686_27_gram1465_rightRows.map Grid.ofRows
private theorem box27686_27_gram1465_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1465_run0 0 0 3 7 (79414942789378) true = box27686_27_gram1465_right := by decide +kernel

private def box27686_27_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1465_left.bind (run row27686Orientation.signs 30 0xa980a94090a880a4a084807387a084a0a4908490a980a9409840a084807387a084a08490a98098408493807387a084a084a7807387a0a07380737031))).map Grid.toRows)
private def box27686_27_gram1466_run0 : Option (Grid 12) := box27686_27_gram1466_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1466_run0_eq : (box27686_27_gram1465_left.bind (run row27686Orientation.signs 30 0xa980a94090a880a4a084807387a084a0a4908490a980a9409840a084807387a084a08490a98098408493807387a084a084a7807387a0a07380737031)) = box27686_27_gram1466_run0 := by decide +kernel

private theorem box27686_27_gram1466_run : box27686_27_gram1465_left.bind (run row27686Orientation.signs 30 0xa980a94090a880a4a084807387a084a0a4908490a980a9409840a084807387a084a08490a98098408493807387a084a084a7807387a0a07380737031) = box27686_27_gram1466_run0 :=
  box27686_27_gram1466_run0_eq

def box27686_27_gram1466 : Tree 12 := .close 30 0xa980a94090a880a4a084807387a084a0a4908490a980a9409840a084807387a084a08490a98098408493807387a084a084a7807387a0a07380737031
private theorem box27686_27_gram1466_checked : box27686_27_gram1466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1465_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1466_run (by decide +kernel)

private def box27686_27_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1465_right.bind (run row27686Orientation.signs 20 0xa084849380737032a47143713271984187a084a084a771a584939173a07380737132703232717531))).map Grid.toRows)
private def box27686_27_gram1467_run0 : Option (Grid 12) := box27686_27_gram1467_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1467_run0_eq : (box27686_27_gram1465_right.bind (run row27686Orientation.signs 20 0xa084849380737032a47143713271984187a084a084a771a584939173a07380737132703232717531)) = box27686_27_gram1467_run0 := by decide +kernel

private theorem box27686_27_gram1467_run : box27686_27_gram1465_right.bind (run row27686Orientation.signs 20 0xa084849380737032a47143713271984187a084a084a771a584939173a07380737132703232717531) = box27686_27_gram1467_run0 :=
  box27686_27_gram1467_run0_eq

def box27686_27_gram1467 : Tree 12 := .close 20 0xa084849380737032a47143713271984187a084a084a771a584939173a07380737132703232717531
private theorem box27686_27_gram1467_checked : box27686_27_gram1467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1465_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1467_run (by decide +kernel)

def box27686_27_gram1465 : Tree 12 := .split 16 0xa34140313210435121303210a0512130507375a154a1a4714371327187317031 3 7 (79414942789378) box27686_27_gram1466 box27686_27_gram1467
private theorem box27686_27_gram1465_checked : box27686_27_gram1465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1464_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1465_run box27686_27_gram1465_left_eq box27686_27_gram1465_right_eq box27686_27_gram1466_checked box27686_27_gram1467_checked

private def box27686_27_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1464_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031))).map Grid.toRows)
private def box27686_27_gram1468_run0 : Option (Grid 12) := box27686_27_gram1468_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1468_run0_eq : (box27686_27_gram1464_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031)) = box27686_27_gram1468_run0 := by decide +kernel

private theorem box27686_27_gram1468_run : box27686_27_gram1464_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031) = box27686_27_gram1468_run0 :=
  box27686_27_gram1468_run0_eq

private def box27686_27_gram1468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1468_run0 0 0 3 7 (79414942789378) false).map Grid.toRows)
private def box27686_27_gram1468_left : Option (Grid 12) := box27686_27_gram1468_leftRows.map Grid.ofRows
private theorem box27686_27_gram1468_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1468_run0 0 0 3 7 (79414942789378) false = box27686_27_gram1468_left := by decide +kernel

private def box27686_27_gram1468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1468_run0 0 0 3 7 (79414942789378) true).map Grid.toRows)
private def box27686_27_gram1468_right : Option (Grid 12) := box27686_27_gram1468_rightRows.map Grid.ofRows
private theorem box27686_27_gram1468_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1468_run0 0 0 3 7 (79414942789378) true = box27686_27_gram1468_right := by decide +kernel

private def box27686_27_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1468_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_27_gram1469_run0 : Option (Grid 12) := box27686_27_gram1469_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1469_run0_eq : (box27686_27_gram1468_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_27_gram1469_run0 := by decide +kernel

private theorem box27686_27_gram1469_run : box27686_27_gram1468_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_27_gram1469_run0 :=
  box27686_27_gram1469_run0_eq

private def box27686_27_gram1469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1469_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1469_left : Option (Grid 12) := box27686_27_gram1469_leftRows.map Grid.ofRows
private theorem box27686_27_gram1469_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1469_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1469_left := by decide +kernel

private def box27686_27_gram1469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1469_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1469_right : Option (Grid 12) := box27686_27_gram1469_rightRows.map Grid.ofRows
private theorem box27686_27_gram1469_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1469_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1469_right := by decide +kernel

private def box27686_27_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1469_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_27_gram1470_run0 : Option (Grid 12) := box27686_27_gram1470_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1470_run0_eq : (box27686_27_gram1469_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_27_gram1470_run0 := by decide +kernel

private theorem box27686_27_gram1470_run : box27686_27_gram1469_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_27_gram1470_run0 :=
  box27686_27_gram1470_run0_eq

private def box27686_27_gram1470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1470_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1470_left : Option (Grid 12) := box27686_27_gram1470_leftRows.map Grid.ofRows
private theorem box27686_27_gram1470_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1470_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1470_left := by decide +kernel

private def box27686_27_gram1470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1470_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1470_right : Option (Grid 12) := box27686_27_gram1470_rightRows.map Grid.ofRows
private theorem box27686_27_gram1470_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1470_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1470_right := by decide +kernel

private def box27686_27_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1470_left.bind (run row27686Orientation.signs 16 0xa0848493807387a184a0984084a787a38493a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_27_gram1471_run0 : Option (Grid 12) := box27686_27_gram1471_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1471_run0_eq : (box27686_27_gram1470_left.bind (run row27686Orientation.signs 16 0xa0848493807387a184a0984084a787a38493a0738073a471a371437187317031)) = box27686_27_gram1471_run0 := by decide +kernel

private theorem box27686_27_gram1471_run : box27686_27_gram1470_left.bind (run row27686Orientation.signs 16 0xa0848493807387a184a0984084a787a38493a0738073a471a371437187317031) = box27686_27_gram1471_run0 :=
  box27686_27_gram1471_run0_eq

def box27686_27_gram1471 : Tree 12 := .close 16 0xa0848493807387a184a0984084a787a38493a0738073a471a371437187317031
private theorem box27686_27_gram1471_checked : box27686_27_gram1471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1470_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1471_run (by decide +kernel)

private def box27686_27_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1470_right.bind (run row27686Orientation.signs 16 0xa910a08491748493a983978384a084909830a073807387a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1472_run0 : Option (Grid 12) := box27686_27_gram1472_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1472_run0_eq : (box27686_27_gram1470_right.bind (run row27686Orientation.signs 16 0xa910a08491748493a983978384a084909830a073807387a1a471a37143717031)) = box27686_27_gram1472_run0 := by decide +kernel

private theorem box27686_27_gram1472_run : box27686_27_gram1470_right.bind (run row27686Orientation.signs 16 0xa910a08491748493a983978384a084909830a073807387a1a471a37143717031) = box27686_27_gram1472_run0 :=
  box27686_27_gram1472_run0_eq

def box27686_27_gram1472 : Tree 12 := .close 16 0xa910a08491748493a983978384a084909830a073807387a1a471a37143717031
private theorem box27686_27_gram1472_checked : box27686_27_gram1472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1470_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1472_run (by decide +kernel)

def box27686_27_gram1470 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-84162388267941) box27686_27_gram1471 box27686_27_gram1472
private theorem box27686_27_gram1470_checked : box27686_27_gram1470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1469_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1470_run box27686_27_gram1470_left_eq box27686_27_gram1470_right_eq box27686_27_gram1471_checked box27686_27_gram1472_checked

private def box27686_27_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1469_right.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_27_gram1473_run0 : Option (Grid 12) := box27686_27_gram1473_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1473_run0_eq : (box27686_27_gram1469_right.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_27_gram1473_run0 := by decide +kernel

private theorem box27686_27_gram1473_run : box27686_27_gram1469_right.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_27_gram1473_run0 :=
  box27686_27_gram1473_run0_eq

private def box27686_27_gram1473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1473_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1473_left : Option (Grid 12) := box27686_27_gram1473_leftRows.map Grid.ofRows
private theorem box27686_27_gram1473_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1473_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1473_left := by decide +kernel

private def box27686_27_gram1473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1473_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1473_right : Option (Grid 12) := box27686_27_gram1473_rightRows.map Grid.ofRows
private theorem box27686_27_gram1473_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1473_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1473_right := by decide +kernel

private def box27686_27_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1473_left.bind (run row27686Orientation.signs 22 0xa980a94090a840a880a4a0848493a983807387a198a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1474_run0 : Option (Grid 12) := box27686_27_gram1474_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1474_run0_eq : (box27686_27_gram1473_left.bind (run row27686Orientation.signs 22 0xa980a94090a840a880a4a0848493a983807387a198a0a940984084a787a380a38493a073a471a37143717031)) = box27686_27_gram1474_run0 := by decide +kernel

private theorem box27686_27_gram1474_run : box27686_27_gram1473_left.bind (run row27686Orientation.signs 22 0xa980a94090a840a880a4a0848493a983807387a198a0a940984084a787a380a38493a073a471a37143717031) = box27686_27_gram1474_run0 :=
  box27686_27_gram1474_run0_eq

def box27686_27_gram1474 : Tree 12 := .close 22 0xa980a94090a840a880a4a0848493a983807387a198a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_27_gram1474_checked : box27686_27_gram1474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1473_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1474_run (by decide +kernel)

private def box27686_27_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1473_right.bind (run row27686Orientation.signs 32 0xa981a97198719731917481939783917387a1917498a381939783917387a1874198a084a0917484938193a9839783807387a198a0a9409840983084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1475_run0 : Option (Grid 12) := box27686_27_gram1475_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1475_run0_eq : (box27686_27_gram1473_right.bind (run row27686Orientation.signs 32 0xa981a97198719731917481939783917387a1917498a381939783917387a1874198a084a0917484938193a9839783807387a198a0a9409840983084a787a380a3a0739143a471a37143717031)) = box27686_27_gram1475_run0 := by decide +kernel

private def box27686_27_gram1475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1475_run0.bind (run row27686Orientation.signs 6 0xa981a9719871973191748193))).map Grid.toRows)
private def box27686_27_gram1475_run32 : Option (Grid 12) := box27686_27_gram1475_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1475_run32_eq : (box27686_27_gram1475_run0.bind (run row27686Orientation.signs 6 0xa981a9719871973191748193)) = box27686_27_gram1475_run32 := by decide +kernel

private theorem box27686_27_gram1475_run : box27686_27_gram1473_right.bind (run row27686Orientation.signs 38 0xa981a97198719731917481939783917387a1917498a381939783917387a1874198a084a0917484938193a9839783807387a198a0a9409840983084a787a380a3a0739143a471a37143717031) = box27686_27_gram1475_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa981a97198719731917481939783917387a1917498a381939783917387a1874198a084a0917484938193a9839783807387a198a0a9409840983084a787a380a3a0739143a471a37143717031 box27686_27_gram1475_run0_eq (box27686_27_gram1475_run32_eq)

def box27686_27_gram1475 : Tree 12 := .close 38 0xa981a97198719731917481939783917387a1917498a381939783917387a1874198a084a0917484938193a9839783807387a198a0a9409840983084a787a380a3a0739143a471a37143717031
private theorem box27686_27_gram1475_checked : box27686_27_gram1475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1473_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1475_run (by decide +kernel)

def box27686_27_gram1473 : Tree 12 := .split 2 0xa051a941 1 7 (-84162388267941) box27686_27_gram1474 box27686_27_gram1475
private theorem box27686_27_gram1473_checked : box27686_27_gram1473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1469_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1473_run box27686_27_gram1473_left_eq box27686_27_gram1473_right_eq box27686_27_gram1474_checked box27686_27_gram1475_checked

def box27686_27_gram1469 : Tree 12 := .split 2 0x40314371 1 10 (107299416468302) box27686_27_gram1470 box27686_27_gram1473
private theorem box27686_27_gram1469_checked : box27686_27_gram1469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1468_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1469_run box27686_27_gram1469_left_eq box27686_27_gram1469_right_eq box27686_27_gram1470_checked box27686_27_gram1473_checked

private def box27686_27_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1468_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_27_gram1476_run0 : Option (Grid 12) := box27686_27_gram1476_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1476_run0_eq : (box27686_27_gram1468_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_27_gram1476_run0 := by decide +kernel

private theorem box27686_27_gram1476_run : box27686_27_gram1468_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_27_gram1476_run0 :=
  box27686_27_gram1476_run0_eq

private def box27686_27_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1476_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1476_left : Option (Grid 12) := box27686_27_gram1476_leftRows.map Grid.ofRows
private theorem box27686_27_gram1476_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1476_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1476_left := by decide +kernel

private def box27686_27_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1476_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1476_right : Option (Grid 12) := box27686_27_gram1476_rightRows.map Grid.ofRows
private theorem box27686_27_gram1476_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1476_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1476_right := by decide +kernel

private def box27686_27_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1476_left.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_27_gram1477_run0 : Option (Grid 12) := box27686_27_gram1477_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1477_run0_eq : (box27686_27_gram1476_left.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_27_gram1477_run0 := by decide +kernel

private theorem box27686_27_gram1477_run : box27686_27_gram1476_left.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_27_gram1477_run0 :=
  box27686_27_gram1477_run0_eq

private def box27686_27_gram1477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1477_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1477_left : Option (Grid 12) := box27686_27_gram1477_leftRows.map Grid.ofRows
private theorem box27686_27_gram1477_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1477_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1477_left := by decide +kernel

private def box27686_27_gram1477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1477_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1477_right : Option (Grid 12) := box27686_27_gram1477_rightRows.map Grid.ofRows
private theorem box27686_27_gram1477_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1477_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1477_right := by decide +kernel

private def box27686_27_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1477_left.bind (run row27686Orientation.signs 16 0x9174978387a198a0a940984084a787a38493a9839173a0738073a37187317031))).map Grid.toRows)
private def box27686_27_gram1478_run0 : Option (Grid 12) := box27686_27_gram1478_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1478_run0_eq : (box27686_27_gram1477_left.bind (run row27686Orientation.signs 16 0x9174978387a198a0a940984084a787a38493a9839173a0738073a37187317031)) = box27686_27_gram1478_run0 := by decide +kernel

private theorem box27686_27_gram1478_run : box27686_27_gram1477_left.bind (run row27686Orientation.signs 16 0x9174978387a198a0a940984084a787a38493a9839173a0738073a37187317031) = box27686_27_gram1478_run0 :=
  box27686_27_gram1478_run0_eq

def box27686_27_gram1478 : Tree 12 := .close 16 0x9174978387a198a0a940984084a787a38493a9839173a0738073a37187317031
private theorem box27686_27_gram1478_checked : box27686_27_gram1478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1477_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1478_run (by decide +kernel)

private def box27686_27_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1477_right.bind (run row27686Orientation.signs 22 0xa980a910a084917484939783807387a198a084a0a940984084a787a380a38493a073a471a371437187317031))).map Grid.toRows)
private def box27686_27_gram1479_run0 : Option (Grid 12) := box27686_27_gram1479_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1479_run0_eq : (box27686_27_gram1477_right.bind (run row27686Orientation.signs 22 0xa980a910a084917484939783807387a198a084a0a940984084a787a380a38493a073a471a371437187317031)) = box27686_27_gram1479_run0 := by decide +kernel

private theorem box27686_27_gram1479_run : box27686_27_gram1477_right.bind (run row27686Orientation.signs 22 0xa980a910a084917484939783807387a198a084a0a940984084a787a380a38493a073a471a371437187317031) = box27686_27_gram1479_run0 :=
  box27686_27_gram1479_run0_eq

def box27686_27_gram1479 : Tree 12 := .close 22 0xa980a910a084917484939783807387a198a084a0a940984084a787a380a38493a073a471a371437187317031
private theorem box27686_27_gram1479_checked : box27686_27_gram1479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1477_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1479_run (by decide +kernel)

def box27686_27_gram1477 : Tree 12 := .split 2 0xa051a941 1 7 (-84162388267941) box27686_27_gram1478 box27686_27_gram1479
private theorem box27686_27_gram1477_checked : box27686_27_gram1477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1476_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1477_run box27686_27_gram1477_left_eq box27686_27_gram1477_right_eq box27686_27_gram1478_checked box27686_27_gram1479_checked

private def box27686_27_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1476_right.bind (run row27686Orientation.signs 5 0x4031435175a154a1a051))).map Grid.toRows)
private def box27686_27_gram1480_run0 : Option (Grid 12) := box27686_27_gram1480_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1480_run0_eq : (box27686_27_gram1476_right.bind (run row27686Orientation.signs 5 0x4031435175a154a1a051)) = box27686_27_gram1480_run0 := by decide +kernel

private theorem box27686_27_gram1480_run : box27686_27_gram1476_right.bind (run row27686Orientation.signs 5 0x4031435175a154a1a051) = box27686_27_gram1480_run0 :=
  box27686_27_gram1480_run0_eq

private def box27686_27_gram1480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1480_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1480_left : Option (Grid 12) := box27686_27_gram1480_leftRows.map Grid.ofRows
private theorem box27686_27_gram1480_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1480_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1480_left := by decide +kernel

private def box27686_27_gram1480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1480_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1480_right : Option (Grid 12) := box27686_27_gram1480_rightRows.map Grid.ofRows
private theorem box27686_27_gram1480_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1480_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1480_right := by decide +kernel

private def box27686_27_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1480_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031))).map Grid.toRows)
private def box27686_27_gram1481_run0 : Option (Grid 12) := box27686_27_gram1481_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1481_run0_eq : (box27686_27_gram1480_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031)) = box27686_27_gram1481_run0 := by decide +kernel

private theorem box27686_27_gram1481_run : box27686_27_gram1480_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031) = box27686_27_gram1481_run0 :=
  box27686_27_gram1481_run0_eq

def box27686_27_gram1481 : Tree 12 := .close 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031
private theorem box27686_27_gram1481_checked : box27686_27_gram1481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1480_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1481_run (by decide +kernel)

private def box27686_27_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1480_right.bind (run row27686Orientation.signs 32 0x71a881a787a48193917387a1874184a0a4908490a980984090a8a0849174819397838073984387a184a0a940a0849174849381939783807387a1403198a084a0a940983084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1482_run0 : Option (Grid 12) := box27686_27_gram1482_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1482_run0_eq : (box27686_27_gram1480_right.bind (run row27686Orientation.signs 32 0x71a881a787a48193917387a1874184a0a4908490a980984090a8a0849174819397838073984387a184a0a940a0849174849381939783807387a1403198a084a0a940983084a787a380a3a0739143a471a37143717031)) = box27686_27_gram1482_run0 := by decide +kernel

private def box27686_27_gram1482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1482_run0.bind (run row27686Orientation.signs 11 0x71a881a787a48193917387a1874184a0a4908490a980))).map Grid.toRows)
private def box27686_27_gram1482_run32 : Option (Grid 12) := box27686_27_gram1482_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1482_run32_eq : (box27686_27_gram1482_run0.bind (run row27686Orientation.signs 11 0x71a881a787a48193917387a1874184a0a4908490a980)) = box27686_27_gram1482_run32 := by decide +kernel

private theorem box27686_27_gram1482_run : box27686_27_gram1480_right.bind (run row27686Orientation.signs 43 0x71a881a787a48193917387a1874184a0a4908490a980984090a8a0849174819397838073984387a184a0a940a0849174849381939783807387a1403198a084a0a940983084a787a380a3a0739143a471a37143717031) = box27686_27_gram1482_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x71a881a787a48193917387a1874184a0a4908490a980984090a8a0849174819397838073984387a184a0a940a0849174849381939783807387a1403198a084a0a940983084a787a380a3a0739143a471a37143717031 box27686_27_gram1482_run0_eq (box27686_27_gram1482_run32_eq)

def box27686_27_gram1482 : Tree 12 := .close 43 0x71a881a787a48193917387a1874184a0a4908490a980984090a8a0849174819397838073984387a184a0a940a0849174849381939783807387a1403198a084a0a940983084a787a380a3a0739143a471a37143717031
private theorem box27686_27_gram1482_checked : box27686_27_gram1482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1480_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1482_run (by decide +kernel)

def box27686_27_gram1480 : Tree 12 := .split 5 0x4031435175a154a1a051 1 7 (-84162388267941) box27686_27_gram1481 box27686_27_gram1482
private theorem box27686_27_gram1480_checked : box27686_27_gram1480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1476_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1480_run box27686_27_gram1480_left_eq box27686_27_gram1480_right_eq box27686_27_gram1481_checked box27686_27_gram1482_checked

def box27686_27_gram1476 : Tree 12 := .split 1 0x4371 1 10 (107299416468302) box27686_27_gram1477 box27686_27_gram1480
private theorem box27686_27_gram1476_checked : box27686_27_gram1476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1468_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1476_run box27686_27_gram1476_left_eq box27686_27_gram1476_right_eq box27686_27_gram1477_checked box27686_27_gram1480_checked

def box27686_27_gram1468 : Tree 12 := .split 6 0x5073435175a154a1a4717031 3 7 (79414942789378) box27686_27_gram1469 box27686_27_gram1476
private theorem box27686_27_gram1468_checked : box27686_27_gram1468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1464_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1468_run box27686_27_gram1468_left_eq box27686_27_gram1468_right_eq box27686_27_gram1469_checked box27686_27_gram1476_checked

def box27686_27_gram1464 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram1465 box27686_27_gram1468
private theorem box27686_27_gram1464_checked : box27686_27_gram1464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1448_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1464_run box27686_27_gram1464_left_eq box27686_27_gram1464_right_eq box27686_27_gram1465_checked box27686_27_gram1468_checked

def box27686_27_gram1448 : Tree 12 := .split 0 0x0 1 10 (96003797649717) box27686_27_gram1449 box27686_27_gram1464
private theorem box27686_27_gram1448_checked : box27686_27_gram1448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1447_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1448_run box27686_27_gram1448_left_eq box27686_27_gram1448_right_eq box27686_27_gram1449_checked box27686_27_gram1464_checked

private def box27686_27_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1447_right.bind (run row27686Orientation.signs 16 0x21303210827321303210602121303210a2738230213032109173217332717031))).map Grid.toRows)
private def box27686_27_gram1483_run0 : Option (Grid 12) := box27686_27_gram1483_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1483_run0_eq : (box27686_27_gram1447_right.bind (run row27686Orientation.signs 16 0x21303210827321303210602121303210a2738230213032109173217332717031)) = box27686_27_gram1483_run0 := by decide +kernel

private theorem box27686_27_gram1483_run : box27686_27_gram1447_right.bind (run row27686Orientation.signs 16 0x21303210827321303210602121303210a2738230213032109173217332717031) = box27686_27_gram1483_run0 :=
  box27686_27_gram1483_run0_eq

private def box27686_27_gram1483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1483_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram1483_left : Option (Grid 12) := box27686_27_gram1483_leftRows.map Grid.ofRows
private theorem box27686_27_gram1483_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1483_run0 0 0 1 10 (96003797649717) false = box27686_27_gram1483_left := by decide +kernel

private def box27686_27_gram1483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1483_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram1483_right : Option (Grid 12) := box27686_27_gram1483_rightRows.map Grid.ofRows
private theorem box27686_27_gram1483_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1483_run0 0 0 1 10 (96003797649717) true = box27686_27_gram1483_right := by decide +kernel

private def box27686_27_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1483_left.bind (run row27686Orientation.signs 2 0xa0515021))).map Grid.toRows)
private def box27686_27_gram1484_run0 : Option (Grid 12) := box27686_27_gram1484_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1484_run0_eq : (box27686_27_gram1483_left.bind (run row27686Orientation.signs 2 0xa0515021)) = box27686_27_gram1484_run0 := by decide +kernel

private theorem box27686_27_gram1484_run : box27686_27_gram1483_left.bind (run row27686Orientation.signs 2 0xa0515021) = box27686_27_gram1484_run0 :=
  box27686_27_gram1484_run0_eq

private def box27686_27_gram1484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1484_run0 0 0 1 7 (-92402063083811) false).map Grid.toRows)
private def box27686_27_gram1484_left : Option (Grid 12) := box27686_27_gram1484_leftRows.map Grid.ofRows
private theorem box27686_27_gram1484_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1484_run0 0 0 1 7 (-92402063083811) false = box27686_27_gram1484_left := by decide +kernel

private def box27686_27_gram1484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1484_run0 0 0 1 7 (-92402063083811) true).map Grid.toRows)
private def box27686_27_gram1484_right : Option (Grid 12) := box27686_27_gram1484_rightRows.map Grid.ofRows
private theorem box27686_27_gram1484_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1484_run0 0 0 1 7 (-92402063083811) true = box27686_27_gram1484_right := by decide +kernel

private def box27686_27_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1484_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_27_gram1485_run0 : Option (Grid 12) := box27686_27_gram1485_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1485_run0_eq : (box27686_27_gram1484_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_27_gram1485_run0 := by decide +kernel

private theorem box27686_27_gram1485_run : box27686_27_gram1484_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_27_gram1485_run0 :=
  box27686_27_gram1485_run0_eq

def box27686_27_gram1485 : Tree 12 := .close 1 0x3271
private theorem box27686_27_gram1485_checked : box27686_27_gram1485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1484_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1485_run (by decide +kernel)

private def box27686_27_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1484_right.bind (run row27686Orientation.signs 23 0x987197417194917497839183817387a1984184a08490983084a7a073807387a282a1a4718471a371a27187317031))).map Grid.toRows)
private def box27686_27_gram1486_run0 : Option (Grid 12) := box27686_27_gram1486_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1486_run0_eq : (box27686_27_gram1484_right.bind (run row27686Orientation.signs 23 0x987197417194917497839183817387a1984184a08490983084a7a073807387a282a1a4718471a371a27187317031)) = box27686_27_gram1486_run0 := by decide +kernel

private theorem box27686_27_gram1486_run : box27686_27_gram1484_right.bind (run row27686Orientation.signs 23 0x987197417194917497839183817387a1984184a08490983084a7a073807387a282a1a4718471a371a27187317031) = box27686_27_gram1486_run0 :=
  box27686_27_gram1486_run0_eq

def box27686_27_gram1486 : Tree 12 := .close 23 0x987197417194917497839183817387a1984184a08490983084a7a073807387a282a1a4718471a371a27187317031
private theorem box27686_27_gram1486_checked : box27686_27_gram1486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1484_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1486_run (by decide +kernel)

def box27686_27_gram1484 : Tree 12 := .split 2 0xa0515021 1 7 (-92402063083811) box27686_27_gram1485 box27686_27_gram1486
private theorem box27686_27_gram1484_checked : box27686_27_gram1484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1483_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1484_run box27686_27_gram1484_left_eq box27686_27_gram1484_right_eq box27686_27_gram1485_checked box27686_27_gram1486_checked

private def box27686_27_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1483_right.bind (run row27686Orientation.signs 9 0x617363207653a05160216173507375a16320))).map Grid.toRows)
private def box27686_27_gram1487_run0 : Option (Grid 12) := box27686_27_gram1487_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1487_run0_eq : (box27686_27_gram1483_right.bind (run row27686Orientation.signs 9 0x617363207653a05160216173507375a16320)) = box27686_27_gram1487_run0 := by decide +kernel

private theorem box27686_27_gram1487_run : box27686_27_gram1483_right.bind (run row27686Orientation.signs 9 0x617363207653a05160216173507375a16320) = box27686_27_gram1487_run0 :=
  box27686_27_gram1487_run0_eq

private def box27686_27_gram1487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1487_run0 0 0 1 7 (-92402063083811) false).map Grid.toRows)
private def box27686_27_gram1487_left : Option (Grid 12) := box27686_27_gram1487_leftRows.map Grid.ofRows
private theorem box27686_27_gram1487_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1487_run0 0 0 1 7 (-92402063083811) false = box27686_27_gram1487_left := by decide +kernel

private def box27686_27_gram1487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1487_run0 0 0 1 7 (-92402063083811) true).map Grid.toRows)
private def box27686_27_gram1487_right : Option (Grid 12) := box27686_27_gram1487_rightRows.map Grid.ofRows
private theorem box27686_27_gram1487_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1487_run0 0 0 1 7 (-92402063083811) true = box27686_27_gram1487_right := by decide +kernel

private def box27686_27_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1487_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_27_gram1488_run0 : Option (Grid 12) := box27686_27_gram1488_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1488_run0_eq : (box27686_27_gram1487_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_27_gram1488_run0 := by decide +kernel

private theorem box27686_27_gram1488_run : box27686_27_gram1487_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_27_gram1488_run0 :=
  box27686_27_gram1488_run0_eq

def box27686_27_gram1488 : Tree 12 := .close 1 0x3271
private theorem box27686_27_gram1488_checked : box27686_27_gram1488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1487_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1488_run (by decide +kernel)

private def box27686_27_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1487_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a584934031a621984061a58493435154717051a621a32184a0983084a7a073807375a1a471a3714371a271974187317031))).map Grid.toRows)
private def box27686_27_gram1489_run0 : Option (Grid 12) := box27686_27_gram1489_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1489_run0_eq : (box27686_27_gram1487_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a584934031a621984061a58493435154717051a621a32184a0983084a7a073807375a1a471a3714371a271974187317031)) = box27686_27_gram1489_run0 := by decide +kernel

private def box27686_27_gram1489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1489_run0.bind (run row27686Orientation.signs 9 0x61a5a62161a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_27_gram1489_run32 : Option (Grid 12) := box27686_27_gram1489_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1489_run32_eq : (box27686_27_gram1489_run0.bind (run row27686Orientation.signs 9 0x61a5a62161a5a62161a5a62161a5a62161a5)) = box27686_27_gram1489_run32 := by decide +kernel

private theorem box27686_27_gram1489_run : box27686_27_gram1487_right.bind (run row27686Orientation.signs 41 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a584934031a621984061a58493435154717051a621a32184a0983084a7a073807375a1a471a3714371a271974187317031) = box27686_27_gram1489_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a584934031a621984061a58493435154717051a621a32184a0983084a7a073807375a1a471a3714371a271974187317031 box27686_27_gram1489_run0_eq (box27686_27_gram1489_run32_eq)

private def box27686_27_gram1489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1489_run32 0 0 3 7 (102968586979595) false).map Grid.toRows)
private def box27686_27_gram1489_left : Option (Grid 12) := box27686_27_gram1489_leftRows.map Grid.ofRows
private theorem box27686_27_gram1489_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1489_run32 0 0 3 7 (102968586979595) false = box27686_27_gram1489_left := by decide +kernel

private def box27686_27_gram1489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1489_run32 0 0 3 7 (102968586979595) true).map Grid.toRows)
private def box27686_27_gram1489_right : Option (Grid 12) := box27686_27_gram1489_rightRows.map Grid.ofRows
private theorem box27686_27_gram1489_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1489_run32 0 0 3 7 (102968586979595) true = box27686_27_gram1489_right := by decide +kernel

private def box27686_27_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1489_left.bind (run row27686Orientation.signs 32 0x90a898b6807387a1862187a086b996b8827380739671826187a0984086b996b861a580739671a6218621762187a084a08490984061a5807382a1a62187a084a082a08490984061a58073a62187a084a061a58073a62187a0a940974061a5a9839173a0738073a3717031a621))).map Grid.toRows)
private def box27686_27_gram1490_run0 : Option (Grid 12) := box27686_27_gram1490_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1490_run0_eq : (box27686_27_gram1489_left.bind (run row27686Orientation.signs 32 0x90a898b6807387a1862187a086b996b8827380739671826187a0984086b996b861a580739671a6218621762187a084a08490984061a5807382a1a62187a084a082a08490984061a58073a62187a084a061a58073a62187a0a940974061a5a9839173a0738073a3717031a621)) = box27686_27_gram1490_run0 := by decide +kernel

private def box27686_27_gram1490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1490_run0.bind (run row27686Orientation.signs 22 0x90a898b6807387a1862187a086b996b8827380739671826187a0984086b996b861a580739671a62186217621))).map Grid.toRows)
private def box27686_27_gram1490_run32 : Option (Grid 12) := box27686_27_gram1490_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1490_run32_eq : (box27686_27_gram1490_run0.bind (run row27686Orientation.signs 22 0x90a898b6807387a1862187a086b996b8827380739671826187a0984086b996b861a580739671a62186217621)) = box27686_27_gram1490_run32 := by decide +kernel

private theorem box27686_27_gram1490_run : box27686_27_gram1489_left.bind (run row27686Orientation.signs 54 0x90a898b6807387a1862187a086b996b8827380739671826187a0984086b996b861a580739671a6218621762187a084a08490984061a5807382a1a62187a084a082a08490984061a58073a62187a084a061a58073a62187a0a940974061a5a9839173a0738073a3717031a621) = box27686_27_gram1490_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x90a898b6807387a1862187a086b996b8827380739671826187a0984086b996b861a580739671a6218621762187a084a08490984061a5807382a1a62187a084a082a08490984061a58073a62187a084a061a58073a62187a0a940974061a5a9839173a0738073a3717031a621 box27686_27_gram1490_run0_eq (box27686_27_gram1490_run32_eq)

def box27686_27_gram1490 : Tree 12 := .close 54 0x90a898b6807387a1862187a086b996b8827380739671826187a0984086b996b861a580739671a6218621762187a084a08490984061a5807382a1a62187a084a082a08490984061a58073a62187a084a061a58073a62187a0a940974061a5a9839173a0738073a3717031a621
private theorem box27686_27_gram1490_checked : box27686_27_gram1490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1489_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1490_run (by decide +kernel)

private def box27686_27_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1489_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_27_gram1491_run0 : Option (Grid 12) := box27686_27_gram1491_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1491_run0_eq : (box27686_27_gram1489_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_27_gram1491_run0 := by decide +kernel

private theorem box27686_27_gram1491_run : box27686_27_gram1489_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_27_gram1491_run0 :=
  box27686_27_gram1491_run0_eq

def box27686_27_gram1491 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_27_gram1491_checked : box27686_27_gram1491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1489_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1491_run (by decide +kernel)

def box27686_27_gram1489 : Tree 12 := .split 41 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a584934031a621984061a58493435154717051a621a32184a0983084a7a073807375a1a471a3714371a271974187317031 3 7 (102968586979595) box27686_27_gram1490 box27686_27_gram1491
private theorem box27686_27_gram1489_checked : box27686_27_gram1489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1487_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1489_run box27686_27_gram1489_left_eq box27686_27_gram1489_right_eq box27686_27_gram1490_checked box27686_27_gram1491_checked

def box27686_27_gram1487 : Tree 12 := .split 9 0x617363207653a05160216173507375a16320 1 7 (-92402063083811) box27686_27_gram1488 box27686_27_gram1489
private theorem box27686_27_gram1487_checked : box27686_27_gram1487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1483_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1487_run box27686_27_gram1487_left_eq box27686_27_gram1487_right_eq box27686_27_gram1488_checked box27686_27_gram1489_checked

def box27686_27_gram1483 : Tree 12 := .split 16 0x21303210827321303210602121303210a2738230213032109173217332717031 1 10 (96003797649717) box27686_27_gram1484 box27686_27_gram1487
private theorem box27686_27_gram1483_checked : box27686_27_gram1483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1447_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1483_run box27686_27_gram1483_left_eq box27686_27_gram1483_right_eq box27686_27_gram1484_checked box27686_27_gram1487_checked

def box27686_27_gram1447 : Tree 12 := .split 2 0x32102130 3 7 (91191764884487) box27686_27_gram1448 box27686_27_gram1483
theorem box27686_27_gram1447_checked : box27686_27_gram1447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1446_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1447_run box27686_27_gram1447_left_eq box27686_27_gram1447_right_eq box27686_27_gram1448_checked box27686_27_gram1483_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
