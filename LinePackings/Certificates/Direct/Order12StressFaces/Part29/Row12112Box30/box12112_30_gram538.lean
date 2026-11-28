module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram537_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_30_gram538_run0 : Option (Grid 12) := box12112_30_gram538_run0Rows.map Grid.ofRows
private theorem box12112_30_gram538_run0_eq : (box12112_30_gram537_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_30_gram538_run0 := by decide +kernel

private theorem box12112_30_gram538_run : box12112_30_gram537_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_30_gram538_run0 :=
  box12112_30_gram538_run0_eq

private def box12112_30_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram538_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram538_left : Option (Grid 12) := box12112_30_gram538_leftRows.map Grid.ofRows
private theorem box12112_30_gram538_left_eq : splitChild? row12112Orientation.signs box12112_30_gram538_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram538_left := by decide +kernel

private def box12112_30_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram538_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram538_right : Option (Grid 12) := box12112_30_gram538_rightRows.map Grid.ofRows
private theorem box12112_30_gram538_right_eq : splitChild? row12112Orientation.signs box12112_30_gram538_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram538_right := by decide +kernel

private theorem box12112_30_gram539_run : box12112_30_gram538_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram538_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram538_left

private def box12112_30_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram538_left 0 0 2 3 (77102596854238) false).map Grid.toRows)
private def box12112_30_gram539_left : Option (Grid 12) := box12112_30_gram539_leftRows.map Grid.ofRows
private theorem box12112_30_gram539_left_eq : splitChild? row12112Orientation.signs box12112_30_gram538_left 0 0 2 3 (77102596854238) false = box12112_30_gram539_left := by decide +kernel

private def box12112_30_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram538_left 0 0 2 3 (77102596854238) true).map Grid.toRows)
private def box12112_30_gram539_right : Option (Grid 12) := box12112_30_gram539_rightRows.map Grid.ofRows
private theorem box12112_30_gram539_right_eq : splitChild? row12112Orientation.signs box12112_30_gram538_left 0 0 2 3 (77102596854238) true = box12112_30_gram539_right := by decide +kernel

private def box12112_30_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram539_left.bind (run row12112Orientation.signs 5 0x51325162653261322130))).map Grid.toRows)
private def box12112_30_gram540_run0 : Option (Grid 12) := box12112_30_gram540_run0Rows.map Grid.ofRows
private theorem box12112_30_gram540_run0_eq : (box12112_30_gram539_left.bind (run row12112Orientation.signs 5 0x51325162653261322130)) = box12112_30_gram540_run0 := by decide +kernel

private theorem box12112_30_gram540_run : box12112_30_gram539_left.bind (run row12112Orientation.signs 5 0x51325162653261322130) = box12112_30_gram540_run0 :=
  box12112_30_gram540_run0_eq

private def box12112_30_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram540_run0 0 0 3 6 (-13386241291612) false).map Grid.toRows)
private def box12112_30_gram540_left : Option (Grid 12) := box12112_30_gram540_leftRows.map Grid.ofRows
private theorem box12112_30_gram540_left_eq : splitChild? row12112Orientation.signs box12112_30_gram540_run0 0 0 3 6 (-13386241291612) false = box12112_30_gram540_left := by decide +kernel

private def box12112_30_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram540_run0 0 0 3 6 (-13386241291612) true).map Grid.toRows)
private def box12112_30_gram540_right : Option (Grid 12) := box12112_30_gram540_rightRows.map Grid.ofRows
private theorem box12112_30_gram540_right_eq : splitChild? row12112Orientation.signs box12112_30_gram540_run0 0 0 3 6 (-13386241291612) true = box12112_30_gram540_right := by decide +kernel

private def box12112_30_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram540_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_30_gram541_run0 : Option (Grid 12) := box12112_30_gram541_run0Rows.map Grid.ofRows
private theorem box12112_30_gram541_run0_eq : (box12112_30_gram540_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_30_gram541_run0 := by decide +kernel

private theorem box12112_30_gram541_run : box12112_30_gram540_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_30_gram541_run0 :=
  box12112_30_gram541_run0_eq

private def box12112_30_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram541_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram541_left : Option (Grid 12) := box12112_30_gram541_leftRows.map Grid.ofRows
private theorem box12112_30_gram541_left_eq : splitChild? row12112Orientation.signs box12112_30_gram541_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram541_left := by decide +kernel

private def box12112_30_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram541_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram541_right : Option (Grid 12) := box12112_30_gram541_rightRows.map Grid.ofRows
private theorem box12112_30_gram541_right_eq : splitChild? row12112Orientation.signs box12112_30_gram541_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram541_right := by decide +kernel

private def box12112_30_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram541_left.bind (run row12112Orientation.signs 4 0x8673817371327283))).map Grid.toRows)
private def box12112_30_gram542_run0 : Option (Grid 12) := box12112_30_gram542_run0Rows.map Grid.ofRows
private theorem box12112_30_gram542_run0_eq : (box12112_30_gram541_left.bind (run row12112Orientation.signs 4 0x8673817371327283)) = box12112_30_gram542_run0 := by decide +kernel

private theorem box12112_30_gram542_run : box12112_30_gram541_left.bind (run row12112Orientation.signs 4 0x8673817371327283) = box12112_30_gram542_run0 :=
  box12112_30_gram542_run0_eq

private def box12112_30_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram542_run0 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram542_left : Option (Grid 12) := box12112_30_gram542_leftRows.map Grid.ofRows
private theorem box12112_30_gram542_left_eq : splitChild? row12112Orientation.signs box12112_30_gram542_run0 0 0 2 3 (69231559370798) false = box12112_30_gram542_left := by decide +kernel

private def box12112_30_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram542_run0 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram542_right : Option (Grid 12) := box12112_30_gram542_rightRows.map Grid.ofRows
private theorem box12112_30_gram542_right_eq : splitChild? row12112Orientation.signs box12112_30_gram542_run0 0 0 2 3 (69231559370798) true = box12112_30_gram542_right := by decide +kernel

private def box12112_30_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram542_left.bind (run row12112Orientation.signs 32 0x864384928462436264814281436142518641432186906480549690866582956284914391927190714251918293629062928672838063518286326532813271326132703260322130))).map Grid.toRows)
private def box12112_30_gram543_run0 : Option (Grid 12) := box12112_30_gram543_run0Rows.map Grid.ofRows
private theorem box12112_30_gram543_run0_eq : (box12112_30_gram542_left.bind (run row12112Orientation.signs 32 0x864384928462436264814281436142518641432186906480549690866582956284914391927190714251918293629062928672838063518286326532813271326132703260322130)) = box12112_30_gram543_run0 := by decide +kernel

private def box12112_30_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram543_run0.bind (run row12112Orientation.signs 4 0x8643849284624362))).map Grid.toRows)
private def box12112_30_gram543_run32 : Option (Grid 12) := box12112_30_gram543_run32Rows.map Grid.ofRows
private theorem box12112_30_gram543_run32_eq : (box12112_30_gram543_run0.bind (run row12112Orientation.signs 4 0x8643849284624362)) = box12112_30_gram543_run32 := by decide +kernel

private theorem box12112_30_gram543_run : box12112_30_gram542_left.bind (run row12112Orientation.signs 36 0x864384928462436264814281436142518641432186906480549690866582956284914391927190714251918293629062928672838063518286326532813271326132703260322130) = box12112_30_gram543_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x864384928462436264814281436142518641432186906480549690866582956284914391927190714251918293629062928672838063518286326532813271326132703260322130 box12112_30_gram543_run0_eq (box12112_30_gram543_run32_eq)

def box12112_30_gram543 : Tree 12 := .close 36 0x864384928462436264814281436142518641432186906480549690866582956284914391927190714251918293629062928672838063518286326532813271326132703260322130
private theorem box12112_30_gram543_checked : box12112_30_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram542_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram543_run (by decide +kernel)

private def box12112_30_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram542_right.bind (run row12112Orientation.signs 19 0x6198819686929182813292719286728391838673817393628632763281327132613292712130))).map Grid.toRows)
private def box12112_30_gram544_run0 : Option (Grid 12) := box12112_30_gram544_run0Rows.map Grid.ofRows
private theorem box12112_30_gram544_run0_eq : (box12112_30_gram542_right.bind (run row12112Orientation.signs 19 0x6198819686929182813292719286728391838673817393628632763281327132613292712130)) = box12112_30_gram544_run0 := by decide +kernel

private theorem box12112_30_gram544_run : box12112_30_gram542_right.bind (run row12112Orientation.signs 19 0x6198819686929182813292719286728391838673817393628632763281327132613292712130) = box12112_30_gram544_run0 :=
  box12112_30_gram544_run0_eq

def box12112_30_gram544 : Tree 12 := .close 19 0x6198819686929182813292719286728391838673817393628632763281327132613292712130
private theorem box12112_30_gram544_checked : box12112_30_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram542_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram544_run (by decide +kernel)

def box12112_30_gram542 : Tree 12 := .split 4 0x8673817371327283 2 3 (69231559370798) box12112_30_gram543 box12112_30_gram544
private theorem box12112_30_gram542_checked : box12112_30_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram541_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram542_run box12112_30_gram542_left_eq box12112_30_gram542_right_eq box12112_30_gram543_checked box12112_30_gram544_checked

private def box12112_30_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram541_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b276b165768386324285728386528152))).map Grid.toRows)
private def box12112_30_gram545_run0 : Option (Grid 12) := box12112_30_gram545_run0Rows.map Grid.ofRows
private theorem box12112_30_gram545_run0_eq : (box12112_30_gram541_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b276b165768386324285728386528152)) = box12112_30_gram545_run0 := by decide +kernel

private theorem box12112_30_gram545_run : box12112_30_gram541_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b276b165768386324285728386528152) = box12112_30_gram545_run0 :=
  box12112_30_gram545_run0_eq

private def box12112_30_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram545_run0 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram545_left : Option (Grid 12) := box12112_30_gram545_leftRows.map Grid.ofRows
private theorem box12112_30_gram545_left_eq : splitChild? row12112Orientation.signs box12112_30_gram545_run0 0 0 2 3 (69231559370798) false = box12112_30_gram545_left := by decide +kernel

private def box12112_30_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram545_run0 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram545_right : Option (Grid 12) := box12112_30_gram545_rightRows.map Grid.ofRows
private theorem box12112_30_gram545_right_eq : splitChild? row12112Orientation.signs box12112_30_gram545_run0 0 0 2 3 (69231559370798) true = box12112_30_gram545_right := by decide +kernel

private def box12112_30_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram545_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132))).map Grid.toRows)
private def box12112_30_gram546_run0 : Option (Grid 12) := box12112_30_gram546_run0Rows.map Grid.ofRows
private theorem box12112_30_gram546_run0_eq : (box12112_30_gram545_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132)) = box12112_30_gram546_run0 := by decide +kernel

private theorem box12112_30_gram546_run : box12112_30_gram545_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132) = box12112_30_gram546_run0 :=
  box12112_30_gram546_run0_eq

def box12112_30_gram546 : Tree 12 := .close 6 0x819491828461863281326132
private theorem box12112_30_gram546_checked : box12112_30_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram545_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram546_run (by decide +kernel)

private def box12112_30_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram545_right.bind (run row12112Orientation.signs 32 0xb194b983b873b372b172b9629362b432713272b14391b27192714251b821b3215496b1a5a194b563b263a9829182b372b17295629362653271329271a2519286a19472837183b263538291825182b3728632813251322130))).map Grid.toRows)
private def box12112_30_gram547_run0 : Option (Grid 12) := box12112_30_gram547_run0Rows.map Grid.ofRows
private theorem box12112_30_gram547_run0_eq : (box12112_30_gram545_right.bind (run row12112Orientation.signs 32 0xb194b983b873b372b172b9629362b432713272b14391b27192714251b821b3215496b1a5a194b563b263a9829182b372b17295629362653271329271a2519286a19472837183b263538291825182b3728632813251322130)) = box12112_30_gram547_run0 := by decide +kernel

private def box12112_30_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram547_run0.bind (run row12112Orientation.signs 12 0xb194b983b873b372b172b9629362b432713272b14391b271))).map Grid.toRows)
private def box12112_30_gram547_run32 : Option (Grid 12) := box12112_30_gram547_run32Rows.map Grid.ofRows
private theorem box12112_30_gram547_run32_eq : (box12112_30_gram547_run0.bind (run row12112Orientation.signs 12 0xb194b983b873b372b172b9629362b432713272b14391b271)) = box12112_30_gram547_run32 := by decide +kernel

private theorem box12112_30_gram547_run : box12112_30_gram545_right.bind (run row12112Orientation.signs 44 0xb194b983b873b372b172b9629362b432713272b14391b27192714251b821b3215496b1a5a194b563b263a9829182b372b17295629362653271329271a2519286a19472837183b263538291825182b3728632813251322130) = box12112_30_gram547_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb194b983b873b372b172b9629362b432713272b14391b27192714251b821b3215496b1a5a194b563b263a9829182b372b17295629362653271329271a2519286a19472837183b263538291825182b3728632813251322130 box12112_30_gram547_run0_eq (box12112_30_gram547_run32_eq)

def box12112_30_gram547 : Tree 12 := .close 44 0xb194b983b873b372b172b9629362b432713272b14391b27192714251b821b3215496b1a5a194b563b263a9829182b372b17295629362653271329271a2519286a19472837183b263538291825182b3728632813251322130
private theorem box12112_30_gram547_checked : box12112_30_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram545_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram547_run (by decide +kernel)

def box12112_30_gram545 : Tree 12 := .split 14 0xb263b372b263b372b263b372b276b165768386324285728386528152 2 3 (69231559370798) box12112_30_gram546 box12112_30_gram547
private theorem box12112_30_gram545_checked : box12112_30_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram541_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram545_run box12112_30_gram545_left_eq box12112_30_gram545_right_eq box12112_30_gram546_checked box12112_30_gram547_checked

def box12112_30_gram541 : Tree 12 := .split 1 0x7263 2 8 (-108467895340889) box12112_30_gram542 box12112_30_gram545
private theorem box12112_30_gram541_checked : box12112_30_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram540_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram541_run box12112_30_gram541_left_eq box12112_30_gram541_right_eq box12112_30_gram542_checked box12112_30_gram545_checked

private theorem box12112_30_gram548_run : box12112_30_gram540_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram540_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram540_right

private def box12112_30_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram540_right 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram548_left : Option (Grid 12) := box12112_30_gram548_leftRows.map Grid.ofRows
private theorem box12112_30_gram548_left_eq : splitChild? row12112Orientation.signs box12112_30_gram540_right 0 0 2 8 (-108467895340889) false = box12112_30_gram548_left := by decide +kernel

private def box12112_30_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram540_right 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram548_right : Option (Grid 12) := box12112_30_gram548_rightRows.map Grid.ofRows
private theorem box12112_30_gram548_right_eq : splitChild? row12112Orientation.signs box12112_30_gram540_right 0 0 2 8 (-108467895340889) true = box12112_30_gram548_right := by decide +kernel

private def box12112_30_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram548_left.bind (run row12112Orientation.signs 4 0x8652653272835382))).map Grid.toRows)
private def box12112_30_gram549_run0 : Option (Grid 12) := box12112_30_gram549_run0Rows.map Grid.ofRows
private theorem box12112_30_gram549_run0_eq : (box12112_30_gram548_left.bind (run row12112Orientation.signs 4 0x8652653272835382)) = box12112_30_gram549_run0 := by decide +kernel

private theorem box12112_30_gram549_run : box12112_30_gram548_left.bind (run row12112Orientation.signs 4 0x8652653272835382) = box12112_30_gram549_run0 :=
  box12112_30_gram549_run0_eq

private def box12112_30_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram549_run0 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram549_left : Option (Grid 12) := box12112_30_gram549_leftRows.map Grid.ofRows
private theorem box12112_30_gram549_left_eq : splitChild? row12112Orientation.signs box12112_30_gram549_run0 0 0 2 3 (69231559370798) false = box12112_30_gram549_left := by decide +kernel

private def box12112_30_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram549_run0 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram549_right : Option (Grid 12) := box12112_30_gram549_rightRows.map Grid.ofRows
private theorem box12112_30_gram549_right_eq : splitChild? row12112Orientation.signs box12112_30_gram549_run0 0 0 2 3 (69231559370798) true = box12112_30_gram549_right := by decide +kernel

private def box12112_30_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram549_left.bind (run row12112Orientation.signs 26 0xb1a5a194b563a982b372b1729271a251a194b2639182b37265328132713251329286b276b16576837283b2638163538286322130))).map Grid.toRows)
private def box12112_30_gram550_run0 : Option (Grid 12) := box12112_30_gram550_run0Rows.map Grid.ofRows
private theorem box12112_30_gram550_run0_eq : (box12112_30_gram549_left.bind (run row12112Orientation.signs 26 0xb1a5a194b563a982b372b1729271a251a194b2639182b37265328132713251329286b276b16576837283b2638163538286322130)) = box12112_30_gram550_run0 := by decide +kernel

private theorem box12112_30_gram550_run : box12112_30_gram549_left.bind (run row12112Orientation.signs 26 0xb1a5a194b563a982b372b1729271a251a194b2639182b37265328132713251329286b276b16576837283b2638163538286322130) = box12112_30_gram550_run0 :=
  box12112_30_gram550_run0_eq

def box12112_30_gram550 : Tree 12 := .close 26 0xb1a5a194b563a982b372b1729271a251a194b2639182b37265328132713251329286b276b16576837283b2638163538286322130
private theorem box12112_30_gram550_checked : box12112_30_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram549_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram550_run (by decide +kernel)

private def box12112_30_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram549_right.bind (run row12112Orientation.signs 32 0x864186906198908284918031869081969286918393629062863281329271907192868673817370637632713272839183726393629062863281326132603292712130))).map Grid.toRows)
private def box12112_30_gram551_run0 : Option (Grid 12) := box12112_30_gram551_run0Rows.map Grid.ofRows
private theorem box12112_30_gram551_run0_eq : (box12112_30_gram549_right.bind (run row12112Orientation.signs 32 0x864186906198908284918031869081969286918393629062863281329271907192868673817370637632713272839183726393629062863281326132603292712130)) = box12112_30_gram551_run0 := by decide +kernel

private def box12112_30_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram551_run0.bind (run row12112Orientation.signs 1 0x8641))).map Grid.toRows)
private def box12112_30_gram551_run32 : Option (Grid 12) := box12112_30_gram551_run32Rows.map Grid.ofRows
private theorem box12112_30_gram551_run32_eq : (box12112_30_gram551_run0.bind (run row12112Orientation.signs 1 0x8641)) = box12112_30_gram551_run32 := by decide +kernel

private theorem box12112_30_gram551_run : box12112_30_gram549_right.bind (run row12112Orientation.signs 33 0x864186906198908284918031869081969286918393629062863281329271907192868673817370637632713272839183726393629062863281326132603292712130) = box12112_30_gram551_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x864186906198908284918031869081969286918393629062863281329271907192868673817370637632713272839183726393629062863281326132603292712130 box12112_30_gram551_run0_eq (box12112_30_gram551_run32_eq)

def box12112_30_gram551 : Tree 12 := .close 33 0x864186906198908284918031869081969286918393629062863281329271907192868673817370637632713272839183726393629062863281326132603292712130
private theorem box12112_30_gram551_checked : box12112_30_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram549_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram551_run (by decide +kernel)

def box12112_30_gram549 : Tree 12 := .split 4 0x8652653272835382 2 3 (69231559370798) box12112_30_gram550 box12112_30_gram551
private theorem box12112_30_gram549_checked : box12112_30_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram548_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram549_run box12112_30_gram549_left_eq box12112_30_gram549_right_eq box12112_30_gram550_checked box12112_30_gram551_checked

private def box12112_30_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram548_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b376b165768386327632728386528152))).map Grid.toRows)
private def box12112_30_gram552_run0 : Option (Grid 12) := box12112_30_gram552_run0Rows.map Grid.ofRows
private theorem box12112_30_gram552_run0_eq : (box12112_30_gram548_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b376b165768386327632728386528152)) = box12112_30_gram552_run0 := by decide +kernel

private theorem box12112_30_gram552_run : box12112_30_gram548_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b376b165768386327632728386528152) = box12112_30_gram552_run0 :=
  box12112_30_gram552_run0_eq

private def box12112_30_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram552_run0 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram552_left : Option (Grid 12) := box12112_30_gram552_leftRows.map Grid.ofRows
private theorem box12112_30_gram552_left_eq : splitChild? row12112Orientation.signs box12112_30_gram552_run0 0 0 2 3 (69231559370798) false = box12112_30_gram552_left := by decide +kernel

private def box12112_30_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram552_run0 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram552_right : Option (Grid 12) := box12112_30_gram552_rightRows.map Grid.ofRows
private theorem box12112_30_gram552_right_eq : splitChild? row12112Orientation.signs box12112_30_gram552_run0 0 0 2 3 (69231559370798) true = box12112_30_gram552_right := by decide +kernel

private def box12112_30_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram552_left.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130))).map Grid.toRows)
private def box12112_30_gram553_run0 : Option (Grid 12) := box12112_30_gram553_run0Rows.map Grid.ofRows
private theorem box12112_30_gram553_run0_eq : (box12112_30_gram552_left.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130)) = box12112_30_gram553_run0 := by decide +kernel

private theorem box12112_30_gram553_run : box12112_30_gram552_left.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130) = box12112_30_gram553_run0 :=
  box12112_30_gram553_run0_eq

def box12112_30_gram553 : Tree 12 := .close 10 0x6194918464834381846191828632813261322130
private theorem box12112_30_gram553_checked : box12112_30_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram552_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram553_run (by decide +kernel)

private def box12112_30_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram552_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b37286328132713251322130))).map Grid.toRows)
private def box12112_30_gram554_run0 : Option (Grid 12) := box12112_30_gram554_run0Rows.map Grid.ofRows
private theorem box12112_30_gram554_run0_eq : (box12112_30_gram552_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b37286328132713251322130)) = box12112_30_gram554_run0 := by decide +kernel

private theorem box12112_30_gram554_run : box12112_30_gram552_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b37286328132713251322130) = box12112_30_gram554_run0 :=
  box12112_30_gram554_run0_eq

def box12112_30_gram554 : Tree 12 := .close 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b37286328132713251322130
private theorem box12112_30_gram554_checked : box12112_30_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram552_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram554_run (by decide +kernel)

def box12112_30_gram552 : Tree 12 := .split 13 0xb263b372b263b372b263b376b165768386327632728386528152 2 3 (69231559370798) box12112_30_gram553 box12112_30_gram554
private theorem box12112_30_gram552_checked : box12112_30_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram548_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram552_run box12112_30_gram552_left_eq box12112_30_gram552_right_eq box12112_30_gram553_checked box12112_30_gram554_checked

def box12112_30_gram548 : Tree 12 := .split 0 0x0 2 8 (-108467895340889) box12112_30_gram549 box12112_30_gram552
private theorem box12112_30_gram548_checked : box12112_30_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram540_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram548_run box12112_30_gram548_left_eq box12112_30_gram548_right_eq box12112_30_gram549_checked box12112_30_gram552_checked

def box12112_30_gram540 : Tree 12 := .split 5 0x51325162653261322130 3 6 (-13386241291612) box12112_30_gram541 box12112_30_gram548
private theorem box12112_30_gram540_checked : box12112_30_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram539_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram540_run box12112_30_gram540_left_eq box12112_30_gram540_right_eq box12112_30_gram541_checked box12112_30_gram548_checked

private def box12112_30_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram539_right.bind (run row12112Orientation.signs 10 0x9271918393629271728350638632813260322130))).map Grid.toRows)
private def box12112_30_gram555_run0 : Option (Grid 12) := box12112_30_gram555_run0Rows.map Grid.ofRows
private theorem box12112_30_gram555_run0_eq : (box12112_30_gram539_right.bind (run row12112Orientation.signs 10 0x9271918393629271728350638632813260322130)) = box12112_30_gram555_run0 := by decide +kernel

private theorem box12112_30_gram555_run : box12112_30_gram539_right.bind (run row12112Orientation.signs 10 0x9271918393629271728350638632813260322130) = box12112_30_gram555_run0 :=
  box12112_30_gram555_run0_eq

private def box12112_30_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram555_run0 0 0 3 6 (-13386241291612) false).map Grid.toRows)
private def box12112_30_gram555_left : Option (Grid 12) := box12112_30_gram555_leftRows.map Grid.ofRows
private theorem box12112_30_gram555_left_eq : splitChild? row12112Orientation.signs box12112_30_gram555_run0 0 0 3 6 (-13386241291612) false = box12112_30_gram555_left := by decide +kernel

private def box12112_30_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram555_run0 0 0 3 6 (-13386241291612) true).map Grid.toRows)
private def box12112_30_gram555_right : Option (Grid 12) := box12112_30_gram555_rightRows.map Grid.ofRows
private theorem box12112_30_gram555_right_eq : splitChild? row12112Orientation.signs box12112_30_gram555_run0 0 0 3 6 (-13386241291612) true = box12112_30_gram555_right := by decide +kernel

private def box12112_30_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram555_left.bind (run row12112Orientation.signs 3 0x867372638632))).map Grid.toRows)
private def box12112_30_gram556_run0 : Option (Grid 12) := box12112_30_gram556_run0Rows.map Grid.ofRows
private theorem box12112_30_gram556_run0_eq : (box12112_30_gram555_left.bind (run row12112Orientation.signs 3 0x867372638632)) = box12112_30_gram556_run0 := by decide +kernel

private theorem box12112_30_gram556_run : box12112_30_gram555_left.bind (run row12112Orientation.signs 3 0x867372638632) = box12112_30_gram556_run0 :=
  box12112_30_gram556_run0_eq

private def box12112_30_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram556_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram556_left : Option (Grid 12) := box12112_30_gram556_leftRows.map Grid.ofRows
private theorem box12112_30_gram556_left_eq : splitChild? row12112Orientation.signs box12112_30_gram556_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram556_left := by decide +kernel

private def box12112_30_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram556_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram556_right : Option (Grid 12) := box12112_30_gram556_rightRows.map Grid.ofRows
private theorem box12112_30_gram556_right_eq : splitChild? row12112Orientation.signs box12112_30_gram556_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram556_right := by decide +kernel

private def box12112_30_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram556_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632))).map Grid.toRows)
private def box12112_30_gram557_run0 : Option (Grid 12) := box12112_30_gram557_run0Rows.map Grid.ofRows
private theorem box12112_30_gram557_run0_eq : (box12112_30_gram556_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632)) = box12112_30_gram557_run0 := by decide +kernel

private theorem box12112_30_gram557_run : box12112_30_gram556_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632) = box12112_30_gram557_run0 :=
  box12112_30_gram557_run0_eq

def box12112_30_gram557 : Tree 12 := .close 7 0x9862863292718296928672838632
private theorem box12112_30_gram557_checked : box12112_30_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram556_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram557_run (by decide +kernel)

private theorem box12112_30_gram558_run : box12112_30_gram556_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram556_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram556_right

private def box12112_30_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram556_right 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram558_left : Option (Grid 12) := box12112_30_gram558_leftRows.map Grid.ofRows
private theorem box12112_30_gram558_left_eq : splitChild? row12112Orientation.signs box12112_30_gram556_right 0 0 2 3 (84973634337677) false = box12112_30_gram558_left := by decide +kernel

private def box12112_30_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram556_right 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram558_right : Option (Grid 12) := box12112_30_gram558_rightRows.map Grid.ofRows
private theorem box12112_30_gram558_right_eq : splitChild? row12112Orientation.signs box12112_30_gram556_right 0 0 2 3 (84973634337677) true = box12112_30_gram558_right := by decide +kernel

private def box12112_30_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram558_left.bind (run row12112Orientation.signs 19 0x2198829681969286918386929362813292719286918386738173936276327132728361322130))).map Grid.toRows)
private def box12112_30_gram559_run0 : Option (Grid 12) := box12112_30_gram559_run0Rows.map Grid.ofRows
private theorem box12112_30_gram559_run0_eq : (box12112_30_gram558_left.bind (run row12112Orientation.signs 19 0x2198829681969286918386929362813292719286918386738173936276327132728361322130)) = box12112_30_gram559_run0 := by decide +kernel

private theorem box12112_30_gram559_run : box12112_30_gram558_left.bind (run row12112Orientation.signs 19 0x2198829681969286918386929362813292719286918386738173936276327132728361322130) = box12112_30_gram559_run0 :=
  box12112_30_gram559_run0_eq

def box12112_30_gram559 : Tree 12 := .close 19 0x2198829681969286918386929362813292719286918386738173936276327132728361322130
private theorem box12112_30_gram559_checked : box12112_30_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram558_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram559_run (by decide +kernel)

private def box12112_30_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram558_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_30_gram560_run0 : Option (Grid 12) := box12112_30_gram560_run0Rows.map Grid.ofRows
private theorem box12112_30_gram560_run0_eq : (box12112_30_gram558_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_30_gram560_run0 := by decide +kernel

private theorem box12112_30_gram560_run : box12112_30_gram558_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_30_gram560_run0 :=
  box12112_30_gram560_run0_eq

def box12112_30_gram560 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_30_gram560_checked : box12112_30_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram558_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram560_run (by decide +kernel)

def box12112_30_gram558 : Tree 12 := .split 0 0x0 2 3 (84973634337677) box12112_30_gram559 box12112_30_gram560
private theorem box12112_30_gram558_checked : box12112_30_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram556_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram558_run box12112_30_gram558_left_eq box12112_30_gram558_right_eq box12112_30_gram559_checked box12112_30_gram560_checked

def box12112_30_gram556 : Tree 12 := .split 3 0x867372638632 2 8 (-108467895340889) box12112_30_gram557 box12112_30_gram558
private theorem box12112_30_gram556_checked : box12112_30_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram555_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram556_run box12112_30_gram556_left_eq box12112_30_gram556_right_eq box12112_30_gram557_checked box12112_30_gram558_checked

private def box12112_30_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram555_right.bind (run row12112Orientation.signs 6 0x706376838673726393626032))).map Grid.toRows)
private def box12112_30_gram561_run0 : Option (Grid 12) := box12112_30_gram561_run0Rows.map Grid.ofRows
private theorem box12112_30_gram561_run0_eq : (box12112_30_gram555_right.bind (run row12112Orientation.signs 6 0x706376838673726393626032)) = box12112_30_gram561_run0 := by decide +kernel

private theorem box12112_30_gram561_run : box12112_30_gram555_right.bind (run row12112Orientation.signs 6 0x706376838673726393626032) = box12112_30_gram561_run0 :=
  box12112_30_gram561_run0_eq

private def box12112_30_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram561_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram561_left : Option (Grid 12) := box12112_30_gram561_leftRows.map Grid.ofRows
private theorem box12112_30_gram561_left_eq : splitChild? row12112Orientation.signs box12112_30_gram561_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram561_left := by decide +kernel

private def box12112_30_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram561_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram561_right : Option (Grid 12) := box12112_30_gram561_rightRows.map Grid.ofRows
private theorem box12112_30_gram561_right_eq : splitChild? row12112Orientation.signs box12112_30_gram561_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram561_right := by decide +kernel

private def box12112_30_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram561_left.bind (run row12112Orientation.signs 19 0x8632869060988296908690738063706386929362927190719021928676837283918386328132))).map Grid.toRows)
private def box12112_30_gram562_run0 : Option (Grid 12) := box12112_30_gram562_run0Rows.map Grid.ofRows
private theorem box12112_30_gram562_run0_eq : (box12112_30_gram561_left.bind (run row12112Orientation.signs 19 0x8632869060988296908690738063706386929362927190719021928676837283918386328132)) = box12112_30_gram562_run0 := by decide +kernel

private theorem box12112_30_gram562_run : box12112_30_gram561_left.bind (run row12112Orientation.signs 19 0x8632869060988296908690738063706386929362927190719021928676837283918386328132) = box12112_30_gram562_run0 :=
  box12112_30_gram562_run0_eq

def box12112_30_gram562 : Tree 12 := .close 19 0x8632869060988296908690738063706386929362927190719021928676837283918386328132
private theorem box12112_30_gram562_checked : box12112_30_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram561_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram562_run (by decide +kernel)

private theorem box12112_30_gram563_run : box12112_30_gram561_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram561_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram561_right

private def box12112_30_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram561_right 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram563_left : Option (Grid 12) := box12112_30_gram563_leftRows.map Grid.ofRows
private theorem box12112_30_gram563_left_eq : splitChild? row12112Orientation.signs box12112_30_gram561_right 0 0 2 3 (84973634337677) false = box12112_30_gram563_left := by decide +kernel

private def box12112_30_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram561_right 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram563_right : Option (Grid 12) := box12112_30_gram563_rightRows.map Grid.ofRows
private theorem box12112_30_gram563_right_eq : splitChild? row12112Orientation.signs box12112_30_gram561_right 0 0 2 3 (84973634337677) true = box12112_30_gram563_right := by decide +kernel

private def box12112_30_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram563_left.bind (run row12112Orientation.signs 26 0x86418690908280328491907192869183806393829362863281329271928691838673817376327132703272838632613260322130))).map Grid.toRows)
private def box12112_30_gram564_run0 : Option (Grid 12) := box12112_30_gram564_run0Rows.map Grid.ofRows
private theorem box12112_30_gram564_run0_eq : (box12112_30_gram563_left.bind (run row12112Orientation.signs 26 0x86418690908280328491907192869183806393829362863281329271928691838673817376327132703272838632613260322130)) = box12112_30_gram564_run0 := by decide +kernel

private theorem box12112_30_gram564_run : box12112_30_gram563_left.bind (run row12112Orientation.signs 26 0x86418690908280328491907192869183806393829362863281329271928691838673817376327132703272838632613260322130) = box12112_30_gram564_run0 :=
  box12112_30_gram564_run0_eq

def box12112_30_gram564 : Tree 12 := .close 26 0x86418690908280328491907192869183806393829362863281329271928691838673817376327132703272838632613260322130
private theorem box12112_30_gram564_checked : box12112_30_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram563_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram564_run (by decide +kernel)

private def box12112_30_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram563_right.bind (run row12112Orientation.signs 31 0x8291927181308296809692869065918371838163806386929582938293629271907190219286728391837063936286327632653281326132603250322130))).map Grid.toRows)
private def box12112_30_gram565_run0 : Option (Grid 12) := box12112_30_gram565_run0Rows.map Grid.ofRows
private theorem box12112_30_gram565_run0_eq : (box12112_30_gram563_right.bind (run row12112Orientation.signs 31 0x8291927181308296809692869065918371838163806386929582938293629271907190219286728391837063936286327632653281326132603250322130)) = box12112_30_gram565_run0 := by decide +kernel

private theorem box12112_30_gram565_run : box12112_30_gram563_right.bind (run row12112Orientation.signs 31 0x8291927181308296809692869065918371838163806386929582938293629271907190219286728391837063936286327632653281326132603250322130) = box12112_30_gram565_run0 :=
  box12112_30_gram565_run0_eq

def box12112_30_gram565 : Tree 12 := .close 31 0x8291927181308296809692869065918371838163806386929582938293629271907190219286728391837063936286327632653281326132603250322130
private theorem box12112_30_gram565_checked : box12112_30_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram563_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram565_run (by decide +kernel)

def box12112_30_gram563 : Tree 12 := .split 0 0x0 2 3 (84973634337677) box12112_30_gram564 box12112_30_gram565
private theorem box12112_30_gram563_checked : box12112_30_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram561_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram563_run box12112_30_gram563_left_eq box12112_30_gram563_right_eq box12112_30_gram564_checked box12112_30_gram565_checked

def box12112_30_gram561 : Tree 12 := .split 6 0x706376838673726393626032 2 8 (-108467895340889) box12112_30_gram562 box12112_30_gram563
private theorem box12112_30_gram561_checked : box12112_30_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram555_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram561_run box12112_30_gram561_left_eq box12112_30_gram561_right_eq box12112_30_gram562_checked box12112_30_gram563_checked

def box12112_30_gram555 : Tree 12 := .split 10 0x9271918393629271728350638632813260322130 3 6 (-13386241291612) box12112_30_gram556 box12112_30_gram561
private theorem box12112_30_gram555_checked : box12112_30_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram539_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram555_run box12112_30_gram555_left_eq box12112_30_gram555_right_eq box12112_30_gram556_checked box12112_30_gram561_checked

def box12112_30_gram539 : Tree 12 := .split 0 0x0 2 3 (77102596854238) box12112_30_gram540 box12112_30_gram555
private theorem box12112_30_gram539_checked : box12112_30_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram538_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram539_run box12112_30_gram539_left_eq box12112_30_gram539_right_eq box12112_30_gram540_checked box12112_30_gram555_checked

private def box12112_30_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram538_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_30_gram566_run0 : Option (Grid 12) := box12112_30_gram566_run0Rows.map Grid.ofRows
private theorem box12112_30_gram566_run0_eq : (box12112_30_gram538_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_30_gram566_run0 := by decide +kernel

private theorem box12112_30_gram566_run : box12112_30_gram538_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_30_gram566_run0 :=
  box12112_30_gram566_run0_eq

private def box12112_30_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram566_run0 0 0 2 3 (77102596854238) false).map Grid.toRows)
private def box12112_30_gram566_left : Option (Grid 12) := box12112_30_gram566_leftRows.map Grid.ofRows
private theorem box12112_30_gram566_left_eq : splitChild? row12112Orientation.signs box12112_30_gram566_run0 0 0 2 3 (77102596854238) false = box12112_30_gram566_left := by decide +kernel

private def box12112_30_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram566_run0 0 0 2 3 (77102596854238) true).map Grid.toRows)
private def box12112_30_gram566_right : Option (Grid 12) := box12112_30_gram566_rightRows.map Grid.ofRows
private theorem box12112_30_gram566_right_eq : splitChild? row12112Orientation.signs box12112_30_gram566_run0 0 0 2 3 (77102596854238) true = box12112_30_gram566_right := by decide +kernel

private def box12112_30_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram566_left.bind (run row12112Orientation.signs 11 0xb276b165768386324210728351628652653261322130))).map Grid.toRows)
private def box12112_30_gram567_run0 : Option (Grid 12) := box12112_30_gram567_run0Rows.map Grid.ofRows
private theorem box12112_30_gram567_run0_eq : (box12112_30_gram566_left.bind (run row12112Orientation.signs 11 0xb276b165768386324210728351628652653261322130)) = box12112_30_gram567_run0 := by decide +kernel

private theorem box12112_30_gram567_run : box12112_30_gram566_left.bind (run row12112Orientation.signs 11 0xb276b165768386324210728351628652653261322130) = box12112_30_gram567_run0 :=
  box12112_30_gram567_run0_eq

private def box12112_30_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram567_run0 0 0 3 6 (-13386241291612) false).map Grid.toRows)
private def box12112_30_gram567_left : Option (Grid 12) := box12112_30_gram567_leftRows.map Grid.ofRows
private theorem box12112_30_gram567_left_eq : splitChild? row12112Orientation.signs box12112_30_gram567_run0 0 0 3 6 (-13386241291612) false = box12112_30_gram567_left := by decide +kernel

private def box12112_30_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram567_run0 0 0 3 6 (-13386241291612) true).map Grid.toRows)
private def box12112_30_gram567_right : Option (Grid 12) := box12112_30_gram567_rightRows.map Grid.ofRows
private theorem box12112_30_gram567_right_eq : splitChild? row12112Orientation.signs box12112_30_gram567_run0 0 0 3 6 (-13386241291612) true = box12112_30_gram567_right := by decide +kernel

private theorem box12112_30_gram568_run : box12112_30_gram567_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram567_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram567_left

private def box12112_30_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram567_left 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram568_left : Option (Grid 12) := box12112_30_gram568_leftRows.map Grid.ofRows
private theorem box12112_30_gram568_left_eq : splitChild? row12112Orientation.signs box12112_30_gram567_left 0 0 2 8 (-86013174373093) false = box12112_30_gram568_left := by decide +kernel

private def box12112_30_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram567_left 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram568_right : Option (Grid 12) := box12112_30_gram568_rightRows.map Grid.ofRows
private theorem box12112_30_gram568_right_eq : splitChild? row12112Orientation.signs box12112_30_gram567_left 0 0 2 8 (-86013174373093) true = box12112_30_gram568_right := by decide +kernel

private theorem box12112_30_gram569_run : box12112_30_gram568_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram568_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram568_left

private def box12112_30_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram568_left 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram569_left : Option (Grid 12) := box12112_30_gram569_leftRows.map Grid.ofRows
private theorem box12112_30_gram569_left_eq : splitChild? row12112Orientation.signs box12112_30_gram568_left 0 0 2 3 (69231559370798) false = box12112_30_gram569_left := by decide +kernel

private def box12112_30_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram568_left 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram569_right : Option (Grid 12) := box12112_30_gram569_rightRows.map Grid.ofRows
private theorem box12112_30_gram569_right_eq : splitChild? row12112Orientation.signs box12112_30_gram568_left 0 0 2 3 (69231559370798) true = box12112_30_gram569_right := by decide +kernel

private def box12112_30_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram569_left.bind (run row12112Orientation.signs 10 0x6194918464839182438184618632813261322130))).map Grid.toRows)
private def box12112_30_gram570_run0 : Option (Grid 12) := box12112_30_gram570_run0Rows.map Grid.ofRows
private theorem box12112_30_gram570_run0_eq : (box12112_30_gram569_left.bind (run row12112Orientation.signs 10 0x6194918464839182438184618632813261322130)) = box12112_30_gram570_run0 := by decide +kernel

private theorem box12112_30_gram570_run : box12112_30_gram569_left.bind (run row12112Orientation.signs 10 0x6194918464839182438184618632813261322130) = box12112_30_gram570_run0 :=
  box12112_30_gram570_run0_eq

def box12112_30_gram570 : Tree 12 := .close 10 0x6194918464839182438184618632813261322130
private theorem box12112_30_gram570_checked : box12112_30_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram569_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram570_run (by decide +kernel)

private def box12112_30_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram569_right.bind (run row12112Orientation.signs 11 0x61949184648384539182438184615382813261322130))).map Grid.toRows)
private def box12112_30_gram571_run0 : Option (Grid 12) := box12112_30_gram571_run0Rows.map Grid.ofRows
private theorem box12112_30_gram571_run0_eq : (box12112_30_gram569_right.bind (run row12112Orientation.signs 11 0x61949184648384539182438184615382813261322130)) = box12112_30_gram571_run0 := by decide +kernel

private theorem box12112_30_gram571_run : box12112_30_gram569_right.bind (run row12112Orientation.signs 11 0x61949184648384539182438184615382813261322130) = box12112_30_gram571_run0 :=
  box12112_30_gram571_run0_eq

def box12112_30_gram571 : Tree 12 := .close 11 0x61949184648384539182438184615382813261322130
private theorem box12112_30_gram571_checked : box12112_30_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram569_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram571_run (by decide +kernel)

def box12112_30_gram569 : Tree 12 := .split 0 0x0 2 3 (69231559370798) box12112_30_gram570 box12112_30_gram571
private theorem box12112_30_gram569_checked : box12112_30_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram568_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram569_run box12112_30_gram569_left_eq box12112_30_gram569_right_eq box12112_30_gram570_checked box12112_30_gram571_checked

private def box12112_30_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram568_right.bind (run row12112Orientation.signs 5 0x82418431432142858132))).map Grid.toRows)
private def box12112_30_gram572_run0 : Option (Grid 12) := box12112_30_gram572_run0Rows.map Grid.ofRows
private theorem box12112_30_gram572_run0_eq : (box12112_30_gram568_right.bind (run row12112Orientation.signs 5 0x82418431432142858132)) = box12112_30_gram572_run0 := by decide +kernel

private theorem box12112_30_gram572_run : box12112_30_gram568_right.bind (run row12112Orientation.signs 5 0x82418431432142858132) = box12112_30_gram572_run0 :=
  box12112_30_gram572_run0_eq

def box12112_30_gram572 : Tree 12 := .close 5 0x82418431432142858132
private theorem box12112_30_gram572_checked : box12112_30_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram568_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram572_run (by decide +kernel)

def box12112_30_gram568 : Tree 12 := .split 0 0x0 2 8 (-86013174373093) box12112_30_gram569 box12112_30_gram572
private theorem box12112_30_gram568_checked : box12112_30_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram567_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram568_run box12112_30_gram568_left_eq box12112_30_gram568_right_eq box12112_30_gram569_checked box12112_30_gram572_checked

private def box12112_30_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram567_right.bind (run row12112Orientation.signs 13 0xb387b863b387b873b863b387b873b863b387b873b863b3728632))).map Grid.toRows)
private def box12112_30_gram573_run0 : Option (Grid 12) := box12112_30_gram573_run0Rows.map Grid.ofRows
private theorem box12112_30_gram573_run0_eq : (box12112_30_gram567_right.bind (run row12112Orientation.signs 13 0xb387b863b387b873b863b387b873b863b387b873b863b3728632)) = box12112_30_gram573_run0 := by decide +kernel

private theorem box12112_30_gram573_run : box12112_30_gram567_right.bind (run row12112Orientation.signs 13 0xb387b863b387b873b863b387b873b863b387b873b863b3728632) = box12112_30_gram573_run0 :=
  box12112_30_gram573_run0_eq

private def box12112_30_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram573_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram573_left : Option (Grid 12) := box12112_30_gram573_leftRows.map Grid.ofRows
private theorem box12112_30_gram573_left_eq : splitChild? row12112Orientation.signs box12112_30_gram573_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram573_left := by decide +kernel

private def box12112_30_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram573_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram573_right : Option (Grid 12) := box12112_30_gram573_rightRows.map Grid.ofRows
private theorem box12112_30_gram573_right_eq : splitChild? row12112Orientation.signs box12112_30_gram573_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram573_right := by decide +kernel

private def box12112_30_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram573_left.bind (run row12112Orientation.signs 32 0xb387a285b873b832b387a8b5b873b563b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387a265b87365825382))).map Grid.toRows)
private def box12112_30_gram574_run0 : Option (Grid 12) := box12112_30_gram574_run0Rows.map Grid.ofRows
private theorem box12112_30_gram574_run0_eq : (box12112_30_gram573_left.bind (run row12112Orientation.signs 32 0xb387a285b873b832b387a8b5b873b563b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387a265b87365825382)) = box12112_30_gram574_run0 := by decide +kernel

private def box12112_30_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram574_run0.bind (run row12112Orientation.signs 16 0xb387a285b873b832b387a8b5b873b563b263b387b873b832b387b873b263b832))).map Grid.toRows)
private def box12112_30_gram574_run32 : Option (Grid 12) := box12112_30_gram574_run32Rows.map Grid.ofRows
private theorem box12112_30_gram574_run32_eq : (box12112_30_gram574_run0.bind (run row12112Orientation.signs 16 0xb387a285b873b832b387a8b5b873b563b263b387b873b832b387b873b263b832)) = box12112_30_gram574_run32 := by decide +kernel

private theorem box12112_30_gram574_run : box12112_30_gram573_left.bind (run row12112Orientation.signs 48 0xb387a285b873b832b387a8b5b873b563b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387a265b87365825382) = box12112_30_gram574_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb387a285b873b832b387a8b5b873b563b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387a265b87365825382 box12112_30_gram574_run0_eq (box12112_30_gram574_run32_eq)

private def box12112_30_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram574_run32 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram574_left : Option (Grid 12) := box12112_30_gram574_leftRows.map Grid.ofRows
private theorem box12112_30_gram574_left_eq : splitChild? row12112Orientation.signs box12112_30_gram574_run32 0 0 2 3 (69231559370798) false = box12112_30_gram574_left := by decide +kernel

private def box12112_30_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram574_run32 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram574_right : Option (Grid 12) := box12112_30_gram574_rightRows.map Grid.ofRows
private theorem box12112_30_gram574_right_eq : splitChild? row12112Orientation.signs box12112_30_gram574_run32 0 0 2 3 (69231559370798) true = box12112_30_gram574_right := by decide +kernel

private def box12112_30_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram574_left.bind (run row12112Orientation.signs 28 0x543254b143814281846154614251648051ba54969586a1b5b1a58465b563658253825182a15286326532b132813261325132803260322130))).map Grid.toRows)
private def box12112_30_gram575_run0 : Option (Grid 12) := box12112_30_gram575_run0Rows.map Grid.ofRows
private theorem box12112_30_gram575_run0_eq : (box12112_30_gram574_left.bind (run row12112Orientation.signs 28 0x543254b143814281846154614251648051ba54969586a1b5b1a58465b563658253825182a15286326532b132813261325132803260322130)) = box12112_30_gram575_run0 := by decide +kernel

private theorem box12112_30_gram575_run : box12112_30_gram574_left.bind (run row12112Orientation.signs 28 0x543254b143814281846154614251648051ba54969586a1b5b1a58465b563658253825182a15286326532b132813261325132803260322130) = box12112_30_gram575_run0 :=
  box12112_30_gram575_run0_eq

def box12112_30_gram575 : Tree 12 := .close 28 0x543254b143814281846154614251648051ba54969586a1b5b1a58465b563658253825182a15286326532b132813261325132803260322130
private theorem box12112_30_gram575_checked : box12112_30_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram574_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram575_run (by decide +kernel)

private def box12112_30_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram574_right.bind (run row12112Orientation.signs 9 0x619491846483918243818461813261322130))).map Grid.toRows)
private def box12112_30_gram576_run0 : Option (Grid 12) := box12112_30_gram576_run0Rows.map Grid.ofRows
private theorem box12112_30_gram576_run0_eq : (box12112_30_gram574_right.bind (run row12112Orientation.signs 9 0x619491846483918243818461813261322130)) = box12112_30_gram576_run0 := by decide +kernel

private theorem box12112_30_gram576_run : box12112_30_gram574_right.bind (run row12112Orientation.signs 9 0x619491846483918243818461813261322130) = box12112_30_gram576_run0 :=
  box12112_30_gram576_run0_eq

def box12112_30_gram576 : Tree 12 := .close 9 0x619491846483918243818461813261322130
private theorem box12112_30_gram576_checked : box12112_30_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram574_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram576_run (by decide +kernel)

def box12112_30_gram574 : Tree 12 := .split 48 0xb387a285b873b832b387a8b5b873b563b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387a265b87365825382 2 3 (69231559370798) box12112_30_gram575 box12112_30_gram576
private theorem box12112_30_gram574_checked : box12112_30_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram573_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram574_run box12112_30_gram574_left_eq box12112_30_gram574_right_eq box12112_30_gram575_checked box12112_30_gram576_checked

private def box12112_30_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram573_right.bind (run row12112Orientation.signs 7 0x8431842143214285816361828132))).map Grid.toRows)
private def box12112_30_gram577_run0 : Option (Grid 12) := box12112_30_gram577_run0Rows.map Grid.ofRows
private theorem box12112_30_gram577_run0_eq : (box12112_30_gram573_right.bind (run row12112Orientation.signs 7 0x8431842143214285816361828132)) = box12112_30_gram577_run0 := by decide +kernel

private theorem box12112_30_gram577_run : box12112_30_gram573_right.bind (run row12112Orientation.signs 7 0x8431842143214285816361828132) = box12112_30_gram577_run0 :=
  box12112_30_gram577_run0_eq

def box12112_30_gram577 : Tree 12 := .close 7 0x8431842143214285816361828132
private theorem box12112_30_gram577_checked : box12112_30_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram573_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram577_run (by decide +kernel)

def box12112_30_gram573 : Tree 12 := .split 13 0xb387b863b387b873b863b387b873b863b387b873b863b3728632 2 8 (-86013174373093) box12112_30_gram574 box12112_30_gram577
private theorem box12112_30_gram573_checked : box12112_30_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram567_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram573_run box12112_30_gram573_left_eq box12112_30_gram573_right_eq box12112_30_gram574_checked box12112_30_gram577_checked

def box12112_30_gram567 : Tree 12 := .split 11 0xb276b165768386324210728351628652653261322130 3 6 (-13386241291612) box12112_30_gram568 box12112_30_gram573
private theorem box12112_30_gram567_checked : box12112_30_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram566_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram567_run box12112_30_gram567_left_eq box12112_30_gram567_right_eq box12112_30_gram568_checked box12112_30_gram573_checked

private def box12112_30_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram566_right.bind (run row12112Orientation.signs 9 0x817376327132512042107283726350632130))).map Grid.toRows)
private def box12112_30_gram578_run0 : Option (Grid 12) := box12112_30_gram578_run0Rows.map Grid.ofRows
private theorem box12112_30_gram578_run0_eq : (box12112_30_gram566_right.bind (run row12112Orientation.signs 9 0x817376327132512042107283726350632130)) = box12112_30_gram578_run0 := by decide +kernel

private theorem box12112_30_gram578_run : box12112_30_gram566_right.bind (run row12112Orientation.signs 9 0x817376327132512042107283726350632130) = box12112_30_gram578_run0 :=
  box12112_30_gram578_run0_eq

private def box12112_30_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram578_run0 0 0 3 6 (-13386241291612) false).map Grid.toRows)
private def box12112_30_gram578_left : Option (Grid 12) := box12112_30_gram578_leftRows.map Grid.ofRows
private theorem box12112_30_gram578_left_eq : splitChild? row12112Orientation.signs box12112_30_gram578_run0 0 0 3 6 (-13386241291612) false = box12112_30_gram578_left := by decide +kernel

private def box12112_30_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram578_run0 0 0 3 6 (-13386241291612) true).map Grid.toRows)
private def box12112_30_gram578_right : Option (Grid 12) := box12112_30_gram578_rightRows.map Grid.ofRows
private theorem box12112_30_gram578_right_eq : splitChild? row12112Orientation.signs box12112_30_gram578_run0 0 0 3 6 (-13386241291612) true = box12112_30_gram578_right := by decide +kernel

private def box12112_30_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram578_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_30_gram579_run0 : Option (Grid 12) := box12112_30_gram579_run0Rows.map Grid.ofRows
private theorem box12112_30_gram579_run0_eq : (box12112_30_gram578_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_30_gram579_run0 := by decide +kernel

private theorem box12112_30_gram579_run : box12112_30_gram578_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_30_gram579_run0 :=
  box12112_30_gram579_run0_eq

private def box12112_30_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram579_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram579_left : Option (Grid 12) := box12112_30_gram579_leftRows.map Grid.ofRows
private theorem box12112_30_gram579_left_eq : splitChild? row12112Orientation.signs box12112_30_gram579_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram579_left := by decide +kernel

private def box12112_30_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram579_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram579_right : Option (Grid 12) := box12112_30_gram579_rightRows.map Grid.ofRows
private theorem box12112_30_gram579_right_eq : splitChild? row12112Orientation.signs box12112_30_gram579_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram579_right := by decide +kernel

private def box12112_30_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram579_left.bind (run row12112Orientation.signs 11 0x90719031918293627032927192867283538286328132))).map Grid.toRows)
private def box12112_30_gram580_run0 : Option (Grid 12) := box12112_30_gram580_run0Rows.map Grid.ofRows
private theorem box12112_30_gram580_run0_eq : (box12112_30_gram579_left.bind (run row12112Orientation.signs 11 0x90719031918293627032927192867283538286328132)) = box12112_30_gram580_run0 := by decide +kernel

private theorem box12112_30_gram580_run : box12112_30_gram579_left.bind (run row12112Orientation.signs 11 0x90719031918293627032927192867283538286328132) = box12112_30_gram580_run0 :=
  box12112_30_gram580_run0_eq

private def box12112_30_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram580_run0 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram580_left : Option (Grid 12) := box12112_30_gram580_leftRows.map Grid.ofRows
private theorem box12112_30_gram580_left_eq : splitChild? row12112Orientation.signs box12112_30_gram580_run0 0 0 2 3 (84973634337677) false = box12112_30_gram580_left := by decide +kernel

private def box12112_30_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram580_run0 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram580_right : Option (Grid 12) := box12112_30_gram580_rightRows.map Grid.ofRows
private theorem box12112_30_gram580_right_eq : splitChild? row12112Orientation.signs box12112_30_gram580_run0 0 0 2 3 (84973634337677) true = box12112_30_gram580_right := by decide +kernel

private def box12112_30_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram580_left.bind (run row12112Orientation.signs 17 0x84918461869091829082927190719286906286328132713261328032703260322130))).map Grid.toRows)
private def box12112_30_gram581_run0 : Option (Grid 12) := box12112_30_gram581_run0Rows.map Grid.ofRows
private theorem box12112_30_gram581_run0_eq : (box12112_30_gram580_left.bind (run row12112Orientation.signs 17 0x84918461869091829082927190719286906286328132713261328032703260322130)) = box12112_30_gram581_run0 := by decide +kernel

private theorem box12112_30_gram581_run : box12112_30_gram580_left.bind (run row12112Orientation.signs 17 0x84918461869091829082927190719286906286328132713261328032703260322130) = box12112_30_gram581_run0 :=
  box12112_30_gram581_run0_eq

def box12112_30_gram581 : Tree 12 := .close 17 0x84918461869091829082927190719286906286328132713261328032703260322130
private theorem box12112_30_gram581_checked : box12112_30_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram580_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram581_run (by decide +kernel)

private def box12112_30_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram580_right.bind (run row12112Orientation.signs 28 0x8462845264324281425186418431432186904310421061985496906595825182508295628632653281326132513280326032927140212130))).map Grid.toRows)
private def box12112_30_gram582_run0 : Option (Grid 12) := box12112_30_gram582_run0Rows.map Grid.ofRows
private theorem box12112_30_gram582_run0_eq : (box12112_30_gram580_right.bind (run row12112Orientation.signs 28 0x8462845264324281425186418431432186904310421061985496906595825182508295628632653281326132513280326032927140212130)) = box12112_30_gram582_run0 := by decide +kernel

private theorem box12112_30_gram582_run : box12112_30_gram580_right.bind (run row12112Orientation.signs 28 0x8462845264324281425186418431432186904310421061985496906595825182508295628632653281326132513280326032927140212130) = box12112_30_gram582_run0 :=
  box12112_30_gram582_run0_eq

def box12112_30_gram582 : Tree 12 := .close 28 0x8462845264324281425186418431432186904310421061985496906595825182508295628632653281326132513280326032927140212130
private theorem box12112_30_gram582_checked : box12112_30_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram580_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram582_run (by decide +kernel)

def box12112_30_gram580 : Tree 12 := .split 11 0x90719031918293627032927192867283538286328132 2 3 (84973634337677) box12112_30_gram581 box12112_30_gram582
private theorem box12112_30_gram580_checked : box12112_30_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram579_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram580_run box12112_30_gram580_left_eq box12112_30_gram580_right_eq box12112_30_gram581_checked box12112_30_gram582_checked

private def box12112_30_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram579_right.bind (run row12112Orientation.signs 2 0x42858132))).map Grid.toRows)
private def box12112_30_gram583_run0 : Option (Grid 12) := box12112_30_gram583_run0Rows.map Grid.ofRows
private theorem box12112_30_gram583_run0_eq : (box12112_30_gram579_right.bind (run row12112Orientation.signs 2 0x42858132)) = box12112_30_gram583_run0 := by decide +kernel

private theorem box12112_30_gram583_run : box12112_30_gram579_right.bind (run row12112Orientation.signs 2 0x42858132) = box12112_30_gram583_run0 :=
  box12112_30_gram583_run0_eq

private def box12112_30_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram583_run0 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram583_left : Option (Grid 12) := box12112_30_gram583_leftRows.map Grid.ofRows
private theorem box12112_30_gram583_left_eq : splitChild? row12112Orientation.signs box12112_30_gram583_run0 0 0 2 3 (84973634337677) false = box12112_30_gram583_left := by decide +kernel

private def box12112_30_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram583_run0 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram583_right : Option (Grid 12) := box12112_30_gram583_rightRows.map Grid.ofRows
private theorem box12112_30_gram583_right_eq : splitChild? row12112Orientation.signs box12112_30_gram583_run0 0 0 2 3 (84973634337677) true = box12112_30_gram583_right := by decide +kernel

private def box12112_30_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram583_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_30_gram584_run0 : Option (Grid 12) := box12112_30_gram584_run0Rows.map Grid.ofRows
private theorem box12112_30_gram584_run0_eq : (box12112_30_gram583_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_30_gram584_run0 := by decide +kernel

private theorem box12112_30_gram584_run : box12112_30_gram583_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_30_gram584_run0 :=
  box12112_30_gram584_run0_eq

def box12112_30_gram584 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_30_gram584_checked : box12112_30_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram583_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram584_run (by decide +kernel)

private def box12112_30_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram583_right.bind (run row12112Orientation.signs 4 0x8194918284212130))).map Grid.toRows)
private def box12112_30_gram585_run0 : Option (Grid 12) := box12112_30_gram585_run0Rows.map Grid.ofRows
private theorem box12112_30_gram585_run0_eq : (box12112_30_gram583_right.bind (run row12112Orientation.signs 4 0x8194918284212130)) = box12112_30_gram585_run0 := by decide +kernel

private theorem box12112_30_gram585_run : box12112_30_gram583_right.bind (run row12112Orientation.signs 4 0x8194918284212130) = box12112_30_gram585_run0 :=
  box12112_30_gram585_run0_eq

def box12112_30_gram585 : Tree 12 := .close 4 0x8194918284212130
private theorem box12112_30_gram585_checked : box12112_30_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram583_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram585_run (by decide +kernel)

def box12112_30_gram583 : Tree 12 := .split 2 0x42858132 2 3 (84973634337677) box12112_30_gram584 box12112_30_gram585
private theorem box12112_30_gram583_checked : box12112_30_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram579_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram583_run box12112_30_gram583_left_eq box12112_30_gram583_right_eq box12112_30_gram584_checked box12112_30_gram585_checked

def box12112_30_gram579 : Tree 12 := .split 1 0x8673 2 8 (-86013174373093) box12112_30_gram580 box12112_30_gram583
private theorem box12112_30_gram579_checked : box12112_30_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram578_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram579_run box12112_30_gram579_left_eq box12112_30_gram579_right_eq box12112_30_gram580_checked box12112_30_gram583_checked

private def box12112_30_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram578_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_30_gram586_run0 : Option (Grid 12) := box12112_30_gram586_run0Rows.map Grid.ofRows
private theorem box12112_30_gram586_run0_eq : (box12112_30_gram578_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_30_gram586_run0 := by decide +kernel

private theorem box12112_30_gram586_run : box12112_30_gram578_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_30_gram586_run0 :=
  box12112_30_gram586_run0_eq

private def box12112_30_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram586_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram586_left : Option (Grid 12) := box12112_30_gram586_leftRows.map Grid.ofRows
private theorem box12112_30_gram586_left_eq : splitChild? row12112Orientation.signs box12112_30_gram586_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram586_left := by decide +kernel

private def box12112_30_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram586_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram586_right : Option (Grid 12) := box12112_30_gram586_rightRows.map Grid.ofRows
private theorem box12112_30_gram586_right_eq : splitChild? row12112Orientation.signs box12112_30_gram586_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram586_right := by decide +kernel

private theorem box12112_30_gram587_run : box12112_30_gram586_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram586_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram586_left

private def box12112_30_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram586_left 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram587_left : Option (Grid 12) := box12112_30_gram587_leftRows.map Grid.ofRows
private theorem box12112_30_gram587_left_eq : splitChild? row12112Orientation.signs box12112_30_gram586_left 0 0 2 3 (84973634337677) false = box12112_30_gram587_left := by decide +kernel

private def box12112_30_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram586_left 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram587_right : Option (Grid 12) := box12112_30_gram587_rightRows.map Grid.ofRows
private theorem box12112_30_gram587_right_eq : splitChild? row12112Orientation.signs box12112_30_gram586_left 0 0 2 3 (84973634337677) true = box12112_30_gram587_right := by decide +kernel

private def box12112_30_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram587_left.bind (run row12112Orientation.signs 11 0x91848453918243818461928653828632813261322130))).map Grid.toRows)
private def box12112_30_gram588_run0 : Option (Grid 12) := box12112_30_gram588_run0Rows.map Grid.ofRows
private theorem box12112_30_gram588_run0_eq : (box12112_30_gram587_left.bind (run row12112Orientation.signs 11 0x91848453918243818461928653828632813261322130)) = box12112_30_gram588_run0 := by decide +kernel

private theorem box12112_30_gram588_run : box12112_30_gram587_left.bind (run row12112Orientation.signs 11 0x91848453918243818461928653828632813261322130) = box12112_30_gram588_run0 :=
  box12112_30_gram588_run0_eq

def box12112_30_gram588 : Tree 12 := .close 11 0x91848453918243818461928653828632813261322130
private theorem box12112_30_gram588_checked : box12112_30_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram587_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram588_run (by decide +kernel)

private def box12112_30_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram587_right.bind (run row12112Orientation.signs 13 0x6194648384539182927143214310421053828132613240212130))).map Grid.toRows)
private def box12112_30_gram589_run0 : Option (Grid 12) := box12112_30_gram589_run0Rows.map Grid.ofRows
private theorem box12112_30_gram589_run0_eq : (box12112_30_gram587_right.bind (run row12112Orientation.signs 13 0x6194648384539182927143214310421053828132613240212130)) = box12112_30_gram589_run0 := by decide +kernel

private theorem box12112_30_gram589_run : box12112_30_gram587_right.bind (run row12112Orientation.signs 13 0x6194648384539182927143214310421053828132613240212130) = box12112_30_gram589_run0 :=
  box12112_30_gram589_run0_eq

def box12112_30_gram589 : Tree 12 := .close 13 0x6194648384539182927143214310421053828132613240212130
private theorem box12112_30_gram589_checked : box12112_30_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram587_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram589_run (by decide +kernel)

def box12112_30_gram587 : Tree 12 := .split 0 0x0 2 3 (84973634337677) box12112_30_gram588 box12112_30_gram589
private theorem box12112_30_gram587_checked : box12112_30_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram586_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram587_run box12112_30_gram587_left_eq box12112_30_gram587_right_eq box12112_30_gram588_checked box12112_30_gram589_checked

private def box12112_30_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram586_right.bind (run row12112Orientation.signs 2 0x42858132))).map Grid.toRows)
private def box12112_30_gram590_run0 : Option (Grid 12) := box12112_30_gram590_run0Rows.map Grid.ofRows
private theorem box12112_30_gram590_run0_eq : (box12112_30_gram586_right.bind (run row12112Orientation.signs 2 0x42858132)) = box12112_30_gram590_run0 := by decide +kernel

private theorem box12112_30_gram590_run : box12112_30_gram586_right.bind (run row12112Orientation.signs 2 0x42858132) = box12112_30_gram590_run0 :=
  box12112_30_gram590_run0_eq

private def box12112_30_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram590_run0 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram590_left : Option (Grid 12) := box12112_30_gram590_leftRows.map Grid.ofRows
private theorem box12112_30_gram590_left_eq : splitChild? row12112Orientation.signs box12112_30_gram590_run0 0 0 2 3 (84973634337677) false = box12112_30_gram590_left := by decide +kernel

private def box12112_30_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram590_run0 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram590_right : Option (Grid 12) := box12112_30_gram590_rightRows.map Grid.ofRows
private theorem box12112_30_gram590_right_eq : splitChild? row12112Orientation.signs box12112_30_gram590_run0 0 0 2 3 (84973634337677) true = box12112_30_gram590_right := by decide +kernel

private def box12112_30_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram590_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_30_gram591_run0 : Option (Grid 12) := box12112_30_gram591_run0Rows.map Grid.ofRows
private theorem box12112_30_gram591_run0_eq : (box12112_30_gram590_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_30_gram591_run0 := by decide +kernel

private theorem box12112_30_gram591_run : box12112_30_gram590_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_30_gram591_run0 :=
  box12112_30_gram591_run0_eq

def box12112_30_gram591 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_30_gram591_checked : box12112_30_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram590_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram591_run (by decide +kernel)

private def box12112_30_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram590_right.bind (run row12112Orientation.signs 11 0x61949184648384535382918286326132438184212130))).map Grid.toRows)
private def box12112_30_gram592_run0 : Option (Grid 12) := box12112_30_gram592_run0Rows.map Grid.ofRows
private theorem box12112_30_gram592_run0_eq : (box12112_30_gram590_right.bind (run row12112Orientation.signs 11 0x61949184648384535382918286326132438184212130)) = box12112_30_gram592_run0 := by decide +kernel

private theorem box12112_30_gram592_run : box12112_30_gram590_right.bind (run row12112Orientation.signs 11 0x61949184648384535382918286326132438184212130) = box12112_30_gram592_run0 :=
  box12112_30_gram592_run0_eq

def box12112_30_gram592 : Tree 12 := .close 11 0x61949184648384535382918286326132438184212130
private theorem box12112_30_gram592_checked : box12112_30_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram590_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram592_run (by decide +kernel)

def box12112_30_gram590 : Tree 12 := .split 2 0x42858132 2 3 (84973634337677) box12112_30_gram591 box12112_30_gram592
private theorem box12112_30_gram590_checked : box12112_30_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram586_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram590_run box12112_30_gram590_left_eq box12112_30_gram590_right_eq box12112_30_gram591_checked box12112_30_gram592_checked

def box12112_30_gram586 : Tree 12 := .split 1 0x8673 2 8 (-86013174373093) box12112_30_gram587 box12112_30_gram590
private theorem box12112_30_gram586_checked : box12112_30_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram578_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram586_run box12112_30_gram586_left_eq box12112_30_gram586_right_eq box12112_30_gram587_checked box12112_30_gram590_checked

def box12112_30_gram578 : Tree 12 := .split 9 0x817376327132512042107283726350632130 3 6 (-13386241291612) box12112_30_gram579 box12112_30_gram586
private theorem box12112_30_gram578_checked : box12112_30_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram566_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram578_run box12112_30_gram578_left_eq box12112_30_gram578_right_eq box12112_30_gram579_checked box12112_30_gram586_checked

def box12112_30_gram566 : Tree 12 := .split 1 0x4285 2 3 (77102596854238) box12112_30_gram567 box12112_30_gram578
private theorem box12112_30_gram566_checked : box12112_30_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram538_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram566_run box12112_30_gram566_left_eq box12112_30_gram566_right_eq box12112_30_gram567_checked box12112_30_gram578_checked

def box12112_30_gram538 : Tree 12 := .split 1 0x7263 2 8 (-97240534856991) box12112_30_gram539 box12112_30_gram566
theorem box12112_30_gram538_checked : box12112_30_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram537_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram538_run box12112_30_gram538_left_eq box12112_30_gram538_right_eq box12112_30_gram539_checked box12112_30_gram566_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
