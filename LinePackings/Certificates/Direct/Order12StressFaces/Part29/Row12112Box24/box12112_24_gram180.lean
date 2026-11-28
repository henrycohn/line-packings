module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_24_gram180_run : box12112_24_gram179_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram179_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram179_left

private def box12112_24_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram179_left 0 0 3 6 (-4380063903354) false).map Grid.toRows)
private def box12112_24_gram180_left : Option (Grid 12) := box12112_24_gram180_leftRows.map Grid.ofRows
private theorem box12112_24_gram180_left_eq : splitChild? row12112Orientation.signs box12112_24_gram179_left 0 0 3 6 (-4380063903354) false = box12112_24_gram180_left := by decide +kernel

private def box12112_24_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram179_left 0 0 3 6 (-4380063903354) true).map Grid.toRows)
private def box12112_24_gram180_right : Option (Grid 12) := box12112_24_gram180_rightRows.map Grid.ofRows
private theorem box12112_24_gram180_right_eq : splitChild? row12112Orientation.signs box12112_24_gram179_left 0 0 3 6 (-4380063903354) true = box12112_24_gram180_right := by decide +kernel

private theorem box12112_24_gram181_run : box12112_24_gram180_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram180_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram180_left

private def box12112_24_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram180_left 0 0 2 8 (-185678623163834) false).map Grid.toRows)
private def box12112_24_gram181_left : Option (Grid 12) := box12112_24_gram181_leftRows.map Grid.ofRows
private theorem box12112_24_gram181_left_eq : splitChild? row12112Orientation.signs box12112_24_gram180_left 0 0 2 8 (-185678623163834) false = box12112_24_gram181_left := by decide +kernel

private def box12112_24_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram180_left 0 0 2 8 (-185678623163834) true).map Grid.toRows)
private def box12112_24_gram181_right : Option (Grid 12) := box12112_24_gram181_rightRows.map Grid.ofRows
private theorem box12112_24_gram181_right_eq : splitChild? row12112Orientation.signs box12112_24_gram180_left 0 0 2 8 (-185678623163834) true = box12112_24_gram181_right := by decide +kernel

private def box12112_24_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram181_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram182_run0 : Option (Grid 12) := box12112_24_gram182_run0Rows.map Grid.ofRows
private theorem box12112_24_gram182_run0_eq : (box12112_24_gram181_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram182_run0 := by decide +kernel

private theorem box12112_24_gram182_run : box12112_24_gram181_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram182_run0 :=
  box12112_24_gram182_run0_eq

def box12112_24_gram182 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram182_checked : box12112_24_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram181_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram182_run (by decide +kernel)

private theorem box12112_24_gram183_run : box12112_24_gram181_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram181_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram181_right

private def box12112_24_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram181_right 0 0 2 3 (47465958306483) false).map Grid.toRows)
private def box12112_24_gram183_left : Option (Grid 12) := box12112_24_gram183_leftRows.map Grid.ofRows
private theorem box12112_24_gram183_left_eq : splitChild? row12112Orientation.signs box12112_24_gram181_right 0 0 2 3 (47465958306483) false = box12112_24_gram183_left := by decide +kernel

private def box12112_24_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram181_right 0 0 2 3 (47465958306483) true).map Grid.toRows)
private def box12112_24_gram183_right : Option (Grid 12) := box12112_24_gram183_rightRows.map Grid.ofRows
private theorem box12112_24_gram183_right_eq : splitChild? row12112Orientation.signs box12112_24_gram181_right 0 0 2 3 (47465958306483) true = box12112_24_gram183_right := by decide +kernel

private def box12112_24_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram183_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_24_gram184_run0 : Option (Grid 12) := box12112_24_gram184_run0Rows.map Grid.ofRows
private theorem box12112_24_gram184_run0_eq : (box12112_24_gram183_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_24_gram184_run0 := by decide +kernel

private theorem box12112_24_gram184_run : box12112_24_gram183_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_24_gram184_run0 :=
  box12112_24_gram184_run0_eq

private def box12112_24_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram184_run0 0 0 3 6 (-16201502563272) false).map Grid.toRows)
private def box12112_24_gram184_left : Option (Grid 12) := box12112_24_gram184_leftRows.map Grid.ofRows
private theorem box12112_24_gram184_left_eq : splitChild? row12112Orientation.signs box12112_24_gram184_run0 0 0 3 6 (-16201502563272) false = box12112_24_gram184_left := by decide +kernel

private def box12112_24_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram184_run0 0 0 3 6 (-16201502563272) true).map Grid.toRows)
private def box12112_24_gram184_right : Option (Grid 12) := box12112_24_gram184_rightRows.map Grid.ofRows
private theorem box12112_24_gram184_right_eq : splitChild? row12112Orientation.signs box12112_24_gram184_run0 0 0 3 6 (-16201502563272) true = box12112_24_gram184_right := by decide +kernel

private def box12112_24_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram184_left.bind (run row12112Orientation.signs 2 0x76838673))).map Grid.toRows)
private def box12112_24_gram185_run0 : Option (Grid 12) := box12112_24_gram185_run0Rows.map Grid.ofRows
private theorem box12112_24_gram185_run0_eq : (box12112_24_gram184_left.bind (run row12112Orientation.signs 2 0x76838673)) = box12112_24_gram185_run0 := by decide +kernel

private theorem box12112_24_gram185_run : box12112_24_gram184_left.bind (run row12112Orientation.signs 2 0x76838673) = box12112_24_gram185_run0 :=
  box12112_24_gram185_run0_eq

private def box12112_24_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram185_run0 0 0 2 8 (-174315018758165) false).map Grid.toRows)
private def box12112_24_gram185_left : Option (Grid 12) := box12112_24_gram185_leftRows.map Grid.ofRows
private theorem box12112_24_gram185_left_eq : splitChild? row12112Orientation.signs box12112_24_gram185_run0 0 0 2 8 (-174315018758165) false = box12112_24_gram185_left := by decide +kernel

private def box12112_24_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram185_run0 0 0 2 8 (-174315018758165) true).map Grid.toRows)
private def box12112_24_gram185_right : Option (Grid 12) := box12112_24_gram185_rightRows.map Grid.ofRows
private theorem box12112_24_gram185_right_eq : splitChild? row12112Orientation.signs box12112_24_gram185_run0 0 0 2 8 (-174315018758165) true = box12112_24_gram185_right := by decide +kernel

private def box12112_24_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram185_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram186_run0 : Option (Grid 12) := box12112_24_gram186_run0Rows.map Grid.ofRows
private theorem box12112_24_gram186_run0_eq : (box12112_24_gram185_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram186_run0 := by decide +kernel

private theorem box12112_24_gram186_run : box12112_24_gram185_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram186_run0 :=
  box12112_24_gram186_run0_eq

def box12112_24_gram186 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram186_checked : box12112_24_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram186_run (by decide +kernel)

private def box12112_24_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram185_right.bind (run row12112Orientation.signs 1 0x5082))).map Grid.toRows)
private def box12112_24_gram187_run0 : Option (Grid 12) := box12112_24_gram187_run0Rows.map Grid.ofRows
private theorem box12112_24_gram187_run0_eq : (box12112_24_gram185_right.bind (run row12112Orientation.signs 1 0x5082)) = box12112_24_gram187_run0 := by decide +kernel

private theorem box12112_24_gram187_run : box12112_24_gram185_right.bind (run row12112Orientation.signs 1 0x5082) = box12112_24_gram187_run0 :=
  box12112_24_gram187_run0_eq

private def box12112_24_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram187_run0 0 0 2 3 (37027059895470) false).map Grid.toRows)
private def box12112_24_gram187_left : Option (Grid 12) := box12112_24_gram187_leftRows.map Grid.ofRows
private theorem box12112_24_gram187_left_eq : splitChild? row12112Orientation.signs box12112_24_gram187_run0 0 0 2 3 (37027059895470) false = box12112_24_gram187_left := by decide +kernel

private def box12112_24_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram187_run0 0 0 2 3 (37027059895470) true).map Grid.toRows)
private def box12112_24_gram187_right : Option (Grid 12) := box12112_24_gram187_rightRows.map Grid.ofRows
private theorem box12112_24_gram187_right_eq : splitChild? row12112Orientation.signs box12112_24_gram187_run0 0 0 2 3 (37027059895470) true = box12112_24_gram187_right := by decide +kernel

private def box12112_24_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram187_left.bind (run row12112Orientation.signs 17 0x6197a194b37291727632713292867285728375635382863265326132513280322130))).map Grid.toRows)
private def box12112_24_gram188_run0 : Option (Grid 12) := box12112_24_gram188_run0Rows.map Grid.ofRows
private theorem box12112_24_gram188_run0_eq : (box12112_24_gram187_left.bind (run row12112Orientation.signs 17 0x6197a194b37291727632713292867285728375635382863265326132513280322130)) = box12112_24_gram188_run0 := by decide +kernel

private theorem box12112_24_gram188_run : box12112_24_gram187_left.bind (run row12112Orientation.signs 17 0x6197a194b37291727632713292867285728375635382863265326132513280322130) = box12112_24_gram188_run0 :=
  box12112_24_gram188_run0_eq

private def box12112_24_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram188_run0 0 0 3 6 (-22112221893231) false).map Grid.toRows)
private def box12112_24_gram188_left : Option (Grid 12) := box12112_24_gram188_leftRows.map Grid.ofRows
private theorem box12112_24_gram188_left_eq : splitChild? row12112Orientation.signs box12112_24_gram188_run0 0 0 3 6 (-22112221893231) false = box12112_24_gram188_left := by decide +kernel

private def box12112_24_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram188_run0 0 0 3 6 (-22112221893231) true).map Grid.toRows)
private def box12112_24_gram188_right : Option (Grid 12) := box12112_24_gram188_rightRows.map Grid.ofRows
private theorem box12112_24_gram188_right_eq : splitChild? row12112Orientation.signs box12112_24_gram188_run0 0 0 3 6 (-22112221893231) true = box12112_24_gram188_right := by decide +kernel

private def box12112_24_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram188_left.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a742a342a632743264324271432174ba42632163a25364324271a721a321432174ba4398a3b76197a194a9844263a253b432a3414231a721432184904398917693659065b2634263716321639582b372a17264814081927190714361a72184906480428043104398a3b7619781969783b26371632163849140819071619781969176a2857285a875936590657563958271327032849192719071a721619781969286b3769176a28572857683867375638163506286327632653261326032))).map Grid.toRows)
private def box12112_24_gram189_run0 : Option (Grid 12) := box12112_24_gram189_run0Rows.map Grid.ofRows
private theorem box12112_24_gram189_run0_eq : (box12112_24_gram188_left.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a742a342a632743264324271432174ba42632163a25364324271a721a321432174ba4398a3b76197a194a9844263a253b432a3414231a721432184904398917693659065b2634263716321639582b372a17264814081927190714361a72184906480428043104398a3b7619781969783b26371632163849140819071619781969176a2857285a875936590657563958271327032849192719071a721619781969286b3769176a28572857683867375638163506286327632653261326032)) = box12112_24_gram189_run0 := by decide +kernel

private def box12112_24_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram189_run0.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a742a342a632743264324271432174ba42632163a25364324271a721a321432174ba4398a3b76197a194a9844263a253b432a3414231a721432184904398917693659065b2634263716321639582b372a17264814081927190714361a72184906480428043104398a3b7619781969783b263716321638491408190716197))).map Grid.toRows)
private def box12112_24_gram189_run32 : Option (Grid 12) := box12112_24_gram189_run32Rows.map Grid.ofRows
private theorem box12112_24_gram189_run32_eq : (box12112_24_gram189_run0.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a742a342a632743264324271432174ba42632163a25364324271a721a321432174ba4398a3b76197a194a9844263a253b432a3414231a721432184904398917693659065b2634263716321639582b372a17264814081927190714361a72184906480428043104398a3b7619781969783b263716321638491408190716197)) = box12112_24_gram189_run32 := by decide +kernel

private def box12112_24_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram189_run32.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a742a342a632743264324271432174ba42632163a25364324271a721a321432174ba4398a3b76197a194a9844263a253b432a3414231a721432184904398))).map Grid.toRows)
private def box12112_24_gram189_run64 : Option (Grid 12) := box12112_24_gram189_run64Rows.map Grid.ofRows
private theorem box12112_24_gram189_run64_eq : (box12112_24_gram189_run32.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a742a342a632743264324271432174ba42632163a25364324271a721a321432174ba4398a3b76197a194a9844263a253b432a3414231a721432184904398)) = box12112_24_gram189_run64 := by decide +kernel

private def box12112_24_gram189_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram189_run64.bind (run row12112Orientation.signs 3 0xa653a64343a2))).map Grid.toRows)
private def box12112_24_gram189_run96 : Option (Grid 12) := box12112_24_gram189_run96Rows.map Grid.ofRows
private theorem box12112_24_gram189_run96_eq : (box12112_24_gram189_run64.bind (run row12112Orientation.signs 3 0xa653a64343a2)) = box12112_24_gram189_run96 := by decide +kernel

private theorem box12112_24_gram189_run : box12112_24_gram188_left.bind (run row12112Orientation.signs 99 0xa653a64343a2a372a742a342a632743264324271432174ba42632163a25364324271a721a321432174ba4398a3b76197a194a9844263a253b432a3414231a721432184904398917693659065b2634263716321639582b372a17264814081927190714361a72184906480428043104398a3b7619781969783b26371632163849140819071619781969176a2857285a875936590657563958271327032849192719071a721619781969286b3769176a28572857683867375638163506286327632653261326032) = box12112_24_gram189_run96 :=
  run_from_eq row12112Orientation.signs 32 67 0xa653a64343a2a372a742a342a632743264324271432174ba42632163a25364324271a721a321432174ba4398a3b76197a194a9844263a253b432a3414231a721432184904398917693659065b2634263716321639582b372a17264814081927190714361a72184906480428043104398a3b7619781969783b26371632163849140819071619781969176a2857285a875936590657563958271327032849192719071a721619781969286b3769176a28572857683867375638163506286327632653261326032 box12112_24_gram189_run0_eq (run_from_eq row12112Orientation.signs 32 35 0xa653a64343a2a372a742a342a632743264324271432174ba42632163a25364324271a721a321432174ba4398a3b76197a194a9844263a253b432a3414231a721432184904398917693659065b2634263716321639582b372a17264814081927190714361a72184906480428043104398a3b7619781969783b263716321638491408190716197 box12112_24_gram189_run32_eq (run_from_eq row12112Orientation.signs 32 3 0xa653a64343a2a372a742a342a632743264324271432174ba42632163a25364324271a721a321432174ba4398a3b76197a194a9844263a253b432a3414231a721432184904398 box12112_24_gram189_run64_eq (box12112_24_gram189_run96_eq)))

def box12112_24_gram189 : Tree 12 := .close 99 0xa653a64343a2a372a742a342a632743264324271432174ba42632163a25364324271a721a321432174ba4398a3b76197a194a9844263a253b432a3414231a721432184904398917693659065b2634263716321639582b372a17264814081927190714361a72184906480428043104398a3b7619781969783b26371632163849140819071619781969176a2857285a875936590657563958271327032849192719071a721619781969286b3769176a28572857683867375638163506286327632653261326032
private theorem box12112_24_gram189_checked : box12112_24_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram188_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram189_run (by decide +kernel)

private def box12112_24_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram188_right.bind (run row12112Orientation.signs 9 0xb387b863b387b863b3767683506265326032))).map Grid.toRows)
private def box12112_24_gram190_run0 : Option (Grid 12) := box12112_24_gram190_run0Rows.map Grid.ofRows
private theorem box12112_24_gram190_run0_eq : (box12112_24_gram188_right.bind (run row12112Orientation.signs 9 0xb387b863b387b863b3767683506265326032)) = box12112_24_gram190_run0 := by decide +kernel

private theorem box12112_24_gram190_run : box12112_24_gram188_right.bind (run row12112Orientation.signs 9 0xb387b863b387b863b3767683506265326032) = box12112_24_gram190_run0 :=
  box12112_24_gram190_run0_eq

private def box12112_24_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram190_run0 0 0 2 8 (-168633216555330) false).map Grid.toRows)
private def box12112_24_gram190_left : Option (Grid 12) := box12112_24_gram190_leftRows.map Grid.ofRows
private theorem box12112_24_gram190_left_eq : splitChild? row12112Orientation.signs box12112_24_gram190_run0 0 0 2 8 (-168633216555330) false = box12112_24_gram190_left := by decide +kernel

private def box12112_24_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram190_run0 0 0 2 8 (-168633216555330) true).map Grid.toRows)
private def box12112_24_gram190_right : Option (Grid 12) := box12112_24_gram190_rightRows.map Grid.ofRows
private theorem box12112_24_gram190_right_eq : splitChild? row12112Orientation.signs box12112_24_gram190_run0 0 0 2 8 (-168633216555330) true = box12112_24_gram190_right := by decide +kernel

private def box12112_24_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram190_left.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_24_gram191_run0 : Option (Grid 12) := box12112_24_gram191_run0Rows.map Grid.ofRows
private theorem box12112_24_gram191_run0_eq : (box12112_24_gram190_left.bind (run row12112Orientation.signs 1 0x5283)) = box12112_24_gram191_run0 := by decide +kernel

private theorem box12112_24_gram191_run : box12112_24_gram190_left.bind (run row12112Orientation.signs 1 0x5283) = box12112_24_gram191_run0 :=
  box12112_24_gram191_run0_eq

def box12112_24_gram191 : Tree 12 := .close 1 0x5283
private theorem box12112_24_gram191_checked : box12112_24_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram190_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram191_run (by decide +kernel)

private def box12112_24_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram190_right.bind (run row12112Orientation.signs 32 0x84524251849054bab483b56354634263b872b37240816431432184904398429693659065b863b2638163516321639582b372648143814081927190718490619790659783b2639582b372917271324081927190714051936590659783b2638163516321639582b372703284919271619792867285936586737563b2639582b37291727632653271329271928672857563b26381635382508286528032))).map Grid.toRows)
private def box12112_24_gram192_run0 : Option (Grid 12) := box12112_24_gram192_run0Rows.map Grid.ofRows
private theorem box12112_24_gram192_run0_eq : (box12112_24_gram190_right.bind (run row12112Orientation.signs 32 0x84524251849054bab483b56354634263b872b37240816431432184904398429693659065b863b2638163516321639582b372648143814081927190718490619790659783b2639582b372917271324081927190714051936590659783b2638163516321639582b372703284919271619792867285936586737563b2639582b37291727632653271329271928672857563b26381635382508286528032)) = box12112_24_gram192_run0 := by decide +kernel

private def box12112_24_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram192_run0.bind (run row12112Orientation.signs 32 0x84524251849054bab483b56354634263b872b37240816431432184904398429693659065b863b2638163516321639582b372648143814081927190718490619790659783b2639582b372917271324081927190714051936590659783))).map Grid.toRows)
private def box12112_24_gram192_run32 : Option (Grid 12) := box12112_24_gram192_run32Rows.map Grid.ofRows
private theorem box12112_24_gram192_run32_eq : (box12112_24_gram192_run0.bind (run row12112Orientation.signs 32 0x84524251849054bab483b56354634263b872b37240816431432184904398429693659065b863b2638163516321639582b372648143814081927190718490619790659783b2639582b372917271324081927190714051936590659783)) = box12112_24_gram192_run32 := by decide +kernel

private def box12112_24_gram192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram192_run32.bind (run row12112Orientation.signs 14 0x84524251849054bab483b56354634263b872b3724081643143218490))).map Grid.toRows)
private def box12112_24_gram192_run64 : Option (Grid 12) := box12112_24_gram192_run64Rows.map Grid.ofRows
private theorem box12112_24_gram192_run64_eq : (box12112_24_gram192_run32.bind (run row12112Orientation.signs 14 0x84524251849054bab483b56354634263b872b3724081643143218490)) = box12112_24_gram192_run64 := by decide +kernel

private theorem box12112_24_gram192_run : box12112_24_gram190_right.bind (run row12112Orientation.signs 78 0x84524251849054bab483b56354634263b872b37240816431432184904398429693659065b863b2638163516321639582b372648143814081927190718490619790659783b2639582b372917271324081927190714051936590659783b2638163516321639582b372703284919271619792867285936586737563b2639582b37291727632653271329271928672857563b26381635382508286528032) = box12112_24_gram192_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0x84524251849054bab483b56354634263b872b37240816431432184904398429693659065b863b2638163516321639582b372648143814081927190718490619790659783b2639582b372917271324081927190714051936590659783b2638163516321639582b372703284919271619792867285936586737563b2639582b37291727632653271329271928672857563b26381635382508286528032 box12112_24_gram192_run0_eq (run_from_eq row12112Orientation.signs 32 14 0x84524251849054bab483b56354634263b872b37240816431432184904398429693659065b863b2638163516321639582b372648143814081927190718490619790659783b2639582b372917271324081927190714051936590659783 box12112_24_gram192_run32_eq (box12112_24_gram192_run64_eq))

def box12112_24_gram192 : Tree 12 := .close 78 0x84524251849054bab483b56354634263b872b37240816431432184904398429693659065b863b2638163516321639582b372648143814081927190718490619790659783b2639582b372917271324081927190714051936590659783b2638163516321639582b372703284919271619792867285936586737563b2639582b37291727632653271329271928672857563b26381635382508286528032
private theorem box12112_24_gram192_checked : box12112_24_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram190_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram192_run (by decide +kernel)

def box12112_24_gram190 : Tree 12 := .split 9 0xb387b863b387b863b3767683506265326032 2 8 (-168633216555330) box12112_24_gram191 box12112_24_gram192
private theorem box12112_24_gram190_checked : box12112_24_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram188_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram190_run box12112_24_gram190_left_eq box12112_24_gram190_right_eq box12112_24_gram191_checked box12112_24_gram192_checked

def box12112_24_gram188 : Tree 12 := .split 17 0x6197a194b37291727632713292867285728375635382863265326132513280322130 3 6 (-22112221893231) box12112_24_gram189 box12112_24_gram190
private theorem box12112_24_gram188_checked : box12112_24_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram187_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram188_run box12112_24_gram188_left_eq box12112_24_gram188_right_eq box12112_24_gram189_checked box12112_24_gram190_checked

private def box12112_24_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram187_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram193_run0 : Option (Grid 12) := box12112_24_gram193_run0Rows.map Grid.ofRows
private theorem box12112_24_gram193_run0_eq : (box12112_24_gram187_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram193_run0 := by decide +kernel

private theorem box12112_24_gram193_run : box12112_24_gram187_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram193_run0 :=
  box12112_24_gram193_run0_eq

def box12112_24_gram193 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram193_checked : box12112_24_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram187_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram193_run (by decide +kernel)

def box12112_24_gram187 : Tree 12 := .split 1 0x5082 2 3 (37027059895470) box12112_24_gram188 box12112_24_gram193
private theorem box12112_24_gram187_checked : box12112_24_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram187_run box12112_24_gram187_left_eq box12112_24_gram187_right_eq box12112_24_gram188_checked box12112_24_gram193_checked

def box12112_24_gram185 : Tree 12 := .split 2 0x76838673 2 8 (-174315018758165) box12112_24_gram186 box12112_24_gram187
private theorem box12112_24_gram185_checked : box12112_24_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram184_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram185_run box12112_24_gram185_left_eq box12112_24_gram185_right_eq box12112_24_gram186_checked box12112_24_gram187_checked

private def box12112_24_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram184_right.bind (run row12112Orientation.signs 5 0xb387b863b3877683b863))).map Grid.toRows)
private def box12112_24_gram194_run0 : Option (Grid 12) := box12112_24_gram194_run0Rows.map Grid.ofRows
private theorem box12112_24_gram194_run0_eq : (box12112_24_gram184_right.bind (run row12112Orientation.signs 5 0xb387b863b3877683b863)) = box12112_24_gram194_run0 := by decide +kernel

private theorem box12112_24_gram194_run : box12112_24_gram184_right.bind (run row12112Orientation.signs 5 0xb387b863b3877683b863) = box12112_24_gram194_run0 :=
  box12112_24_gram194_run0_eq

private def box12112_24_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram194_run0 0 0 2 8 (-174315018758165) false).map Grid.toRows)
private def box12112_24_gram194_left : Option (Grid 12) := box12112_24_gram194_leftRows.map Grid.ofRows
private theorem box12112_24_gram194_left_eq : splitChild? row12112Orientation.signs box12112_24_gram194_run0 0 0 2 8 (-174315018758165) false = box12112_24_gram194_left := by decide +kernel

private def box12112_24_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram194_run0 0 0 2 8 (-174315018758165) true).map Grid.toRows)
private def box12112_24_gram194_right : Option (Grid 12) := box12112_24_gram194_rightRows.map Grid.ofRows
private theorem box12112_24_gram194_right_eq : splitChild? row12112Orientation.signs box12112_24_gram194_run0 0 0 2 8 (-174315018758165) true = box12112_24_gram194_right := by decide +kernel

private def box12112_24_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram194_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram195_run0 : Option (Grid 12) := box12112_24_gram195_run0Rows.map Grid.ofRows
private theorem box12112_24_gram195_run0_eq : (box12112_24_gram194_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram195_run0 := by decide +kernel

private theorem box12112_24_gram195_run : box12112_24_gram194_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram195_run0 :=
  box12112_24_gram195_run0_eq

def box12112_24_gram195 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram195_checked : box12112_24_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram194_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram195_run (by decide +kernel)

private def box12112_24_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram194_right.bind (run row12112Orientation.signs 3 0xb387b8635082))).map Grid.toRows)
private def box12112_24_gram196_run0 : Option (Grid 12) := box12112_24_gram196_run0Rows.map Grid.ofRows
private theorem box12112_24_gram196_run0_eq : (box12112_24_gram194_right.bind (run row12112Orientation.signs 3 0xb387b8635082)) = box12112_24_gram196_run0 := by decide +kernel

private theorem box12112_24_gram196_run : box12112_24_gram194_right.bind (run row12112Orientation.signs 3 0xb387b8635082) = box12112_24_gram196_run0 :=
  box12112_24_gram196_run0_eq

private def box12112_24_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram196_run0 0 0 2 3 (37027059895470) false).map Grid.toRows)
private def box12112_24_gram196_left : Option (Grid 12) := box12112_24_gram196_leftRows.map Grid.ofRows
private theorem box12112_24_gram196_left_eq : splitChild? row12112Orientation.signs box12112_24_gram196_run0 0 0 2 3 (37027059895470) false = box12112_24_gram196_left := by decide +kernel

private def box12112_24_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram196_run0 0 0 2 3 (37027059895470) true).map Grid.toRows)
private def box12112_24_gram196_right : Option (Grid 12) := box12112_24_gram196_rightRows.map Grid.ofRows
private theorem box12112_24_gram196_right_eq : splitChild? row12112Orientation.signs box12112_24_gram196_run0 0 0 2 3 (37027059895470) true = box12112_24_gram196_right := by decide +kernel

private def box12112_24_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram196_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b082b372b263b372b263b372b263b3727285b2637532b38772857283b173b8637563538286326532513280322130))).map Grid.toRows)
private def box12112_24_gram197_run0 : Option (Grid 12) := box12112_24_gram197_run0Rows.map Grid.ofRows
private theorem box12112_24_gram197_run0_eq : (box12112_24_gram196_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b082b372b263b372b263b372b263b3727285b2637532b38772857283b173b8637563538286326532513280322130)) = box12112_24_gram197_run0 := by decide +kernel

private def box12112_24_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram197_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_24_gram197_run32 : Option (Grid 12) := box12112_24_gram197_run32Rows.map Grid.ofRows
private theorem box12112_24_gram197_run32_eq : (box12112_24_gram197_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_24_gram197_run32 := by decide +kernel

private theorem box12112_24_gram197_run : box12112_24_gram196_left.bind (run row12112Orientation.signs 34 0xb263b372b263b372b263b372b263b372b263b372b263b082b372b263b372b263b372b263b3727285b2637532b38772857283b173b8637563538286326532513280322130) = box12112_24_gram197_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b263b372b263b372b263b372b263b372b263b082b372b263b372b263b372b263b3727285b2637532b38772857283b173b8637563538286326532513280322130 box12112_24_gram197_run0_eq (box12112_24_gram197_run32_eq)

private def box12112_24_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram197_run32 0 0 3 6 (-10290783233313) false).map Grid.toRows)
private def box12112_24_gram197_left : Option (Grid 12) := box12112_24_gram197_leftRows.map Grid.ofRows
private theorem box12112_24_gram197_left_eq : splitChild? row12112Orientation.signs box12112_24_gram197_run32 0 0 3 6 (-10290783233313) false = box12112_24_gram197_left := by decide +kernel

private def box12112_24_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram197_run32 0 0 3 6 (-10290783233313) true).map Grid.toRows)
private def box12112_24_gram197_right : Option (Grid 12) := box12112_24_gram197_rightRows.map Grid.ofRows
private theorem box12112_24_gram197_right_eq : splitChild? row12112Orientation.signs box12112_24_gram197_run32 0 0 3 6 (-10290783233313) true = box12112_24_gram197_right := by decide +kernel

private def box12112_24_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram197_left.bind (run row12112Orientation.signs 32 0xa0b76197b2635163b063b082b372a721a285b2637063b372a8b57285a194b863b5637563b263b37291727132703292867285768386737563b263b372506286327632653261326032))).map Grid.toRows)
private def box12112_24_gram198_run0 : Option (Grid 12) := box12112_24_gram198_run0Rows.map Grid.ofRows
private theorem box12112_24_gram198_run0_eq : (box12112_24_gram197_left.bind (run row12112Orientation.signs 32 0xa0b76197b2635163b063b082b372a721a285b2637063b372a8b57285a194b863b5637563b263b37291727132703292867285768386737563b263b372506286327632653261326032)) = box12112_24_gram198_run0 := by decide +kernel

private def box12112_24_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram198_run0.bind (run row12112Orientation.signs 4 0xa0b76197b2635163))).map Grid.toRows)
private def box12112_24_gram198_run32 : Option (Grid 12) := box12112_24_gram198_run32Rows.map Grid.ofRows
private theorem box12112_24_gram198_run32_eq : (box12112_24_gram198_run0.bind (run row12112Orientation.signs 4 0xa0b76197b2635163)) = box12112_24_gram198_run32 := by decide +kernel

private theorem box12112_24_gram198_run : box12112_24_gram197_left.bind (run row12112Orientation.signs 36 0xa0b76197b2635163b063b082b372a721a285b2637063b372a8b57285a194b863b5637563b263b37291727132703292867285768386737563b263b372506286327632653261326032) = box12112_24_gram198_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xa0b76197b2635163b063b082b372a721a285b2637063b372a8b57285a194b863b5637563b263b37291727132703292867285768386737563b263b372506286327632653261326032 box12112_24_gram198_run0_eq (box12112_24_gram198_run32_eq)

private def box12112_24_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram198_run32 0 0 2 8 (-168633216555330) false).map Grid.toRows)
private def box12112_24_gram198_left : Option (Grid 12) := box12112_24_gram198_leftRows.map Grid.ofRows
private theorem box12112_24_gram198_left_eq : splitChild? row12112Orientation.signs box12112_24_gram198_run32 0 0 2 8 (-168633216555330) false = box12112_24_gram198_left := by decide +kernel

private def box12112_24_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram198_run32 0 0 2 8 (-168633216555330) true).map Grid.toRows)
private def box12112_24_gram198_right : Option (Grid 12) := box12112_24_gram198_rightRows.map Grid.ofRows
private theorem box12112_24_gram198_right_eq : splitChild? row12112Orientation.signs box12112_24_gram198_run32 0 0 2 8 (-168633216555330) true = box12112_24_gram198_right := by decide +kernel

private def box12112_24_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram198_left.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_24_gram199_run0 : Option (Grid 12) := box12112_24_gram199_run0Rows.map Grid.ofRows
private theorem box12112_24_gram199_run0_eq : (box12112_24_gram198_left.bind (run row12112Orientation.signs 1 0x5283)) = box12112_24_gram199_run0 := by decide +kernel

private theorem box12112_24_gram199_run : box12112_24_gram198_left.bind (run row12112Orientation.signs 1 0x5283) = box12112_24_gram199_run0 :=
  box12112_24_gram199_run0_eq

def box12112_24_gram199 : Tree 12 := .close 1 0x5283
private theorem box12112_24_gram199_checked : box12112_24_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram198_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram199_run (by decide +kernel)

private def box12112_24_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram198_right.bind (run row12112Orientation.signs 32 0x10a5a165a06561a4a194a6b3a653a941a321a150a31051baa0b8a3b7a8b5b1a5a285b5635163b063b872b37291726532b1327132a051a150a0b8a8b57285b5637563b2635163b0635382b0825082b872b3728032a051))).map Grid.toRows)
private def box12112_24_gram200_run0 : Option (Grid 12) := box12112_24_gram200_run0Rows.map Grid.ofRows
private theorem box12112_24_gram200_run0_eq : (box12112_24_gram198_right.bind (run row12112Orientation.signs 32 0x10a5a165a06561a4a194a6b3a653a941a321a150a31051baa0b8a3b7a8b5b1a5a285b5635163b063b872b37291726532b1327132a051a150a0b8a8b57285b5637563b2635163b0635382b0825082b872b3728032a051)) = box12112_24_gram200_run0 := by decide +kernel

private def box12112_24_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram200_run0.bind (run row12112Orientation.signs 11 0x10a5a165a06561a4a194a6b3a653a941a321a150a310))).map Grid.toRows)
private def box12112_24_gram200_run32 : Option (Grid 12) := box12112_24_gram200_run32Rows.map Grid.ofRows
private theorem box12112_24_gram200_run32_eq : (box12112_24_gram200_run0.bind (run row12112Orientation.signs 11 0x10a5a165a06561a4a194a6b3a653a941a321a150a310)) = box12112_24_gram200_run32 := by decide +kernel

private theorem box12112_24_gram200_run : box12112_24_gram198_right.bind (run row12112Orientation.signs 43 0x10a5a165a06561a4a194a6b3a653a941a321a150a31051baa0b8a3b7a8b5b1a5a285b5635163b063b872b37291726532b1327132a051a150a0b8a8b57285b5637563b2635163b0635382b0825082b872b3728032a051) = box12112_24_gram200_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x10a5a165a06561a4a194a6b3a653a941a321a150a31051baa0b8a3b7a8b5b1a5a285b5635163b063b872b37291726532b1327132a051a150a0b8a8b57285b5637563b2635163b0635382b0825082b872b3728032a051 box12112_24_gram200_run0_eq (box12112_24_gram200_run32_eq)

def box12112_24_gram200 : Tree 12 := .close 43 0x10a5a165a06561a4a194a6b3a653a941a321a150a31051baa0b8a3b7a8b5b1a5a285b5635163b063b872b37291726532b1327132a051a150a0b8a8b57285b5637563b2635163b0635382b0825082b872b3728032a051
private theorem box12112_24_gram200_checked : box12112_24_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram198_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram200_run (by decide +kernel)

def box12112_24_gram198 : Tree 12 := .split 36 0xa0b76197b2635163b063b082b372a721a285b2637063b372a8b57285a194b863b5637563b263b37291727132703292867285768386737563b263b372506286327632653261326032 2 8 (-168633216555330) box12112_24_gram199 box12112_24_gram200
private theorem box12112_24_gram198_checked : box12112_24_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram197_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram198_run box12112_24_gram198_left_eq box12112_24_gram198_right_eq box12112_24_gram199_checked box12112_24_gram200_checked

private def box12112_24_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram197_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a653a253a321a150a31051bab1a5a285a194b563b3729172b132a150a0b8a3b7a8b5b863b563b2635163b063b372a051a150a0b861979286a8b5a1948673b863b563b2635163b063b3729172763271329271a051619792867285a19486737563b2635163b3729172a052763271329286728576837563b263b37250628652653261326032))).map Grid.toRows)
private def box12112_24_gram201_run0 : Option (Grid 12) := box12112_24_gram201_run0Rows.map Grid.ofRows
private theorem box12112_24_gram201_run0_eq : (box12112_24_gram197_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a653a253a321a150a31051bab1a5a285a194b563b3729172b132a150a0b8a3b7a8b5b863b563b2635163b063b372a051a150a0b861979286a8b5a1948673b863b563b2635163b063b3729172763271329271a051619792867285a19486737563b2635163b3729172a052763271329286728576837563b263b37250628652653261326032)) = box12112_24_gram201_run0 := by decide +kernel

private def box12112_24_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram201_run0.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a653a253a321a150a31051bab1a5a285a194b563b3729172b132a150a0b8a3b7a8b5b863b563b2635163b063b372a051a150a0b861979286a8b5a1948673b863b563b263))).map Grid.toRows)
private def box12112_24_gram201_run32 : Option (Grid 12) := box12112_24_gram201_run32Rows.map Grid.ofRows
private theorem box12112_24_gram201_run32_eq : (box12112_24_gram201_run0.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a653a253a321a150a31051bab1a5a285a194b563b3729172b132a150a0b8a3b7a8b5b863b563b2635163b063b372a051a150a0b861979286a8b5a1948673b863b563b263)) = box12112_24_gram201_run32 := by decide +kernel

private def box12112_24_gram201_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram201_run32.bind (run row12112Orientation.signs 5 0x21baa1b6b1a5a653a253))).map Grid.toRows)
private def box12112_24_gram201_run64 : Option (Grid 12) := box12112_24_gram201_run64Rows.map Grid.ofRows
private theorem box12112_24_gram201_run64_eq : (box12112_24_gram201_run32.bind (run row12112Orientation.signs 5 0x21baa1b6b1a5a653a253)) = box12112_24_gram201_run64 := by decide +kernel

private theorem box12112_24_gram201_run : box12112_24_gram197_right.bind (run row12112Orientation.signs 69 0x21baa1b6b1a5a653a253a321a150a31051bab1a5a285a194b563b3729172b132a150a0b8a3b7a8b5b863b563b2635163b063b372a051a150a0b861979286a8b5a1948673b863b563b2635163b063b3729172763271329271a051619792867285a19486737563b2635163b3729172a052763271329286728576837563b263b37250628652653261326032) = box12112_24_gram201_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x21baa1b6b1a5a653a253a321a150a31051bab1a5a285a194b563b3729172b132a150a0b8a3b7a8b5b863b563b2635163b063b372a051a150a0b861979286a8b5a1948673b863b563b2635163b063b3729172763271329271a051619792867285a19486737563b2635163b3729172a052763271329286728576837563b263b37250628652653261326032 box12112_24_gram201_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x21baa1b6b1a5a653a253a321a150a31051bab1a5a285a194b563b3729172b132a150a0b8a3b7a8b5b863b563b2635163b063b372a051a150a0b861979286a8b5a1948673b863b563b263 box12112_24_gram201_run32_eq (box12112_24_gram201_run64_eq))

def box12112_24_gram201 : Tree 12 := .close 69 0x21baa1b6b1a5a653a253a321a150a31051bab1a5a285a194b563b3729172b132a150a0b8a3b7a8b5b863b563b2635163b063b372a051a150a0b861979286a8b5a1948673b863b563b2635163b063b3729172763271329271a051619792867285a19486737563b2635163b3729172a052763271329286728576837563b263b37250628652653261326032
private theorem box12112_24_gram201_checked : box12112_24_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram197_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram201_run (by decide +kernel)

def box12112_24_gram197 : Tree 12 := .split 34 0xb263b372b263b372b263b372b263b372b263b372b263b082b372b263b372b263b372b263b3727285b2637532b38772857283b173b8637563538286326532513280322130 3 6 (-10290783233313) box12112_24_gram198 box12112_24_gram201
private theorem box12112_24_gram197_checked : box12112_24_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram196_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram197_run box12112_24_gram197_left_eq box12112_24_gram197_right_eq box12112_24_gram198_checked box12112_24_gram201_checked

private def box12112_24_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram196_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram202_run0 : Option (Grid 12) := box12112_24_gram202_run0Rows.map Grid.ofRows
private theorem box12112_24_gram202_run0_eq : (box12112_24_gram196_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram202_run0 := by decide +kernel

private theorem box12112_24_gram202_run : box12112_24_gram196_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram202_run0 :=
  box12112_24_gram202_run0_eq

def box12112_24_gram202 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram202_checked : box12112_24_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram196_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram202_run (by decide +kernel)

def box12112_24_gram196 : Tree 12 := .split 3 0xb387b8635082 2 3 (37027059895470) box12112_24_gram197 box12112_24_gram202
private theorem box12112_24_gram196_checked : box12112_24_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram194_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram196_run box12112_24_gram196_left_eq box12112_24_gram196_right_eq box12112_24_gram197_checked box12112_24_gram202_checked

def box12112_24_gram194 : Tree 12 := .split 5 0xb387b863b3877683b863 2 8 (-174315018758165) box12112_24_gram195 box12112_24_gram196
private theorem box12112_24_gram194_checked : box12112_24_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram184_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram194_run box12112_24_gram194_left_eq box12112_24_gram194_right_eq box12112_24_gram195_checked box12112_24_gram196_checked

def box12112_24_gram184 : Tree 12 := .split 1 0x8632 3 6 (-16201502563272) box12112_24_gram185 box12112_24_gram194
private theorem box12112_24_gram184_checked : box12112_24_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram184_run box12112_24_gram184_left_eq box12112_24_gram184_right_eq box12112_24_gram185_checked box12112_24_gram194_checked

private def box12112_24_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram183_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram203_run0 : Option (Grid 12) := box12112_24_gram203_run0Rows.map Grid.ofRows
private theorem box12112_24_gram203_run0_eq : (box12112_24_gram183_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram203_run0 := by decide +kernel

private theorem box12112_24_gram203_run : box12112_24_gram183_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram203_run0 :=
  box12112_24_gram203_run0_eq

def box12112_24_gram203 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram203_checked : box12112_24_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram183_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram203_run (by decide +kernel)

def box12112_24_gram183 : Tree 12 := .split 0 0x0 2 3 (47465958306483) box12112_24_gram184 box12112_24_gram203
private theorem box12112_24_gram183_checked : box12112_24_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram181_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram183_run box12112_24_gram183_left_eq box12112_24_gram183_right_eq box12112_24_gram184_checked box12112_24_gram203_checked

def box12112_24_gram181 : Tree 12 := .split 0 0x0 2 8 (-185678623163834) box12112_24_gram182 box12112_24_gram183
private theorem box12112_24_gram181_checked : box12112_24_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram180_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram181_run box12112_24_gram181_left_eq box12112_24_gram181_right_eq box12112_24_gram182_checked box12112_24_gram183_checked

private theorem box12112_24_gram204_run : box12112_24_gram180_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram180_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram180_right

private def box12112_24_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram180_right 0 0 2 8 (-185678623163834) false).map Grid.toRows)
private def box12112_24_gram204_left : Option (Grid 12) := box12112_24_gram204_leftRows.map Grid.ofRows
private theorem box12112_24_gram204_left_eq : splitChild? row12112Orientation.signs box12112_24_gram180_right 0 0 2 8 (-185678623163834) false = box12112_24_gram204_left := by decide +kernel

private def box12112_24_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram180_right 0 0 2 8 (-185678623163834) true).map Grid.toRows)
private def box12112_24_gram204_right : Option (Grid 12) := box12112_24_gram204_rightRows.map Grid.ofRows
private theorem box12112_24_gram204_right_eq : splitChild? row12112Orientation.signs box12112_24_gram180_right 0 0 2 8 (-185678623163834) true = box12112_24_gram204_right := by decide +kernel

private def box12112_24_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram204_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram205_run0 : Option (Grid 12) := box12112_24_gram205_run0Rows.map Grid.ofRows
private theorem box12112_24_gram205_run0_eq : (box12112_24_gram204_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram205_run0 := by decide +kernel

private theorem box12112_24_gram205_run : box12112_24_gram204_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram205_run0 :=
  box12112_24_gram205_run0_eq

def box12112_24_gram205 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram205_checked : box12112_24_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram204_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram205_run (by decide +kernel)

private theorem box12112_24_gram206_run : box12112_24_gram204_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram204_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram204_right

private def box12112_24_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram204_right 0 0 2 3 (47465958306483) false).map Grid.toRows)
private def box12112_24_gram206_left : Option (Grid 12) := box12112_24_gram206_leftRows.map Grid.ofRows
private theorem box12112_24_gram206_left_eq : splitChild? row12112Orientation.signs box12112_24_gram204_right 0 0 2 3 (47465958306483) false = box12112_24_gram206_left := by decide +kernel

private def box12112_24_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram204_right 0 0 2 3 (47465958306483) true).map Grid.toRows)
private def box12112_24_gram206_right : Option (Grid 12) := box12112_24_gram206_rightRows.map Grid.ofRows
private theorem box12112_24_gram206_right_eq : splitChild? row12112Orientation.signs box12112_24_gram204_right 0 0 2 3 (47465958306483) true = box12112_24_gram206_right := by decide +kernel

private theorem box12112_24_gram207_run : box12112_24_gram206_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram206_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram206_left

private def box12112_24_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram206_left 0 0 3 6 (7441374756564) false).map Grid.toRows)
private def box12112_24_gram207_left : Option (Grid 12) := box12112_24_gram207_leftRows.map Grid.ofRows
private theorem box12112_24_gram207_left_eq : splitChild? row12112Orientation.signs box12112_24_gram206_left 0 0 3 6 (7441374756564) false = box12112_24_gram207_left := by decide +kernel

private def box12112_24_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram206_left 0 0 3 6 (7441374756564) true).map Grid.toRows)
private def box12112_24_gram207_right : Option (Grid 12) := box12112_24_gram207_rightRows.map Grid.ofRows
private theorem box12112_24_gram207_right_eq : splitChild? row12112Orientation.signs box12112_24_gram206_left 0 0 3 6 (7441374756564) true = box12112_24_gram207_right := by decide +kernel

private def box12112_24_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram207_left.bind (run row12112Orientation.signs 2 0x76838632))).map Grid.toRows)
private def box12112_24_gram208_run0 : Option (Grid 12) := box12112_24_gram208_run0Rows.map Grid.ofRows
private theorem box12112_24_gram208_run0_eq : (box12112_24_gram207_left.bind (run row12112Orientation.signs 2 0x76838632)) = box12112_24_gram208_run0 := by decide +kernel

private theorem box12112_24_gram208_run : box12112_24_gram207_left.bind (run row12112Orientation.signs 2 0x76838632) = box12112_24_gram208_run0 :=
  box12112_24_gram208_run0_eq

private def box12112_24_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram208_run0 0 0 2 8 (-174315018758165) false).map Grid.toRows)
private def box12112_24_gram208_left : Option (Grid 12) := box12112_24_gram208_leftRows.map Grid.ofRows
private theorem box12112_24_gram208_left_eq : splitChild? row12112Orientation.signs box12112_24_gram208_run0 0 0 2 8 (-174315018758165) false = box12112_24_gram208_left := by decide +kernel

private def box12112_24_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram208_run0 0 0 2 8 (-174315018758165) true).map Grid.toRows)
private def box12112_24_gram208_right : Option (Grid 12) := box12112_24_gram208_rightRows.map Grid.ofRows
private theorem box12112_24_gram208_right_eq : splitChild? row12112Orientation.signs box12112_24_gram208_run0 0 0 2 8 (-174315018758165) true = box12112_24_gram208_right := by decide +kernel

private def box12112_24_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram208_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram209_run0 : Option (Grid 12) := box12112_24_gram209_run0Rows.map Grid.ofRows
private theorem box12112_24_gram209_run0_eq : (box12112_24_gram208_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram209_run0 := by decide +kernel

private theorem box12112_24_gram209_run : box12112_24_gram208_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram209_run0 :=
  box12112_24_gram209_run0_eq

def box12112_24_gram209 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram209_checked : box12112_24_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram208_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram209_run (by decide +kernel)

private def box12112_24_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram208_right.bind (run row12112Orientation.signs 4 0xb173b387b8635082))).map Grid.toRows)
private def box12112_24_gram210_run0 : Option (Grid 12) := box12112_24_gram210_run0Rows.map Grid.ofRows
private theorem box12112_24_gram210_run0_eq : (box12112_24_gram208_right.bind (run row12112Orientation.signs 4 0xb173b387b8635082)) = box12112_24_gram210_run0 := by decide +kernel

private theorem box12112_24_gram210_run : box12112_24_gram208_right.bind (run row12112Orientation.signs 4 0xb173b387b8635082) = box12112_24_gram210_run0 :=
  box12112_24_gram210_run0_eq

private def box12112_24_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram210_run0 0 0 2 3 (37027059895470) false).map Grid.toRows)
private def box12112_24_gram210_left : Option (Grid 12) := box12112_24_gram210_leftRows.map Grid.ofRows
private theorem box12112_24_gram210_left_eq : splitChild? row12112Orientation.signs box12112_24_gram210_run0 0 0 2 3 (37027059895470) false = box12112_24_gram210_left := by decide +kernel

private def box12112_24_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram210_run0 0 0 2 3 (37027059895470) true).map Grid.toRows)
private def box12112_24_gram210_right : Option (Grid 12) := box12112_24_gram210_rightRows.map Grid.ofRows
private theorem box12112_24_gram210_right_eq : splitChild? row12112Orientation.signs box12112_24_gram210_run0 0 0 2 3 (37027059895470) true = box12112_24_gram210_right := by decide +kernel

private def box12112_24_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram210_left.bind (run row12112Orientation.signs 27 0xb263b372a194b263b37291727285b263b37275327132b263b372a0529286728572837563b26353825062865286326532513280322130))).map Grid.toRows)
private def box12112_24_gram211_run0 : Option (Grid 12) := box12112_24_gram211_run0Rows.map Grid.ofRows
private theorem box12112_24_gram211_run0_eq : (box12112_24_gram210_left.bind (run row12112Orientation.signs 27 0xb263b372a194b263b37291727285b263b37275327132b263b372a0529286728572837563b26353825062865286326532513280322130)) = box12112_24_gram211_run0 := by decide +kernel

private theorem box12112_24_gram211_run : box12112_24_gram210_left.bind (run row12112Orientation.signs 27 0xb263b372a194b263b37291727285b263b37275327132b263b372a0529286728572837563b26353825062865286326532513280322130) = box12112_24_gram211_run0 :=
  box12112_24_gram211_run0_eq

private def box12112_24_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram211_run0 0 0 3 6 (1530655426605) false).map Grid.toRows)
private def box12112_24_gram211_left : Option (Grid 12) := box12112_24_gram211_leftRows.map Grid.ofRows
private theorem box12112_24_gram211_left_eq : splitChild? row12112Orientation.signs box12112_24_gram211_run0 0 0 3 6 (1530655426605) false = box12112_24_gram211_left := by decide +kernel

private def box12112_24_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram211_run0 0 0 3 6 (1530655426605) true).map Grid.toRows)
private def box12112_24_gram211_right : Option (Grid 12) := box12112_24_gram211_rightRows.map Grid.ofRows
private theorem box12112_24_gram211_right_eq : splitChild? row12112Orientation.signs box12112_24_gram211_run0 0 0 3 6 (1530655426605) true = box12112_24_gram211_right := by decide +kernel

private def box12112_24_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram211_left.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2b3a2b372a372a251a051a3215021a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b263b063b3729172b132a051a150a0b89286a8b5a1948673b863b563b263b063b372917276327132a051a721a150a0b89286a8b5a2857285a1948673b863b5637563b263b063b082b3729172763271329271a05192867285768386737563b2635163b372506286327632653261326032))).map Grid.toRows)
private def box12112_24_gram212_run0 : Option (Grid 12) := box12112_24_gram212_run0Rows.map Grid.ofRows
private theorem box12112_24_gram212_run0_eq : (box12112_24_gram211_left.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2b3a2b372a372a251a051a3215021a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b263b063b3729172b132a051a150a0b89286a8b5a1948673b863b563b263b063b372917276327132a051a721a150a0b89286a8b5a2857285a1948673b863b5637563b263b063b082b3729172763271329271a05192867285768386737563b2635163b372506286327632653261326032)) = box12112_24_gram212_run0 := by decide +kernel

private def box12112_24_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram212_run0.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2b3a2b372a372a251a051a3215021a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b263b063b3729172b132a051a150a0b89286a8b5a1948673b863b563b263b063b372917276327132a051a721a150a0b8))).map Grid.toRows)
private def box12112_24_gram212_run32 : Option (Grid 12) := box12112_24_gram212_run32Rows.map Grid.ofRows
private theorem box12112_24_gram212_run32_eq : (box12112_24_gram212_run0.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2b3a2b372a372a251a051a3215021a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b263b063b3729172b132a051a150a0b89286a8b5a1948673b863b563b263b063b372917276327132a051a721a150a0b8)) = box12112_24_gram212_run32 := by decide +kernel

private def box12112_24_gram212_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram212_run32.bind (run row12112Orientation.signs 15 0x10a3a063a653a3b2b3a2b372a372a251a051a3215021a1502150a31051ba))).map Grid.toRows)
private def box12112_24_gram212_run64 : Option (Grid 12) := box12112_24_gram212_run64Rows.map Grid.ofRows
private theorem box12112_24_gram212_run64_eq : (box12112_24_gram212_run32.bind (run row12112Orientation.signs 15 0x10a3a063a653a3b2b3a2b372a372a251a051a3215021a1502150a31051ba)) = box12112_24_gram212_run64 := by decide +kernel

private theorem box12112_24_gram212_run : box12112_24_gram211_left.bind (run row12112Orientation.signs 79 0x10a3a063a653a3b2b3a2b372a372a251a051a3215021a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b263b063b3729172b132a051a150a0b89286a8b5a1948673b863b563b263b063b372917276327132a051a721a150a0b89286a8b5a2857285a1948673b863b5637563b263b063b082b3729172763271329271a05192867285768386737563b2635163b372506286327632653261326032) = box12112_24_gram212_run64 :=
  run_from_eq row12112Orientation.signs 32 47 0x10a3a063a653a3b2b3a2b372a372a251a051a3215021a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b263b063b3729172b132a051a150a0b89286a8b5a1948673b863b563b263b063b372917276327132a051a721a150a0b89286a8b5a2857285a1948673b863b5637563b263b063b082b3729172763271329271a05192867285768386737563b2635163b372506286327632653261326032 box12112_24_gram212_run0_eq (run_from_eq row12112Orientation.signs 32 15 0x10a3a063a653a3b2b3a2b372a372a251a051a3215021a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b263b063b3729172b132a051a150a0b89286a8b5a1948673b863b563b263b063b372917276327132a051a721a150a0b8 box12112_24_gram212_run32_eq (box12112_24_gram212_run64_eq))

def box12112_24_gram212 : Tree 12 := .close 79 0x10a3a063a653a3b2b3a2b372a372a251a051a3215021a1502150a31051baa0b8a3b7a8b5b1a5a285a194b863b563b263b063b3729172b132a051a150a0b89286a8b5a1948673b863b563b263b063b372917276327132a051a721a150a0b89286a8b5a2857285a1948673b863b5637563b263b063b082b3729172763271329271a05192867285768386737563b2635163b372506286327632653261326032
private theorem box12112_24_gram212_checked : box12112_24_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram211_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram212_run (by decide +kernel)

private def box12112_24_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram211_right.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2a251a051a32153215021a1502150a31051baa3b7b1a5b372b132a051a150a0b8a8b5a285a194b863b563b263b063b37291728062a051a721a150a0b89286a8b5a28572859265a1948673b863b5637563b263b063b37291728062763271329586928672859265768386737563b2635163b082b37250627632653261326032))).map Grid.toRows)
private def box12112_24_gram213_run0 : Option (Grid 12) := box12112_24_gram213_run0Rows.map Grid.ofRows
private theorem box12112_24_gram213_run0_eq : (box12112_24_gram211_right.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2a251a051a32153215021a1502150a31051baa3b7b1a5b372b132a051a150a0b8a8b5a285a194b863b563b263b063b37291728062a051a721a150a0b89286a8b5a28572859265a1948673b863b5637563b263b063b37291728062763271329586928672859265768386737563b2635163b082b37250627632653261326032)) = box12112_24_gram213_run0 := by decide +kernel

private def box12112_24_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram213_run0.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2a251a051a32153215021a1502150a31051baa3b7b1a5b372b132a051a150a0b8a8b5a285a194b863b563b263b063b37291728062a051a721a150a0b89286))).map Grid.toRows)
private def box12112_24_gram213_run32 : Option (Grid 12) := box12112_24_gram213_run32Rows.map Grid.ofRows
private theorem box12112_24_gram213_run32_eq : (box12112_24_gram213_run0.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2a251a051a32153215021a1502150a31051baa3b7b1a5b372b132a051a150a0b8a8b5a285a194b863b563b263b063b37291728062a051a721a150a0b89286)) = box12112_24_gram213_run32 := by decide +kernel

private def box12112_24_gram213_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram213_run32.bind (run row12112Orientation.signs 3 0x10a3a063a653))).map Grid.toRows)
private def box12112_24_gram213_run64 : Option (Grid 12) := box12112_24_gram213_run64Rows.map Grid.ofRows
private theorem box12112_24_gram213_run64_eq : (box12112_24_gram213_run32.bind (run row12112Orientation.signs 3 0x10a3a063a653)) = box12112_24_gram213_run64 := by decide +kernel

private theorem box12112_24_gram213_run : box12112_24_gram211_right.bind (run row12112Orientation.signs 67 0x10a3a063a653a3b2a251a051a32153215021a1502150a31051baa3b7b1a5b372b132a051a150a0b8a8b5a285a194b863b563b263b063b37291728062a051a721a150a0b89286a8b5a28572859265a1948673b863b5637563b263b063b37291728062763271329586928672859265768386737563b2635163b082b37250627632653261326032) = box12112_24_gram213_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0x10a3a063a653a3b2a251a051a32153215021a1502150a31051baa3b7b1a5b372b132a051a150a0b8a8b5a285a194b863b563b263b063b37291728062a051a721a150a0b89286a8b5a28572859265a1948673b863b5637563b263b063b37291728062763271329586928672859265768386737563b2635163b082b37250627632653261326032 box12112_24_gram213_run0_eq (run_from_eq row12112Orientation.signs 32 3 0x10a3a063a653a3b2a251a051a32153215021a1502150a31051baa3b7b1a5b372b132a051a150a0b8a8b5a285a194b863b563b263b063b37291728062a051a721a150a0b89286 box12112_24_gram213_run32_eq (box12112_24_gram213_run64_eq))

def box12112_24_gram213 : Tree 12 := .close 67 0x10a3a063a653a3b2a251a051a32153215021a1502150a31051baa3b7b1a5b372b132a051a150a0b8a8b5a285a194b863b563b263b063b37291728062a051a721a150a0b89286a8b5a28572859265a1948673b863b5637563b263b063b37291728062763271329586928672859265768386737563b2635163b082b37250627632653261326032
private theorem box12112_24_gram213_checked : box12112_24_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram211_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram213_run (by decide +kernel)

def box12112_24_gram211 : Tree 12 := .split 27 0xb263b372a194b263b37291727285b263b37275327132b263b372a0529286728572837563b26353825062865286326532513280322130 3 6 (1530655426605) box12112_24_gram212 box12112_24_gram213
private theorem box12112_24_gram211_checked : box12112_24_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram210_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram211_run box12112_24_gram211_left_eq box12112_24_gram211_right_eq box12112_24_gram212_checked box12112_24_gram213_checked

private def box12112_24_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram210_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram214_run0 : Option (Grid 12) := box12112_24_gram214_run0Rows.map Grid.ofRows
private theorem box12112_24_gram214_run0_eq : (box12112_24_gram210_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram214_run0 := by decide +kernel

private theorem box12112_24_gram214_run : box12112_24_gram210_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram214_run0 :=
  box12112_24_gram214_run0_eq

def box12112_24_gram214 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram214_checked : box12112_24_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram210_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram214_run (by decide +kernel)

def box12112_24_gram210 : Tree 12 := .split 4 0xb173b387b8635082 2 3 (37027059895470) box12112_24_gram211 box12112_24_gram214
private theorem box12112_24_gram210_checked : box12112_24_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram208_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram210_run box12112_24_gram210_left_eq box12112_24_gram210_right_eq box12112_24_gram211_checked box12112_24_gram214_checked

def box12112_24_gram208 : Tree 12 := .split 2 0x76838632 2 8 (-174315018758165) box12112_24_gram209 box12112_24_gram210
private theorem box12112_24_gram208_checked : box12112_24_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram207_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram208_run box12112_24_gram208_left_eq box12112_24_gram208_right_eq box12112_24_gram209_checked box12112_24_gram210_checked

private def box12112_24_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram207_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_24_gram215_run0 : Option (Grid 12) := box12112_24_gram215_run0Rows.map Grid.ofRows
private theorem box12112_24_gram215_run0_eq : (box12112_24_gram207_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_24_gram215_run0 := by decide +kernel

private theorem box12112_24_gram215_run : box12112_24_gram207_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_24_gram215_run0 :=
  box12112_24_gram215_run0_eq

private def box12112_24_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram215_run0 0 0 2 8 (-174315018758165) false).map Grid.toRows)
private def box12112_24_gram215_left : Option (Grid 12) := box12112_24_gram215_leftRows.map Grid.ofRows
private theorem box12112_24_gram215_left_eq : splitChild? row12112Orientation.signs box12112_24_gram215_run0 0 0 2 8 (-174315018758165) false = box12112_24_gram215_left := by decide +kernel

private def box12112_24_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram215_run0 0 0 2 8 (-174315018758165) true).map Grid.toRows)
private def box12112_24_gram215_right : Option (Grid 12) := box12112_24_gram215_rightRows.map Grid.ofRows
private theorem box12112_24_gram215_right_eq : splitChild? row12112Orientation.signs box12112_24_gram215_run0 0 0 2 8 (-174315018758165) true = box12112_24_gram215_right := by decide +kernel

private def box12112_24_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram215_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram216_run0 : Option (Grid 12) := box12112_24_gram216_run0Rows.map Grid.ofRows
private theorem box12112_24_gram216_run0_eq : (box12112_24_gram215_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram216_run0 := by decide +kernel

private theorem box12112_24_gram216_run : box12112_24_gram215_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram216_run0 :=
  box12112_24_gram216_run0_eq

def box12112_24_gram216 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram216_checked : box12112_24_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram215_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram216_run (by decide +kernel)

private def box12112_24_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram215_right.bind (run row12112Orientation.signs 1 0x5082))).map Grid.toRows)
private def box12112_24_gram217_run0 : Option (Grid 12) := box12112_24_gram217_run0Rows.map Grid.ofRows
private theorem box12112_24_gram217_run0_eq : (box12112_24_gram215_right.bind (run row12112Orientation.signs 1 0x5082)) = box12112_24_gram217_run0 := by decide +kernel

private theorem box12112_24_gram217_run : box12112_24_gram215_right.bind (run row12112Orientation.signs 1 0x5082) = box12112_24_gram217_run0 :=
  box12112_24_gram217_run0_eq

private def box12112_24_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram217_run0 0 0 2 3 (37027059895470) false).map Grid.toRows)
private def box12112_24_gram217_left : Option (Grid 12) := box12112_24_gram217_leftRows.map Grid.ofRows
private theorem box12112_24_gram217_left_eq : splitChild? row12112Orientation.signs box12112_24_gram217_run0 0 0 2 3 (37027059895470) false = box12112_24_gram217_left := by decide +kernel

private def box12112_24_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram217_run0 0 0 2 3 (37027059895470) true).map Grid.toRows)
private def box12112_24_gram217_right : Option (Grid 12) := box12112_24_gram217_rightRows.map Grid.ofRows
private theorem box12112_24_gram217_right_eq : splitChild? row12112Orientation.signs box12112_24_gram217_run0 0 0 2 3 (37027059895470) true = box12112_24_gram217_right := by decide +kernel

private def box12112_24_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram217_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372728575324210728572837563b26353828632653251322130))).map Grid.toRows)
private def box12112_24_gram218_run0 : Option (Grid 12) := box12112_24_gram218_run0Rows.map Grid.ofRows
private theorem box12112_24_gram218_run0_eq : (box12112_24_gram217_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372728575324210728572837563b26353828632653251322130)) = box12112_24_gram218_run0 := by decide +kernel

private theorem box12112_24_gram218_run : box12112_24_gram217_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372728575324210728572837563b26353828632653251322130) = box12112_24_gram218_run0 :=
  box12112_24_gram218_run0_eq

private def box12112_24_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram218_run0 0 0 3 6 (13352094086523) false).map Grid.toRows)
private def box12112_24_gram218_left : Option (Grid 12) := box12112_24_gram218_leftRows.map Grid.ofRows
private theorem box12112_24_gram218_left_eq : splitChild? row12112Orientation.signs box12112_24_gram218_run0 0 0 3 6 (13352094086523) false = box12112_24_gram218_left := by decide +kernel

private def box12112_24_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram218_run0 0 0 3 6 (13352094086523) true).map Grid.toRows)
private def box12112_24_gram218_right : Option (Grid 12) := box12112_24_gram218_rightRows.map Grid.ofRows
private theorem box12112_24_gram218_right_eq : splitChild? row12112Orientation.signs box12112_24_gram218_run0 0 0 3 6 (13352094086523) true = box12112_24_gram218_right := by decide +kernel

private def box12112_24_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram218_left.bind (run row12112Orientation.signs 32 0x819691866194917474b2b4327432643274314231431042969286816343b2b3729172713264514251405154ba72859265b5637563b263b43243109586b3724251405154ba728576838673b5637563b2635163b37250628632763265326132))).map Grid.toRows)
private def box12112_24_gram219_run0 : Option (Grid 12) := box12112_24_gram219_run0Rows.map Grid.ofRows
private theorem box12112_24_gram219_run0_eq : (box12112_24_gram218_left.bind (run row12112Orientation.signs 32 0x819691866194917474b2b4327432643274314231431042969286816343b2b3729172713264514251405154ba72859265b5637563b263b43243109586b3724251405154ba728576838673b5637563b2635163b37250628632763265326132)) = box12112_24_gram219_run0 := by decide +kernel

private def box12112_24_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram219_run0.bind (run row12112Orientation.signs 15 0x819691866194917474b2b4327432643274314231431042969286816343b2))).map Grid.toRows)
private def box12112_24_gram219_run32 : Option (Grid 12) := box12112_24_gram219_run32Rows.map Grid.ofRows
private theorem box12112_24_gram219_run32_eq : (box12112_24_gram219_run0.bind (run row12112Orientation.signs 15 0x819691866194917474b2b4327432643274314231431042969286816343b2)) = box12112_24_gram219_run32 := by decide +kernel

private theorem box12112_24_gram219_run : box12112_24_gram218_left.bind (run row12112Orientation.signs 47 0x819691866194917474b2b4327432643274314231431042969286816343b2b3729172713264514251405154ba72859265b5637563b263b43243109586b3724251405154ba728576838673b5637563b2635163b37250628632763265326132) = box12112_24_gram219_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x819691866194917474b2b4327432643274314231431042969286816343b2b3729172713264514251405154ba72859265b5637563b263b43243109586b3724251405154ba728576838673b5637563b2635163b37250628632763265326132 box12112_24_gram219_run0_eq (box12112_24_gram219_run32_eq)

def box12112_24_gram219 : Tree 12 := .close 47 0x819691866194917474b2b4327432643274314231431042969286816343b2b3729172713264514251405154ba72859265b5637563b263b43243109586b3724251405154ba728576838673b5637563b2635163b37250628632763265326132
private theorem box12112_24_gram219_checked : box12112_24_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram218_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram219_run (by decide +kernel)

private def box12112_24_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram218_right.bind (run row12112Orientation.signs 32 0x81966194917474b29172b4327432743142314310429692869265867343b264514251405154ba9586b432713243104251405154bab563b26381635163b37250628652763265326132))).map Grid.toRows)
private def box12112_24_gram220_run0 : Option (Grid 12) := box12112_24_gram220_run0Rows.map Grid.ofRows
private theorem box12112_24_gram220_run0_eq : (box12112_24_gram218_right.bind (run row12112Orientation.signs 32 0x81966194917474b29172b4327432743142314310429692869265867343b264514251405154ba9586b432713243104251405154bab563b26381635163b37250628652763265326132)) = box12112_24_gram220_run0 := by decide +kernel

private def box12112_24_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram220_run0.bind (run row12112Orientation.signs 4 0x81966194917474b2))).map Grid.toRows)
private def box12112_24_gram220_run32 : Option (Grid 12) := box12112_24_gram220_run32Rows.map Grid.ofRows
private theorem box12112_24_gram220_run32_eq : (box12112_24_gram220_run0.bind (run row12112Orientation.signs 4 0x81966194917474b2)) = box12112_24_gram220_run32 := by decide +kernel

private theorem box12112_24_gram220_run : box12112_24_gram218_right.bind (run row12112Orientation.signs 36 0x81966194917474b29172b4327432743142314310429692869265867343b264514251405154ba9586b432713243104251405154bab563b26381635163b37250628652763265326132) = box12112_24_gram220_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x81966194917474b29172b4327432743142314310429692869265867343b264514251405154ba9586b432713243104251405154bab563b26381635163b37250628652763265326132 box12112_24_gram220_run0_eq (box12112_24_gram220_run32_eq)

def box12112_24_gram220 : Tree 12 := .close 36 0x81966194917474b29172b4327432743142314310429692869265867343b264514251405154ba9586b432713243104251405154bab563b26381635163b37250628652763265326132
private theorem box12112_24_gram220_checked : box12112_24_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram220_run (by decide +kernel)

def box12112_24_gram218 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372728575324210728572837563b26353828632653251322130 3 6 (13352094086523) box12112_24_gram219 box12112_24_gram220
private theorem box12112_24_gram218_checked : box12112_24_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram218_run box12112_24_gram218_left_eq box12112_24_gram218_right_eq box12112_24_gram219_checked box12112_24_gram220_checked

private def box12112_24_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram217_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram221_run0 : Option (Grid 12) := box12112_24_gram221_run0Rows.map Grid.ofRows
private theorem box12112_24_gram221_run0_eq : (box12112_24_gram217_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram221_run0 := by decide +kernel

private theorem box12112_24_gram221_run : box12112_24_gram217_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram221_run0 :=
  box12112_24_gram221_run0_eq

def box12112_24_gram221 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram221_checked : box12112_24_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram217_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram221_run (by decide +kernel)

def box12112_24_gram217 : Tree 12 := .split 1 0x5082 2 3 (37027059895470) box12112_24_gram218 box12112_24_gram221
private theorem box12112_24_gram217_checked : box12112_24_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram215_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram217_run box12112_24_gram217_left_eq box12112_24_gram217_right_eq box12112_24_gram218_checked box12112_24_gram221_checked

def box12112_24_gram215 : Tree 12 := .split 1 0x7683 2 8 (-174315018758165) box12112_24_gram216 box12112_24_gram217
private theorem box12112_24_gram215_checked : box12112_24_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram207_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram215_run box12112_24_gram215_left_eq box12112_24_gram215_right_eq box12112_24_gram216_checked box12112_24_gram217_checked

def box12112_24_gram207 : Tree 12 := .split 0 0x0 3 6 (7441374756564) box12112_24_gram208 box12112_24_gram215
private theorem box12112_24_gram207_checked : box12112_24_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram206_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram207_run box12112_24_gram207_left_eq box12112_24_gram207_right_eq box12112_24_gram208_checked box12112_24_gram215_checked

private def box12112_24_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram206_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram222_run0 : Option (Grid 12) := box12112_24_gram222_run0Rows.map Grid.ofRows
private theorem box12112_24_gram222_run0_eq : (box12112_24_gram206_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram222_run0 := by decide +kernel

private theorem box12112_24_gram222_run : box12112_24_gram206_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram222_run0 :=
  box12112_24_gram222_run0_eq

def box12112_24_gram222 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram222_checked : box12112_24_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram206_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram222_run (by decide +kernel)

def box12112_24_gram206 : Tree 12 := .split 0 0x0 2 3 (47465958306483) box12112_24_gram207 box12112_24_gram222
private theorem box12112_24_gram206_checked : box12112_24_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram204_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram206_run box12112_24_gram206_left_eq box12112_24_gram206_right_eq box12112_24_gram207_checked box12112_24_gram222_checked

def box12112_24_gram204 : Tree 12 := .split 0 0x0 2 8 (-185678623163834) box12112_24_gram205 box12112_24_gram206
private theorem box12112_24_gram204_checked : box12112_24_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram180_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram204_run box12112_24_gram204_left_eq box12112_24_gram204_right_eq box12112_24_gram205_checked box12112_24_gram206_checked

def box12112_24_gram180 : Tree 12 := .split 0 0x0 3 6 (-4380063903354) box12112_24_gram181 box12112_24_gram204
theorem box12112_24_gram180_checked : box12112_24_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram179_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram180_run box12112_24_gram180_left_eq box12112_24_gram180_right_eq box12112_24_gram181_checked box12112_24_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
