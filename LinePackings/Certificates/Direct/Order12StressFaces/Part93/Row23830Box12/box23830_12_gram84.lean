module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.Bounds

/-! # Gram checks for row 23830 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_12_gram84_run : box23830_12_gram83_left.bind (run row23830Orientation.signs 0 0x0) = box23830_12_gram83_left :=
  run_from_zero row23830Orientation.signs 0 box23830_12_gram83_left

private def box23830_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram83_left 0 0 0 5 (187108982191953) false).map Grid.toRows)
private def box23830_12_gram84_left : Option (Grid 12) := box23830_12_gram84_leftRows.map Grid.ofRows
private theorem box23830_12_gram84_left_eq : splitChild? row23830Orientation.signs box23830_12_gram83_left 0 0 0 5 (187108982191953) false = box23830_12_gram84_left := by decide +kernel

private def box23830_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram83_left 0 0 0 5 (187108982191953) true).map Grid.toRows)
private def box23830_12_gram84_right : Option (Grid 12) := box23830_12_gram84_rightRows.map Grid.ofRows
private theorem box23830_12_gram84_right_eq : splitChild? row23830Orientation.signs box23830_12_gram83_left 0 0 0 5 (187108982191953) true = box23830_12_gram84_right := by decide +kernel

private def box23830_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram84_left.bind (run row23830Orientation.signs 1 0x7385))).map Grid.toRows)
private def box23830_12_gram85_run0 : Option (Grid 12) := box23830_12_gram85_run0Rows.map Grid.ofRows
private theorem box23830_12_gram85_run0_eq : (box23830_12_gram84_left.bind (run row23830Orientation.signs 1 0x7385)) = box23830_12_gram85_run0 := by decide +kernel

private theorem box23830_12_gram85_run : box23830_12_gram84_left.bind (run row23830Orientation.signs 1 0x7385) = box23830_12_gram85_run0 :=
  box23830_12_gram85_run0_eq

private def box23830_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram85_run0 0 0 1 11 (124610337458451) false).map Grid.toRows)
private def box23830_12_gram85_left : Option (Grid 12) := box23830_12_gram85_leftRows.map Grid.ofRows
private theorem box23830_12_gram85_left_eq : splitChild? row23830Orientation.signs box23830_12_gram85_run0 0 0 1 11 (124610337458451) false = box23830_12_gram85_left := by decide +kernel

private def box23830_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram85_run0 0 0 1 11 (124610337458451) true).map Grid.toRows)
private def box23830_12_gram85_right : Option (Grid 12) := box23830_12_gram85_rightRows.map Grid.ofRows
private theorem box23830_12_gram85_right_eq : splitChild? row23830Orientation.signs box23830_12_gram85_run0 0 0 1 11 (124610337458451) true = box23830_12_gram85_right := by decide +kernel

private def box23830_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram85_left.bind (run row23830Orientation.signs 5 0xa39443514251405154b1))).map Grid.toRows)
private def box23830_12_gram86_run0 : Option (Grid 12) := box23830_12_gram86_run0Rows.map Grid.ofRows
private theorem box23830_12_gram86_run0_eq : (box23830_12_gram85_left.bind (run row23830Orientation.signs 5 0xa39443514251405154b1)) = box23830_12_gram86_run0 := by decide +kernel

private theorem box23830_12_gram86_run : box23830_12_gram85_left.bind (run row23830Orientation.signs 5 0xa39443514251405154b1) = box23830_12_gram86_run0 :=
  box23830_12_gram86_run0_eq

private def box23830_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram86_run0 0 0 0 5 (176368198323610) false).map Grid.toRows)
private def box23830_12_gram86_left : Option (Grid 12) := box23830_12_gram86_leftRows.map Grid.ofRows
private theorem box23830_12_gram86_left_eq : splitChild? row23830Orientation.signs box23830_12_gram86_run0 0 0 0 5 (176368198323610) false = box23830_12_gram86_left := by decide +kernel

private def box23830_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram86_run0 0 0 0 5 (176368198323610) true).map Grid.toRows)
private def box23830_12_gram86_right : Option (Grid 12) := box23830_12_gram86_rightRows.map Grid.ofRows
private theorem box23830_12_gram86_right_eq : splitChild? row23830Orientation.signs box23830_12_gram86_run0 0 0 0 5 (176368198323610) true = box23830_12_gram86_right := by decide +kernel

private def box23830_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram86_left.bind (run row23830Orientation.signs 32 0x60a4a043a372a072a34243216490321094a642a6a396a2967053a24363b2b2514251a940924021303210a072a243a372425194b064b0b690213032107385a394a243a3727032b3514351b05140514250325021505310))).map Grid.toRows)
private def box23830_12_gram87_run0 : Option (Grid 12) := box23830_12_gram87_run0Rows.map Grid.ofRows
private theorem box23830_12_gram87_run0_eq : (box23830_12_gram86_left.bind (run row23830Orientation.signs 32 0x60a4a043a372a072a34243216490321094a642a6a396a2967053a24363b2b2514251a940924021303210a072a243a372425194b064b0b690213032107385a394a243a3727032b3514351b05140514250325021505310)) = box23830_12_gram87_run0 := by decide +kernel

private def box23830_12_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram87_run0.bind (run row23830Orientation.signs 11 0x60a4a043a372a072a34243216490321094a642a6a396))).map Grid.toRows)
private def box23830_12_gram87_run32 : Option (Grid 12) := box23830_12_gram87_run32Rows.map Grid.ofRows
private theorem box23830_12_gram87_run32_eq : (box23830_12_gram87_run0.bind (run row23830Orientation.signs 11 0x60a4a043a372a072a34243216490321094a642a6a396)) = box23830_12_gram87_run32 := by decide +kernel

private theorem box23830_12_gram87_run : box23830_12_gram86_left.bind (run row23830Orientation.signs 43 0x60a4a043a372a072a34243216490321094a642a6a396a2967053a24363b2b2514251a940924021303210a072a243a372425194b064b0b690213032107385a394a243a3727032b3514351b05140514250325021505310) = box23830_12_gram87_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0x60a4a043a372a072a34243216490321094a642a6a396a2967053a24363b2b2514251a940924021303210a072a243a372425194b064b0b690213032107385a394a243a3727032b3514351b05140514250325021505310 box23830_12_gram87_run0_eq (box23830_12_gram87_run32_eq)

def box23830_12_gram87 : Tree 12 := .close 43 0x60a4a043a372a072a34243216490321094a642a6a396a2967053a24363b2b2514251a940924021303210a072a243a372425194b064b0b690213032107385a394a243a3727032b3514351b05140514250325021505310
private theorem box23830_12_gram87_checked : box23830_12_gram87.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram86_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram87_run (by decide +kernel)

private def box23830_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram86_right.bind (run row23830Orientation.signs 19 0xa372a072a243a3724253a243a372703232107385a3944253a243a37243514250325021505310))).map Grid.toRows)
private def box23830_12_gram88_run0 : Option (Grid 12) := box23830_12_gram88_run0Rows.map Grid.ofRows
private theorem box23830_12_gram88_run0_eq : (box23830_12_gram86_right.bind (run row23830Orientation.signs 19 0xa372a072a243a3724253a243a372703232107385a3944253a243a37243514250325021505310)) = box23830_12_gram88_run0 := by decide +kernel

private theorem box23830_12_gram88_run : box23830_12_gram86_right.bind (run row23830Orientation.signs 19 0xa372a072a243a3724253a243a372703232107385a3944253a243a37243514250325021505310) = box23830_12_gram88_run0 :=
  box23830_12_gram88_run0_eq

private def box23830_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram88_run0 0 0 1 11 (119164661015451) false).map Grid.toRows)
private def box23830_12_gram88_left : Option (Grid 12) := box23830_12_gram88_leftRows.map Grid.ofRows
private theorem box23830_12_gram88_left_eq : splitChild? row23830Orientation.signs box23830_12_gram88_run0 0 0 1 11 (119164661015451) false = box23830_12_gram88_left := by decide +kernel

private def box23830_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram88_run0 0 0 1 11 (119164661015451) true).map Grid.toRows)
private def box23830_12_gram88_right : Option (Grid 12) := box23830_12_gram88_rightRows.map Grid.ofRows
private theorem box23830_12_gram88_right_eq : splitChild? row23830Orientation.signs box23830_12_gram88_run0 0 0 1 11 (119164661015451) true = box23830_12_gram88_right := by decide +kernel

private def box23830_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram88_left.bind (run row23830Orientation.signs 12 0x94a6a940a07294b0a2434351405164b0b690425054b1b051))).map Grid.toRows)
private def box23830_12_gram89_run0 : Option (Grid 12) := box23830_12_gram89_run0Rows.map Grid.ofRows
private theorem box23830_12_gram89_run0_eq : (box23830_12_gram88_left.bind (run row23830Orientation.signs 12 0x94a6a940a07294b0a2434351405164b0b690425054b1b051)) = box23830_12_gram89_run0 := by decide +kernel

private theorem box23830_12_gram89_run : box23830_12_gram88_left.bind (run row23830Orientation.signs 12 0x94a6a940a07294b0a2434351405164b0b690425054b1b051) = box23830_12_gram89_run0 :=
  box23830_12_gram89_run0_eq

def box23830_12_gram89 : Tree 12 := .close 12 0x94a6a940a07294b0a2434351405164b0b690425054b1b051
private theorem box23830_12_gram89_checked : box23830_12_gram89.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram89_run (by decide +kernel)

private def box23830_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram88_right.bind (run row23830Orientation.signs 31 0x60a4a043a372a072a342a0b1a3b0ba4042a6a296a1b4a243a372a07264b0b6904250ba40a94092404253a24390434351405194b04250b310425354b1b051))).map Grid.toRows)
private def box23830_12_gram90_run0 : Option (Grid 12) := box23830_12_gram90_run0Rows.map Grid.ofRows
private theorem box23830_12_gram90_run0_eq : (box23830_12_gram88_right.bind (run row23830Orientation.signs 31 0x60a4a043a372a072a342a0b1a3b0ba4042a6a296a1b4a243a372a07264b0b6904250ba40a94092404253a24390434351405194b04250b310425354b1b051)) = box23830_12_gram90_run0 := by decide +kernel

private theorem box23830_12_gram90_run : box23830_12_gram88_right.bind (run row23830Orientation.signs 31 0x60a4a043a372a072a342a0b1a3b0ba4042a6a296a1b4a243a372a07264b0b6904250ba40a94092404253a24390434351405194b04250b310425354b1b051) = box23830_12_gram90_run0 :=
  box23830_12_gram90_run0_eq

def box23830_12_gram90 : Tree 12 := .close 31 0x60a4a043a372a072a342a0b1a3b0ba4042a6a296a1b4a243a372a07264b0b6904250ba40a94092404253a24390434351405194b04250b310425354b1b051
private theorem box23830_12_gram90_checked : box23830_12_gram90.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram90_run (by decide +kernel)

def box23830_12_gram88 : Tree 12 := .split 19 0xa372a072a243a3724253a243a372703232107385a3944253a243a37243514250325021505310 1 11 (119164661015451) box23830_12_gram89 box23830_12_gram90
private theorem box23830_12_gram88_checked : box23830_12_gram88.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram86_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram88_run box23830_12_gram88_left_eq box23830_12_gram88_right_eq box23830_12_gram89_checked box23830_12_gram90_checked

def box23830_12_gram86 : Tree 12 := .split 5 0xa39443514251405154b1 0 5 (176368198323610) box23830_12_gram87 box23830_12_gram88
private theorem box23830_12_gram86_checked : box23830_12_gram86.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram85_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram86_run box23830_12_gram86_left_eq box23830_12_gram86_right_eq box23830_12_gram87_checked box23830_12_gram88_checked

private def box23830_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram85_right.bind (run row23830Orientation.signs 5 0xa39443514251405154b1))).map Grid.toRows)
private def box23830_12_gram91_run0 : Option (Grid 12) := box23830_12_gram91_run0Rows.map Grid.ofRows
private theorem box23830_12_gram91_run0_eq : (box23830_12_gram85_right.bind (run row23830Orientation.signs 5 0xa39443514251405154b1)) = box23830_12_gram91_run0 := by decide +kernel

private theorem box23830_12_gram91_run : box23830_12_gram85_right.bind (run row23830Orientation.signs 5 0xa39443514251405154b1) = box23830_12_gram91_run0 :=
  box23830_12_gram91_run0_eq

private def box23830_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram91_run0 0 0 0 5 (176368198323610) false).map Grid.toRows)
private def box23830_12_gram91_left : Option (Grid 12) := box23830_12_gram91_leftRows.map Grid.ofRows
private theorem box23830_12_gram91_left_eq : splitChild? row23830Orientation.signs box23830_12_gram91_run0 0 0 0 5 (176368198323610) false = box23830_12_gram91_left := by decide +kernel

private def box23830_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram91_run0 0 0 0 5 (176368198323610) true).map Grid.toRows)
private def box23830_12_gram91_right : Option (Grid 12) := box23830_12_gram91_rightRows.map Grid.ofRows
private theorem box23830_12_gram91_right_eq : splitChild? row23830Orientation.signs box23830_12_gram91_run0 0 0 0 5 (176368198323610) true = box23830_12_gram91_right := by decide +kernel

private def box23830_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram91_left.bind (run row23830Orientation.signs 32 0x60a4a072a2b1a091a961b25164b0b690ba4021303210a16461b260b2a172a0727132b25164b061b0b6906490213071203210a24360b2a372b251b690439042502130321091b57385a394a243a372703290b14351b051405142503250215095405310))).map Grid.toRows)
private def box23830_12_gram92_run0 : Option (Grid 12) := box23830_12_gram92_run0Rows.map Grid.ofRows
private theorem box23830_12_gram92_run0_eq : (box23830_12_gram91_left.bind (run row23830Orientation.signs 32 0x60a4a072a2b1a091a961b25164b0b690ba4021303210a16461b260b2a172a0727132b25164b061b0b6906490213071203210a24360b2a372b251b690439042502130321091b57385a394a243a372703290b14351b051405142503250215095405310)) = box23830_12_gram92_run0 := by decide +kernel

private def box23830_12_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram92_run0.bind (run row23830Orientation.signs 17 0x60a4a072a2b1a091a961b25164b0b690ba4021303210a16461b260b2a172a0727132))).map Grid.toRows)
private def box23830_12_gram92_run32 : Option (Grid 12) := box23830_12_gram92_run32Rows.map Grid.ofRows
private theorem box23830_12_gram92_run32_eq : (box23830_12_gram92_run0.bind (run row23830Orientation.signs 17 0x60a4a072a2b1a091a961b25164b0b690ba4021303210a16461b260b2a172a0727132)) = box23830_12_gram92_run32 := by decide +kernel

private theorem box23830_12_gram92_run : box23830_12_gram91_left.bind (run row23830Orientation.signs 49 0x60a4a072a2b1a091a961b25164b0b690ba4021303210a16461b260b2a172a0727132b25164b061b0b6906490213071203210a24360b2a372b251b690439042502130321091b57385a394a243a372703290b14351b051405142503250215095405310) = box23830_12_gram92_run32 :=
  run_from_eq row23830Orientation.signs 32 17 0x60a4a072a2b1a091a961b25164b0b690ba4021303210a16461b260b2a172a0727132b25164b061b0b6906490213071203210a24360b2a372b251b690439042502130321091b57385a394a243a372703290b14351b051405142503250215095405310 box23830_12_gram92_run0_eq (box23830_12_gram92_run32_eq)

def box23830_12_gram92 : Tree 12 := .close 49 0x60a4a072a2b1a091a961b25164b0b690ba4021303210a16461b260b2a172a0727132b25164b061b0b6906490213071203210a24360b2a372b251b690439042502130321091b57385a394a243a372703290b14351b051405142503250215095405310
private theorem box23830_12_gram92_checked : box23830_12_gram92.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram91_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram92_run (by decide +kernel)

private def box23830_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram91_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a043a072a342a0b1a3b06490ba40a94094a6a296a1b4a243a372a072ba40a94042a6a29692838253a243a372a072a9403210a243a372a07242537053a243a372703294b064b0b6904250213032107385a3944253a2439043a372b3514351b05140514250325021505310))).map Grid.toRows)
private def box23830_12_gram93_run0 : Option (Grid 12) := box23830_12_gram93_run0Rows.map Grid.ofRows
private theorem box23830_12_gram93_run0_eq : (box23830_12_gram91_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a043a072a342a0b1a3b06490ba40a94094a6a296a1b4a243a372a072ba40a94042a6a29692838253a243a372a072a9403210a243a372a07242537053a243a372703294b064b0b6904250213032107385a3944253a2439043a372b3514351b05140514250325021505310)) = box23830_12_gram93_run0 := by decide +kernel

private def box23830_12_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram93_run0.bind (run row23830Orientation.signs 24 0x40a6a09660a4a043a072a342a0b1a3b06490ba40a94094a6a296a1b4a243a372a072ba40a94042a6a29692838253a243))).map Grid.toRows)
private def box23830_12_gram93_run32 : Option (Grid 12) := box23830_12_gram93_run32Rows.map Grid.ofRows
private theorem box23830_12_gram93_run32_eq : (box23830_12_gram93_run0.bind (run row23830Orientation.signs 24 0x40a6a09660a4a043a072a342a0b1a3b06490ba40a94094a6a296a1b4a243a372a072ba40a94042a6a29692838253a243)) = box23830_12_gram93_run32 := by decide +kernel

private theorem box23830_12_gram93_run : box23830_12_gram91_right.bind (run row23830Orientation.signs 56 0x40a6a09660a4a043a072a342a0b1a3b06490ba40a94094a6a296a1b4a243a372a072ba40a94042a6a29692838253a243a372a072a9403210a243a372a07242537053a243a372703294b064b0b6904250213032107385a3944253a2439043a372b3514351b05140514250325021505310) = box23830_12_gram93_run32 :=
  run_from_eq row23830Orientation.signs 32 24 0x40a6a09660a4a043a072a342a0b1a3b06490ba40a94094a6a296a1b4a243a372a072ba40a94042a6a29692838253a243a372a072a9403210a243a372a07242537053a243a372703294b064b0b6904250213032107385a3944253a2439043a372b3514351b05140514250325021505310 box23830_12_gram93_run0_eq (box23830_12_gram93_run32_eq)

def box23830_12_gram93 : Tree 12 := .close 56 0x40a6a09660a4a043a072a342a0b1a3b06490ba40a94094a6a296a1b4a243a372a072ba40a94042a6a29692838253a243a372a072a9403210a243a372a07242537053a243a372703294b064b0b6904250213032107385a3944253a2439043a372b3514351b05140514250325021505310
private theorem box23830_12_gram93_checked : box23830_12_gram93.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram91_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram93_run (by decide +kernel)

def box23830_12_gram91 : Tree 12 := .split 5 0xa39443514251405154b1 0 5 (176368198323610) box23830_12_gram92 box23830_12_gram93
private theorem box23830_12_gram91_checked : box23830_12_gram91.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram85_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram91_run box23830_12_gram91_left_eq box23830_12_gram91_right_eq box23830_12_gram92_checked box23830_12_gram93_checked

def box23830_12_gram85 : Tree 12 := .split 1 0x7385 1 11 (124610337458451) box23830_12_gram86 box23830_12_gram91
private theorem box23830_12_gram85_checked : box23830_12_gram85.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram84_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram85_run box23830_12_gram85_left_eq box23830_12_gram85_right_eq box23830_12_gram86_checked box23830_12_gram91_checked

private theorem box23830_12_gram94_run : box23830_12_gram84_right.bind (run row23830Orientation.signs 0 0x0) = box23830_12_gram84_right :=
  run_from_zero row23830Orientation.signs 0 box23830_12_gram84_right

private def box23830_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram84_right 0 0 1 11 (124610337458451) false).map Grid.toRows)
private def box23830_12_gram94_left : Option (Grid 12) := box23830_12_gram94_leftRows.map Grid.ofRows
private theorem box23830_12_gram94_left_eq : splitChild? row23830Orientation.signs box23830_12_gram84_right 0 0 1 11 (124610337458451) false = box23830_12_gram94_left := by decide +kernel

private def box23830_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram84_right 0 0 1 11 (124610337458451) true).map Grid.toRows)
private def box23830_12_gram94_right : Option (Grid 12) := box23830_12_gram94_rightRows.map Grid.ofRows
private theorem box23830_12_gram94_right_eq : splitChild? row23830Orientation.signs box23830_12_gram84_right 0 0 1 11 (124610337458451) true = box23830_12_gram94_right := by decide +kernel

private def box23830_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram94_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_12_gram95_run0 : Option (Grid 12) := box23830_12_gram95_run0Rows.map Grid.ofRows
private theorem box23830_12_gram95_run0_eq : (box23830_12_gram94_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_12_gram95_run0 := by decide +kernel

private theorem box23830_12_gram95_run : box23830_12_gram94_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_12_gram95_run0 :=
  box23830_12_gram95_run0_eq

private def box23830_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram95_run0 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box23830_12_gram95_left : Option (Grid 12) := box23830_12_gram95_leftRows.map Grid.ofRows
private theorem box23830_12_gram95_left_eq : splitChild? row23830Orientation.signs box23830_12_gram95_run0 0 0 0 5 (197849766060296) false = box23830_12_gram95_left := by decide +kernel

private def box23830_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram95_run0 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box23830_12_gram95_right : Option (Grid 12) := box23830_12_gram95_rightRows.map Grid.ofRows
private theorem box23830_12_gram95_right_eq : splitChild? row23830Orientation.signs box23830_12_gram95_run0 0 0 0 5 (197849766060296) true = box23830_12_gram95_right := by decide +kernel

private def box23830_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram95_left.bind (run row23830Orientation.signs 16 0xa372a243a3724253a243a372703232107385a394908342538053435121505310))).map Grid.toRows)
private def box23830_12_gram96_run0 : Option (Grid 12) := box23830_12_gram96_run0Rows.map Grid.ofRows
private theorem box23830_12_gram96_run0_eq : (box23830_12_gram95_left.bind (run row23830Orientation.signs 16 0xa372a243a3724253a243a372703232107385a394908342538053435121505310)) = box23830_12_gram96_run0 := by decide +kernel

private theorem box23830_12_gram96_run : box23830_12_gram95_left.bind (run row23830Orientation.signs 16 0xa372a243a3724253a243a372703232107385a394908342538053435121505310) = box23830_12_gram96_run0 :=
  box23830_12_gram96_run0_eq

private def box23830_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram96_run0 0 0 1 11 (119164661015451) false).map Grid.toRows)
private def box23830_12_gram96_left : Option (Grid 12) := box23830_12_gram96_leftRows.map Grid.ofRows
private theorem box23830_12_gram96_left_eq : splitChild? row23830Orientation.signs box23830_12_gram96_run0 0 0 1 11 (119164661015451) false = box23830_12_gram96_left := by decide +kernel

private def box23830_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram96_run0 0 0 1 11 (119164661015451) true).map Grid.toRows)
private def box23830_12_gram96_right : Option (Grid 12) := box23830_12_gram96_rightRows.map Grid.ofRows
private theorem box23830_12_gram96_right_eq : splitChild? row23830Orientation.signs box23830_12_gram96_run0 0 0 1 11 (119164661015451) true = box23830_12_gram96_right := by decide +kernel

private def box23830_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram96_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a964a07264a0a940a296a243a072a0b1ba40a940a296a1b4a072703264b0b690ba40a940924032404253a243a372a07294b0a24343514051425354b1b051))).map Grid.toRows)
private def box23830_12_gram97_run0 : Option (Grid 12) := box23830_12_gram97_run0Rows.map Grid.ofRows
private theorem box23830_12_gram97_run0_eq : (box23830_12_gram96_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a964a07264a0a940a296a243a072a0b1ba40a940a296a1b4a072703264b0b690ba40a940924032404253a243a372a07294b0a24343514051425354b1b051)) = box23830_12_gram97_run0 := by decide +kernel

private def box23830_12_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram97_run0.bind (run row23830Orientation.signs 3 0x40a6a09660a4))).map Grid.toRows)
private def box23830_12_gram97_run32 : Option (Grid 12) := box23830_12_gram97_run32Rows.map Grid.ofRows
private theorem box23830_12_gram97_run32_eq : (box23830_12_gram97_run0.bind (run row23830Orientation.signs 3 0x40a6a09660a4)) = box23830_12_gram97_run32 := by decide +kernel

private theorem box23830_12_gram97_run : box23830_12_gram96_left.bind (run row23830Orientation.signs 35 0x40a6a09660a4a094a964a07264a0a940a296a243a072a0b1ba40a940a296a1b4a072703264b0b690ba40a940924032404253a243a372a07294b0a24343514051425354b1b051) = box23830_12_gram97_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x40a6a09660a4a094a964a07264a0a940a296a243a072a0b1ba40a940a296a1b4a072703264b0b690ba40a940924032404253a243a372a07294b0a24343514051425354b1b051 box23830_12_gram97_run0_eq (box23830_12_gram97_run32_eq)

def box23830_12_gram97 : Tree 12 := .close 35 0x40a6a09660a4a094a964a07264a0a940a296a243a072a0b1ba40a940a296a1b4a072703264b0b690ba40a940924032404253a243a372a07294b0a24343514051425354b1b051
private theorem box23830_12_gram97_checked : box23830_12_gram97.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram96_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram97_run (by decide +kernel)

private def box23830_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram96_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a043a372a072a962a342a3b06490ba40a940324094a642a6a296a072a9409240a243a372a07294b064b0b6904253a243904343514051425354b1b351b051))).map Grid.toRows)
private def box23830_12_gram98_run0 : Option (Grid 12) := box23830_12_gram98_run0Rows.map Grid.ofRows
private theorem box23830_12_gram98_run0_eq : (box23830_12_gram96_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a043a372a072a962a342a3b06490ba40a940324094a642a6a296a072a9409240a243a372a07294b064b0b6904253a243904343514051425354b1b351b051)) = box23830_12_gram98_run0 := by decide +kernel

private def box23830_12_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram98_run0.bind (run row23830Orientation.signs 2 0x40a6a096))).map Grid.toRows)
private def box23830_12_gram98_run32 : Option (Grid 12) := box23830_12_gram98_run32Rows.map Grid.ofRows
private theorem box23830_12_gram98_run32_eq : (box23830_12_gram98_run0.bind (run row23830Orientation.signs 2 0x40a6a096)) = box23830_12_gram98_run32 := by decide +kernel

private theorem box23830_12_gram98_run : box23830_12_gram96_right.bind (run row23830Orientation.signs 34 0x40a6a09660a4a043a372a072a962a342a3b06490ba40a940324094a642a6a296a072a9409240a243a372a07294b064b0b6904253a243904343514051425354b1b351b051) = box23830_12_gram98_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x40a6a09660a4a043a372a072a962a342a3b06490ba40a940324094a642a6a296a072a9409240a243a372a07294b064b0b6904253a243904343514051425354b1b351b051 box23830_12_gram98_run0_eq (box23830_12_gram98_run32_eq)

def box23830_12_gram98 : Tree 12 := .close 34 0x40a6a09660a4a043a372a072a962a342a3b06490ba40a940324094a642a6a296a072a9409240a243a372a07294b064b0b6904253a243904343514051425354b1b351b051
private theorem box23830_12_gram98_checked : box23830_12_gram98.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram96_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram98_run (by decide +kernel)

def box23830_12_gram96 : Tree 12 := .split 16 0xa372a243a3724253a243a372703232107385a394908342538053435121505310 1 11 (119164661015451) box23830_12_gram97 box23830_12_gram98
private theorem box23830_12_gram96_checked : box23830_12_gram96.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram95_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram96_run box23830_12_gram96_left_eq box23830_12_gram96_right_eq box23830_12_gram97_checked box23830_12_gram98_checked

private def box23830_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram95_right.bind (run row23830Orientation.signs 27 0xa072a243a372a243a3727032425332102153a243a3723210ba94a3944253215394b032107385215380534351b0514051325021505310))).map Grid.toRows)
private def box23830_12_gram99_run0 : Option (Grid 12) := box23830_12_gram99_run0Rows.map Grid.ofRows
private theorem box23830_12_gram99_run0_eq : (box23830_12_gram95_right.bind (run row23830Orientation.signs 27 0xa072a243a372a243a3727032425332102153a243a3723210ba94a3944253215394b032107385215380534351b0514051325021505310)) = box23830_12_gram99_run0 := by decide +kernel

private theorem box23830_12_gram99_run : box23830_12_gram95_right.bind (run row23830Orientation.signs 27 0xa072a243a372a243a3727032425332102153a243a3723210ba94a3944253215394b032107385215380534351b0514051325021505310) = box23830_12_gram99_run0 :=
  box23830_12_gram99_run0_eq

private def box23830_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram99_run0 0 0 1 11 (119164661015451) false).map Grid.toRows)
private def box23830_12_gram99_left : Option (Grid 12) := box23830_12_gram99_leftRows.map Grid.ofRows
private theorem box23830_12_gram99_left_eq : splitChild? row23830Orientation.signs box23830_12_gram99_run0 0 0 1 11 (119164661015451) false = box23830_12_gram99_left := by decide +kernel

private def box23830_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram99_run0 0 0 1 11 (119164661015451) true).map Grid.toRows)
private def box23830_12_gram99_right : Option (Grid 12) := box23830_12_gram99_rightRows.map Grid.ofRows
private theorem box23830_12_gram99_right_eq : splitChild? row23830Orientation.signs box23830_12_gram99_run0 0 0 1 11 (119164661015451) true = box23830_12_gram99_right := by decide +kernel

private def box23830_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram99_left.bind (run row23830Orientation.signs 32 0xa064a043a342604264a06490324094a642a6a296a072a0b1ba40a940a296a1b4a072ba40a94092404253a243a372a07294b064b0b690324090834253a2434351405180b3425354b1b351b051))).map Grid.toRows)
private def box23830_12_gram100_run0 : Option (Grid 12) := box23830_12_gram100_run0Rows.map Grid.ofRows
private theorem box23830_12_gram100_run0_eq : (box23830_12_gram99_left.bind (run row23830Orientation.signs 32 0xa064a043a342604264a06490324094a642a6a296a072a0b1ba40a940a296a1b4a072ba40a94092404253a243a372a07294b064b0b690324090834253a2434351405180b3425354b1b351b051)) = box23830_12_gram100_run0 := by decide +kernel

private def box23830_12_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram100_run0.bind (run row23830Orientation.signs 6 0xa064a043a342604264a06490))).map Grid.toRows)
private def box23830_12_gram100_run32 : Option (Grid 12) := box23830_12_gram100_run32Rows.map Grid.ofRows
private theorem box23830_12_gram100_run32_eq : (box23830_12_gram100_run0.bind (run row23830Orientation.signs 6 0xa064a043a342604264a06490)) = box23830_12_gram100_run32 := by decide +kernel

private theorem box23830_12_gram100_run : box23830_12_gram99_left.bind (run row23830Orientation.signs 38 0xa064a043a342604264a06490324094a642a6a296a072a0b1ba40a940a296a1b4a072ba40a94092404253a243a372a07294b064b0b690324090834253a2434351405180b3425354b1b351b051) = box23830_12_gram100_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0xa064a043a342604264a06490324094a642a6a296a072a0b1ba40a940a296a1b4a072ba40a94092404253a243a372a07294b064b0b690324090834253a2434351405180b3425354b1b351b051 box23830_12_gram100_run0_eq (box23830_12_gram100_run32_eq)

def box23830_12_gram100 : Tree 12 := .close 38 0xa064a043a342604264a06490324094a642a6a296a072a0b1ba40a940a296a1b4a072ba40a94092404253a243a372a07294b064b0b690324090834253a2434351405180b3425354b1b351b051
private theorem box23830_12_gram100_checked : box23830_12_gram100.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram99_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram100_run (by decide +kernel)

private def box23830_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram99_right.bind (run row23830Orientation.signs 32 0xa964a943a372a342a3b064a06490324094a642a6a2964253a072a0b164b0b6906490ba40a9409240a1b4a24360b2a372a072703294b0b690ba40324090834253a24390434351405180b3b253425354b1b351b251b051))).map Grid.toRows)
private def box23830_12_gram101_run0 : Option (Grid 12) := box23830_12_gram101_run0Rows.map Grid.ofRows
private theorem box23830_12_gram101_run0_eq : (box23830_12_gram99_right.bind (run row23830Orientation.signs 32 0xa964a943a372a342a3b064a06490324094a642a6a2964253a072a0b164b0b6906490ba40a9409240a1b4a24360b2a372a072703294b0b690ba40324090834253a24390434351405180b3b253425354b1b351b251b051)) = box23830_12_gram101_run0 := by decide +kernel

private def box23830_12_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram101_run0.bind (run row23830Orientation.signs 11 0xa964a943a372a342a3b064a06490324094a642a6a296))).map Grid.toRows)
private def box23830_12_gram101_run32 : Option (Grid 12) := box23830_12_gram101_run32Rows.map Grid.ofRows
private theorem box23830_12_gram101_run32_eq : (box23830_12_gram101_run0.bind (run row23830Orientation.signs 11 0xa964a943a372a342a3b064a06490324094a642a6a296)) = box23830_12_gram101_run32 := by decide +kernel

private theorem box23830_12_gram101_run : box23830_12_gram99_right.bind (run row23830Orientation.signs 43 0xa964a943a372a342a3b064a06490324094a642a6a2964253a072a0b164b0b6906490ba40a9409240a1b4a24360b2a372a072703294b0b690ba40324090834253a24390434351405180b3b253425354b1b351b251b051) = box23830_12_gram101_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0xa964a943a372a342a3b064a06490324094a642a6a2964253a072a0b164b0b6906490ba40a9409240a1b4a24360b2a372a072703294b0b690ba40324090834253a24390434351405180b3b253425354b1b351b251b051 box23830_12_gram101_run0_eq (box23830_12_gram101_run32_eq)

def box23830_12_gram101 : Tree 12 := .close 43 0xa964a943a372a342a3b064a06490324094a642a6a2964253a072a0b164b0b6906490ba40a9409240a1b4a24360b2a372a072703294b0b690ba40324090834253a24390434351405180b3b253425354b1b351b251b051
private theorem box23830_12_gram101_checked : box23830_12_gram101.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram99_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram101_run (by decide +kernel)

def box23830_12_gram99 : Tree 12 := .split 27 0xa072a243a372a243a3727032425332102153a243a3723210ba94a3944253215394b032107385215380534351b0514051325021505310 1 11 (119164661015451) box23830_12_gram100 box23830_12_gram101
private theorem box23830_12_gram99_checked : box23830_12_gram99.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram95_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram99_run box23830_12_gram99_left_eq box23830_12_gram99_right_eq box23830_12_gram100_checked box23830_12_gram101_checked

def box23830_12_gram95 : Tree 12 := .split 1 0x54b1 0 5 (197849766060296) box23830_12_gram96 box23830_12_gram99
private theorem box23830_12_gram95_checked : box23830_12_gram95.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram94_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram95_run box23830_12_gram95_left_eq box23830_12_gram95_right_eq box23830_12_gram96_checked box23830_12_gram99_checked

private def box23830_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram94_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_12_gram102_run0 : Option (Grid 12) := box23830_12_gram102_run0Rows.map Grid.ofRows
private theorem box23830_12_gram102_run0_eq : (box23830_12_gram94_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_12_gram102_run0 := by decide +kernel

private theorem box23830_12_gram102_run : box23830_12_gram94_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_12_gram102_run0 :=
  box23830_12_gram102_run0_eq

private def box23830_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram102_run0 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box23830_12_gram102_left : Option (Grid 12) := box23830_12_gram102_leftRows.map Grid.ofRows
private theorem box23830_12_gram102_left_eq : splitChild? row23830Orientation.signs box23830_12_gram102_run0 0 0 0 5 (197849766060296) false = box23830_12_gram102_left := by decide +kernel

private def box23830_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram102_run0 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box23830_12_gram102_right : Option (Grid 12) := box23830_12_gram102_rightRows.map Grid.ofRows
private theorem box23830_12_gram102_right_eq : splitChild? row23830Orientation.signs box23830_12_gram102_run0 0 0 0 5 (197849766060296) true = box23830_12_gram102_right := by decide +kernel

private def box23830_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram102_left.bind (run row23830Orientation.signs 19 0xa372a072a243a3724253a243a3727032425032107385a3949083425380534351405121505310))).map Grid.toRows)
private def box23830_12_gram103_run0 : Option (Grid 12) := box23830_12_gram103_run0Rows.map Grid.ofRows
private theorem box23830_12_gram103_run0_eq : (box23830_12_gram102_left.bind (run row23830Orientation.signs 19 0xa372a072a243a3724253a243a3727032425032107385a3949083425380534351405121505310)) = box23830_12_gram103_run0 := by decide +kernel

private theorem box23830_12_gram103_run : box23830_12_gram102_left.bind (run row23830Orientation.signs 19 0xa372a072a243a3724253a243a3727032425032107385a3949083425380534351405121505310) = box23830_12_gram103_run0 :=
  box23830_12_gram103_run0_eq

private def box23830_12_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram103_run0 0 0 1 11 (130056013901450) false).map Grid.toRows)
private def box23830_12_gram103_left : Option (Grid 12) := box23830_12_gram103_leftRows.map Grid.ofRows
private theorem box23830_12_gram103_left_eq : splitChild? row23830Orientation.signs box23830_12_gram103_run0 0 0 1 11 (130056013901450) false = box23830_12_gram103_left := by decide +kernel

private def box23830_12_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram103_run0 0 0 1 11 (130056013901450) true).map Grid.toRows)
private def box23830_12_gram103_right : Option (Grid 12) := box23830_12_gram103_rightRows.map Grid.ofRows
private theorem box23830_12_gram103_right_eq : splitChild? row23830Orientation.signs box23830_12_gram103_run0 0 0 1 11 (130056013901450) true = box23830_12_gram103_right := by decide +kernel

private def box23830_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram103_left.bind (run row23830Orientation.signs 31 0xa394a964a342a3b064a0649094a642a6a296a243a372a072a0b1ba40a9409240a1b4a243a07294b064b0b690ba404253a24343514051425354b1b351b051))).map Grid.toRows)
private def box23830_12_gram104_run0 : Option (Grid 12) := box23830_12_gram104_run0Rows.map Grid.ofRows
private theorem box23830_12_gram104_run0_eq : (box23830_12_gram103_left.bind (run row23830Orientation.signs 31 0xa394a964a342a3b064a0649094a642a6a296a243a372a072a0b1ba40a9409240a1b4a243a07294b064b0b690ba404253a24343514051425354b1b351b051)) = box23830_12_gram104_run0 := by decide +kernel

private theorem box23830_12_gram104_run : box23830_12_gram103_left.bind (run row23830Orientation.signs 31 0xa394a964a342a3b064a0649094a642a6a296a243a372a072a0b1ba40a9409240a1b4a243a07294b064b0b690ba404253a24343514051425354b1b351b051) = box23830_12_gram104_run0 :=
  box23830_12_gram104_run0_eq

def box23830_12_gram104 : Tree 12 := .close 31 0xa394a964a342a3b064a0649094a642a6a296a243a372a072a0b1ba40a9409240a1b4a243a07294b064b0b690ba404253a24343514051425354b1b351b051
private theorem box23830_12_gram104_checked : box23830_12_gram104.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram103_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram104_run (by decide +kernel)

private def box23830_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram103_right.bind (run row23830Orientation.signs 12 0x94a664b0b690a940a07294b0a24343514051425354b1b051))).map Grid.toRows)
private def box23830_12_gram105_run0 : Option (Grid 12) := box23830_12_gram105_run0Rows.map Grid.ofRows
private theorem box23830_12_gram105_run0_eq : (box23830_12_gram103_right.bind (run row23830Orientation.signs 12 0x94a664b0b690a940a07294b0a24343514051425354b1b051)) = box23830_12_gram105_run0 := by decide +kernel

private theorem box23830_12_gram105_run : box23830_12_gram103_right.bind (run row23830Orientation.signs 12 0x94a664b0b690a940a07294b0a24343514051425354b1b051) = box23830_12_gram105_run0 :=
  box23830_12_gram105_run0_eq

def box23830_12_gram105 : Tree 12 := .close 12 0x94a664b0b690a940a07294b0a24343514051425354b1b051
private theorem box23830_12_gram105_checked : box23830_12_gram105.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram103_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram105_run (by decide +kernel)

def box23830_12_gram103 : Tree 12 := .split 19 0xa372a072a243a3724253a243a3727032425032107385a3949083425380534351405121505310 1 11 (130056013901450) box23830_12_gram104 box23830_12_gram105
private theorem box23830_12_gram103_checked : box23830_12_gram103.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram102_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram103_run box23830_12_gram103_left_eq box23830_12_gram103_right_eq box23830_12_gram104_checked box23830_12_gram105_checked

private def box23830_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram102_right.bind (run row23830Orientation.signs 32 0xa194a940a072a243a3724253a243a372321042532153a243a37270323210a3944253215394b0321073859083b25321538053b3514351b251b0514051325021505310))).map Grid.toRows)
private def box23830_12_gram106_run0 : Option (Grid 12) := box23830_12_gram106_run0Rows.map Grid.ofRows
private theorem box23830_12_gram106_run0_eq : (box23830_12_gram102_right.bind (run row23830Orientation.signs 32 0xa194a940a072a243a3724253a243a372321042532153a243a37270323210a3944253215394b0321073859083b25321538053b3514351b251b0514051325021505310)) = box23830_12_gram106_run0 := by decide +kernel

private def box23830_12_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram106_run0.bind (run row23830Orientation.signs 1 0xa194))).map Grid.toRows)
private def box23830_12_gram106_run32 : Option (Grid 12) := box23830_12_gram106_run32Rows.map Grid.ofRows
private theorem box23830_12_gram106_run32_eq : (box23830_12_gram106_run0.bind (run row23830Orientation.signs 1 0xa194)) = box23830_12_gram106_run32 := by decide +kernel

private theorem box23830_12_gram106_run : box23830_12_gram102_right.bind (run row23830Orientation.signs 33 0xa194a940a072a243a3724253a243a372321042532153a243a37270323210a3944253215394b0321073859083b25321538053b3514351b251b0514051325021505310) = box23830_12_gram106_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0xa194a940a072a243a3724253a243a372321042532153a243a37270323210a3944253215394b0321073859083b25321538053b3514351b251b0514051325021505310 box23830_12_gram106_run0_eq (box23830_12_gram106_run32_eq)

private def box23830_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram106_run32 0 0 1 11 (130056013901450) false).map Grid.toRows)
private def box23830_12_gram106_left : Option (Grid 12) := box23830_12_gram106_leftRows.map Grid.ofRows
private theorem box23830_12_gram106_left_eq : splitChild? row23830Orientation.signs box23830_12_gram106_run32 0 0 1 11 (130056013901450) false = box23830_12_gram106_left := by decide +kernel

private def box23830_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram106_run32 0 0 1 11 (130056013901450) true).map Grid.toRows)
private def box23830_12_gram106_right : Option (Grid 12) := box23830_12_gram106_rightRows.map Grid.ofRows
private theorem box23830_12_gram106_right_eq : splitChild? row23830Orientation.signs box23830_12_gram106_run32 0 0 1 11 (130056013901450) true = box23830_12_gram106_right := by decide +kernel

private def box23830_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram106_left.bind (run row23830Orientation.signs 32 0x60a460b2a072a0b1b6906490ba4094a6a296a164a24360b2a372a07264b061b0b6906490a9409240324090834253a243904360b24351405194b0b69080b3b253425360b254b1b351b251b051b690))).map Grid.toRows)
private def box23830_12_gram107_run0 : Option (Grid 12) := box23830_12_gram107_run0Rows.map Grid.ofRows
private theorem box23830_12_gram107_run0_eq : (box23830_12_gram106_left.bind (run row23830Orientation.signs 32 0x60a460b2a072a0b1b6906490ba4094a6a296a164a24360b2a372a07264b061b0b6906490a9409240324090834253a243904360b24351405194b0b69080b3b253425360b254b1b351b251b051b690)) = box23830_12_gram107_run0 := by decide +kernel

private def box23830_12_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram107_run0.bind (run row23830Orientation.signs 7 0x60a460b2a072a0b1b6906490ba40))).map Grid.toRows)
private def box23830_12_gram107_run32 : Option (Grid 12) := box23830_12_gram107_run32Rows.map Grid.ofRows
private theorem box23830_12_gram107_run32_eq : (box23830_12_gram107_run0.bind (run row23830Orientation.signs 7 0x60a460b2a072a0b1b6906490ba40)) = box23830_12_gram107_run32 := by decide +kernel

private theorem box23830_12_gram107_run : box23830_12_gram106_left.bind (run row23830Orientation.signs 39 0x60a460b2a072a0b1b6906490ba4094a6a296a164a24360b2a372a07264b061b0b6906490a9409240324090834253a243904360b24351405194b0b69080b3b253425360b254b1b351b251b051b690) = box23830_12_gram107_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0x60a460b2a072a0b1b6906490ba4094a6a296a164a24360b2a372a07264b061b0b6906490a9409240324090834253a243904360b24351405194b0b69080b3b253425360b254b1b351b251b051b690 box23830_12_gram107_run0_eq (box23830_12_gram107_run32_eq)

def box23830_12_gram107 : Tree 12 := .close 39 0x60a460b2a072a0b1b6906490ba4094a6a296a164a24360b2a372a07264b061b0b6906490a9409240324090834253a243904360b24351405194b0b69080b3b253425360b254b1b351b251b051b690
private theorem box23830_12_gram107_checked : box23830_12_gram107.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram106_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram107_run (by decide +kernel)

private def box23830_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram106_right.bind (run row23830Orientation.signs 25 0x60a4a0b16490ba4094a6a164a07264b0b690a9409083a243904360b24351405194b061b0b69080b3b253425354b1b351b051))).map Grid.toRows)
private def box23830_12_gram108_run0 : Option (Grid 12) := box23830_12_gram108_run0Rows.map Grid.ofRows
private theorem box23830_12_gram108_run0_eq : (box23830_12_gram106_right.bind (run row23830Orientation.signs 25 0x60a4a0b16490ba4094a6a164a07264b0b690a9409083a243904360b24351405194b061b0b69080b3b253425354b1b351b051)) = box23830_12_gram108_run0 := by decide +kernel

private theorem box23830_12_gram108_run : box23830_12_gram106_right.bind (run row23830Orientation.signs 25 0x60a4a0b16490ba4094a6a164a07264b0b690a9409083a243904360b24351405194b061b0b69080b3b253425354b1b351b051) = box23830_12_gram108_run0 :=
  box23830_12_gram108_run0_eq

def box23830_12_gram108 : Tree 12 := .close 25 0x60a4a0b16490ba4094a6a164a07264b0b690a9409083a243904360b24351405194b061b0b69080b3b253425354b1b351b051
private theorem box23830_12_gram108_checked : box23830_12_gram108.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram106_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram108_run (by decide +kernel)

def box23830_12_gram106 : Tree 12 := .split 33 0xa194a940a072a243a3724253a243a372321042532153a243a37270323210a3944253215394b0321073859083b25321538053b3514351b251b0514051325021505310 1 11 (130056013901450) box23830_12_gram107 box23830_12_gram108
private theorem box23830_12_gram106_checked : box23830_12_gram106.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram102_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram106_run box23830_12_gram106_left_eq box23830_12_gram106_right_eq box23830_12_gram107_checked box23830_12_gram108_checked

def box23830_12_gram102 : Tree 12 := .split 1 0x54b1 0 5 (197849766060296) box23830_12_gram103 box23830_12_gram106
private theorem box23830_12_gram102_checked : box23830_12_gram102.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram94_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram102_run box23830_12_gram102_left_eq box23830_12_gram102_right_eq box23830_12_gram103_checked box23830_12_gram106_checked

def box23830_12_gram94 : Tree 12 := .split 0 0x0 1 11 (124610337458451) box23830_12_gram95 box23830_12_gram102
private theorem box23830_12_gram94_checked : box23830_12_gram94.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram84_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram94_run box23830_12_gram94_left_eq box23830_12_gram94_right_eq box23830_12_gram95_checked box23830_12_gram102_checked

def box23830_12_gram84 : Tree 12 := .split 0 0x0 0 5 (187108982191953) box23830_12_gram85 box23830_12_gram94
theorem box23830_12_gram84_checked : box23830_12_gram84.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram83_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram84_run box23830_12_gram84_left_eq box23830_12_gram84_right_eq box23830_12_gram85_checked box23830_12_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
