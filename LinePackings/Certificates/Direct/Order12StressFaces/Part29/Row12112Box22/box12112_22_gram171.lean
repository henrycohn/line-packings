module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_22_gram171_run : box12112_22_gram170_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram170_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram170_left

private def box12112_22_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram170_left 0 0 2 8 (-185218842860348) false).map Grid.toRows)
private def box12112_22_gram171_left : Option (Grid 12) := box12112_22_gram171_leftRows.map Grid.ofRows
private theorem box12112_22_gram171_left_eq : splitChild? row12112Orientation.signs box12112_22_gram170_left 0 0 2 8 (-185218842860348) false = box12112_22_gram171_left := by decide +kernel

private def box12112_22_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram170_left 0 0 2 8 (-185218842860348) true).map Grid.toRows)
private def box12112_22_gram171_right : Option (Grid 12) := box12112_22_gram171_rightRows.map Grid.ofRows
private theorem box12112_22_gram171_right_eq : splitChild? row12112Orientation.signs box12112_22_gram170_left 0 0 2 8 (-185218842860348) true = box12112_22_gram171_right := by decide +kernel

private def box12112_22_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram171_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram172_run0 : Option (Grid 12) := box12112_22_gram172_run0Rows.map Grid.ofRows
private theorem box12112_22_gram172_run0_eq : (box12112_22_gram171_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram172_run0 := by decide +kernel

private theorem box12112_22_gram172_run : box12112_22_gram171_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram172_run0 :=
  box12112_22_gram172_run0_eq

def box12112_22_gram172 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram172_checked : box12112_22_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram171_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram172_run (by decide +kernel)

private theorem box12112_22_gram173_run : box12112_22_gram171_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram171_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram171_right

private def box12112_22_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram171_right 0 0 2 3 (47521243267712) false).map Grid.toRows)
private def box12112_22_gram173_left : Option (Grid 12) := box12112_22_gram173_leftRows.map Grid.ofRows
private theorem box12112_22_gram173_left_eq : splitChild? row12112Orientation.signs box12112_22_gram171_right 0 0 2 3 (47521243267712) false = box12112_22_gram173_left := by decide +kernel

private def box12112_22_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram171_right 0 0 2 3 (47521243267712) true).map Grid.toRows)
private def box12112_22_gram173_right : Option (Grid 12) := box12112_22_gram173_rightRows.map Grid.ofRows
private theorem box12112_22_gram173_right_eq : splitChild? row12112Orientation.signs box12112_22_gram171_right 0 0 2 3 (47521243267712) true = box12112_22_gram173_right := by decide +kernel

private theorem box12112_22_gram174_run : box12112_22_gram173_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram173_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram173_left

private def box12112_22_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram173_left 0 0 3 6 (-17129694464417) false).map Grid.toRows)
private def box12112_22_gram174_left : Option (Grid 12) := box12112_22_gram174_leftRows.map Grid.ofRows
private theorem box12112_22_gram174_left_eq : splitChild? row12112Orientation.signs box12112_22_gram173_left 0 0 3 6 (-17129694464417) false = box12112_22_gram174_left := by decide +kernel

private def box12112_22_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram173_left 0 0 3 6 (-17129694464417) true).map Grid.toRows)
private def box12112_22_gram174_right : Option (Grid 12) := box12112_22_gram174_rightRows.map Grid.ofRows
private theorem box12112_22_gram174_right_eq : splitChild? row12112Orientation.signs box12112_22_gram173_left 0 0 3 6 (-17129694464417) true = box12112_22_gram174_right := by decide +kernel

private def box12112_22_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram174_left.bind (run row12112Orientation.signs 2 0x76838632))).map Grid.toRows)
private def box12112_22_gram175_run0 : Option (Grid 12) := box12112_22_gram175_run0Rows.map Grid.ofRows
private theorem box12112_22_gram175_run0_eq : (box12112_22_gram174_left.bind (run row12112Orientation.signs 2 0x76838632)) = box12112_22_gram175_run0 := by decide +kernel

private theorem box12112_22_gram175_run : box12112_22_gram174_left.bind (run row12112Orientation.signs 2 0x76838632) = box12112_22_gram175_run0 :=
  box12112_22_gram175_run0_eq

private def box12112_22_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram175_run0 0 0 2 8 (-173810066256402) false).map Grid.toRows)
private def box12112_22_gram175_left : Option (Grid 12) := box12112_22_gram175_leftRows.map Grid.ofRows
private theorem box12112_22_gram175_left_eq : splitChild? row12112Orientation.signs box12112_22_gram175_run0 0 0 2 8 (-173810066256402) false = box12112_22_gram175_left := by decide +kernel

private def box12112_22_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram175_run0 0 0 2 8 (-173810066256402) true).map Grid.toRows)
private def box12112_22_gram175_right : Option (Grid 12) := box12112_22_gram175_rightRows.map Grid.ofRows
private theorem box12112_22_gram175_right_eq : splitChild? row12112Orientation.signs box12112_22_gram175_run0 0 0 2 8 (-173810066256402) true = box12112_22_gram175_right := by decide +kernel

private def box12112_22_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram175_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram176_run0 : Option (Grid 12) := box12112_22_gram176_run0Rows.map Grid.ofRows
private theorem box12112_22_gram176_run0_eq : (box12112_22_gram175_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram176_run0 := by decide +kernel

private theorem box12112_22_gram176_run : box12112_22_gram175_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram176_run0 :=
  box12112_22_gram176_run0_eq

def box12112_22_gram176 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram176_checked : box12112_22_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram175_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram176_run (by decide +kernel)

private def box12112_22_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram175_right.bind (run row12112Orientation.signs 1 0x5082))).map Grid.toRows)
private def box12112_22_gram177_run0 : Option (Grid 12) := box12112_22_gram177_run0Rows.map Grid.ofRows
private theorem box12112_22_gram177_run0_eq : (box12112_22_gram175_right.bind (run row12112Orientation.signs 1 0x5082)) = box12112_22_gram177_run0 := by decide +kernel

private theorem box12112_22_gram177_run : box12112_22_gram175_right.bind (run row12112Orientation.signs 1 0x5082) = box12112_22_gram177_run0 :=
  box12112_22_gram177_run0_eq

private def box12112_22_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram177_run0 0 0 2 3 (36508606836405) false).map Grid.toRows)
private def box12112_22_gram177_left : Option (Grid 12) := box12112_22_gram177_leftRows.map Grid.ofRows
private theorem box12112_22_gram177_left_eq : splitChild? row12112Orientation.signs box12112_22_gram177_run0 0 0 2 3 (36508606836405) false = box12112_22_gram177_left := by decide +kernel

private def box12112_22_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram177_run0 0 0 2 3 (36508606836405) true).map Grid.toRows)
private def box12112_22_gram177_right : Option (Grid 12) := box12112_22_gram177_rightRows.map Grid.ofRows
private theorem box12112_22_gram177_right_eq : splitChild? row12112Orientation.signs box12112_22_gram177_run0 0 0 2 3 (36508606836405) true = box12112_22_gram177_right := by decide +kernel

private def box12112_22_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram177_left.bind (run row12112Orientation.signs 12 0x713272859365958292717283756353826532513280322130))).map Grid.toRows)
private def box12112_22_gram178_run0 : Option (Grid 12) := box12112_22_gram178_run0Rows.map Grid.ofRows
private theorem box12112_22_gram178_run0_eq : (box12112_22_gram177_left.bind (run row12112Orientation.signs 12 0x713272859365958292717283756353826532513280322130)) = box12112_22_gram178_run0 := by decide +kernel

private theorem box12112_22_gram178_run : box12112_22_gram177_left.bind (run row12112Orientation.signs 12 0x713272859365958292717283756353826532513280322130) = box12112_22_gram178_run0 :=
  box12112_22_gram178_run0_eq

private def box12112_22_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram178_run0 0 0 3 6 (-23055117899487) false).map Grid.toRows)
private def box12112_22_gram178_left : Option (Grid 12) := box12112_22_gram178_leftRows.map Grid.ofRows
private theorem box12112_22_gram178_left_eq : splitChild? row12112Orientation.signs box12112_22_gram178_run0 0 0 3 6 (-23055117899487) false = box12112_22_gram178_left := by decide +kernel

private def box12112_22_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram178_run0 0 0 3 6 (-23055117899487) true).map Grid.toRows)
private def box12112_22_gram178_right : Option (Grid 12) := box12112_22_gram178_rightRows.map Grid.ofRows
private theorem box12112_22_gram178_right_eq : splitChild? row12112Orientation.signs box12112_22_gram178_run0 0 0 3 6 (-23055117899487) true = box12112_22_gram178_right := by decide +kernel

private def box12112_22_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram178_left.bind (run row12112Orientation.signs 32 0x42a34263a25343a2a372a3424271432174ba4263a253b4326431a721a3214321a3b742632163a253a172a3416431a72143214398936574834263a2539582b372a34143218490431043984296a172648140819271a721849040819071405181635163713284916197819691769783b263a285728593659065a19475638163716321637063958292719071a3b761979286b3769176768391838673816350628632653261326032))).map Grid.toRows)
private def box12112_22_gram179_run0 : Option (Grid 12) := box12112_22_gram179_run0Rows.map Grid.ofRows
private theorem box12112_22_gram179_run0_eq : (box12112_22_gram178_left.bind (run row12112Orientation.signs 32 0x42a34263a25343a2a372a3424271432174ba4263a253b4326431a721a3214321a3b742632163a253a172a3416431a72143214398936574834263a2539582b372a34143218490431043984296a172648140819271a721849040819071405181635163713284916197819691769783b263a285728593659065a19475638163716321637063958292719071a3b761979286b3769176768391838673816350628632653261326032)) = box12112_22_gram179_run0 := by decide +kernel

private def box12112_22_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram179_run0.bind (run row12112Orientation.signs 32 0x42a34263a25343a2a372a3424271432174ba4263a253b4326431a721a3214321a3b742632163a253a172a3416431a72143214398936574834263a2539582b372a34143218490431043984296a172648140819271a72184904081907140518163516371328491))).map Grid.toRows)
private def box12112_22_gram179_run32 : Option (Grid 12) := box12112_22_gram179_run32Rows.map Grid.ofRows
private theorem box12112_22_gram179_run32_eq : (box12112_22_gram179_run0.bind (run row12112Orientation.signs 32 0x42a34263a25343a2a372a3424271432174ba4263a253b4326431a721a3214321a3b742632163a253a172a3416431a72143214398936574834263a2539582b372a34143218490431043984296a172648140819271a72184904081907140518163516371328491)) = box12112_22_gram179_run32 := by decide +kernel

private def box12112_22_gram179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram179_run32.bind (run row12112Orientation.signs 19 0x42a34263a25343a2a372a3424271432174ba4263a253b4326431a721a3214321a3b742632163))).map Grid.toRows)
private def box12112_22_gram179_run64 : Option (Grid 12) := box12112_22_gram179_run64Rows.map Grid.ofRows
private theorem box12112_22_gram179_run64_eq : (box12112_22_gram179_run32.bind (run row12112Orientation.signs 19 0x42a34263a25343a2a372a3424271432174ba4263a253b4326431a721a3214321a3b742632163)) = box12112_22_gram179_run64 := by decide +kernel

private theorem box12112_22_gram179_run : box12112_22_gram178_left.bind (run row12112Orientation.signs 83 0x42a34263a25343a2a372a3424271432174ba4263a253b4326431a721a3214321a3b742632163a253a172a3416431a72143214398936574834263a2539582b372a34143218490431043984296a172648140819271a721849040819071405181635163713284916197819691769783b263a285728593659065a19475638163716321637063958292719071a3b761979286b3769176768391838673816350628632653261326032) = box12112_22_gram179_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0x42a34263a25343a2a372a3424271432174ba4263a253b4326431a721a3214321a3b742632163a253a172a3416431a72143214398936574834263a2539582b372a34143218490431043984296a172648140819271a721849040819071405181635163713284916197819691769783b263a285728593659065a19475638163716321637063958292719071a3b761979286b3769176768391838673816350628632653261326032 box12112_22_gram179_run0_eq (run_from_eq row12112Orientation.signs 32 19 0x42a34263a25343a2a372a3424271432174ba4263a253b4326431a721a3214321a3b742632163a253a172a3416431a72143214398936574834263a2539582b372a34143218490431043984296a172648140819271a72184904081907140518163516371328491 box12112_22_gram179_run32_eq (box12112_22_gram179_run64_eq))

def box12112_22_gram179 : Tree 12 := .close 83 0x42a34263a25343a2a372a3424271432174ba4263a253b4326431a721a3214321a3b742632163a253a172a3416431a72143214398936574834263a2539582b372a34143218490431043984296a172648140819271a721849040819071405181635163713284916197819691769783b263a285728593659065a19475638163716321637063958292719071a3b761979286b3769176768391838673816350628632653261326032
private theorem box12112_22_gram179_checked : box12112_22_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram178_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram179_run (by decide +kernel)

private def box12112_22_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram178_right.bind (run row12112Orientation.signs 17 0xb263b376a19476329176728575636197917676839183867381635062653261326032))).map Grid.toRows)
private def box12112_22_gram180_run0 : Option (Grid 12) := box12112_22_gram180_run0Rows.map Grid.ofRows
private theorem box12112_22_gram180_run0_eq : (box12112_22_gram178_right.bind (run row12112Orientation.signs 17 0xb263b376a19476329176728575636197917676839183867381635062653261326032)) = box12112_22_gram180_run0 := by decide +kernel

private theorem box12112_22_gram180_run : box12112_22_gram178_right.bind (run row12112Orientation.signs 17 0xb263b376a19476329176728575636197917676839183867381635062653261326032) = box12112_22_gram180_run0 :=
  box12112_22_gram180_run0_eq

private def box12112_22_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram180_run0 0 0 2 8 (-168105677954429) false).map Grid.toRows)
private def box12112_22_gram180_left : Option (Grid 12) := box12112_22_gram180_leftRows.map Grid.ofRows
private theorem box12112_22_gram180_left_eq : splitChild? row12112Orientation.signs box12112_22_gram180_run0 0 0 2 8 (-168105677954429) false = box12112_22_gram180_left := by decide +kernel

private def box12112_22_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram180_run0 0 0 2 8 (-168105677954429) true).map Grid.toRows)
private def box12112_22_gram180_right : Option (Grid 12) := box12112_22_gram180_rightRows.map Grid.ofRows
private theorem box12112_22_gram180_right_eq : splitChild? row12112Orientation.signs box12112_22_gram180_run0 0 0 2 8 (-168105677954429) true = box12112_22_gram180_right := by decide +kernel

private def box12112_22_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram180_left.bind (run row12112Orientation.signs 32 0x8490845054ba54969065b563b4639582b372b432648140819271907143616431423184906480428043986197819672859365906586737563b2637163216395827632653270328491439140819271907140516031619781969286b37691767285768375837283516353825082863281328032))).map Grid.toRows)
private def box12112_22_gram181_run0 : Option (Grid 12) := box12112_22_gram181_run0Rows.map Grid.ofRows
private theorem box12112_22_gram181_run0_eq : (box12112_22_gram180_left.bind (run row12112Orientation.signs 32 0x8490845054ba54969065b563b4639582b372b432648140819271907143616431423184906480428043986197819672859365906586737563b2637163216395827632653270328491439140819271907140516031619781969286b37691767285768375837283516353825082863281328032)) = box12112_22_gram181_run0 := by decide +kernel

private def box12112_22_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram181_run0.bind (run row12112Orientation.signs 25 0x8490845054ba54969065b563b4639582b372b432648140819271907143616431423184906480428043986197819672859365))).map Grid.toRows)
private def box12112_22_gram181_run32 : Option (Grid 12) := box12112_22_gram181_run32Rows.map Grid.ofRows
private theorem box12112_22_gram181_run32_eq : (box12112_22_gram181_run0.bind (run row12112Orientation.signs 25 0x8490845054ba54969065b563b4639582b372b432648140819271907143616431423184906480428043986197819672859365)) = box12112_22_gram181_run32 := by decide +kernel

private theorem box12112_22_gram181_run : box12112_22_gram180_left.bind (run row12112Orientation.signs 57 0x8490845054ba54969065b563b4639582b372b432648140819271907143616431423184906480428043986197819672859365906586737563b2637163216395827632653270328491439140819271907140516031619781969286b37691767285768375837283516353825082863281328032) = box12112_22_gram181_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x8490845054ba54969065b563b4639582b372b432648140819271907143616431423184906480428043986197819672859365906586737563b2637163216395827632653270328491439140819271907140516031619781969286b37691767285768375837283516353825082863281328032 box12112_22_gram181_run0_eq (box12112_22_gram181_run32_eq)

def box12112_22_gram181 : Tree 12 := .close 57 0x8490845054ba54969065b563b4639582b372b432648140819271907143616431423184906480428043986197819672859365906586737563b2637163216395827632653270328491439140819271907140516031619781969286b37691767285768375837283516353825082863281328032
private theorem box12112_22_gram181_checked : box12112_22_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram180_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram181_run (by decide +kernel)

private def box12112_22_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram180_right.bind (run row12112Orientation.signs 32 0x21a5a165a194a6b3a2b3a653b372a941a321a150a31051baa0b8a3b7a0b7a8b5b1a5b563b263b063b872b372a172a051a72151bab1a5a285b563b26351632163b372a1726197a8b5a2859783b563b263b872b3729172b1327132a721a8b59365b563b263b1632163b872b3726197b863b2639582b372b263b372b2637063b372b263b372763265327132703292719286a285728575635382b082508286528032))).map Grid.toRows)
private def box12112_22_gram182_run0 : Option (Grid 12) := box12112_22_gram182_run0Rows.map Grid.ofRows
private theorem box12112_22_gram182_run0_eq : (box12112_22_gram180_right.bind (run row12112Orientation.signs 32 0x21a5a165a194a6b3a2b3a653b372a941a321a150a31051baa0b8a3b7a0b7a8b5b1a5b563b263b063b872b372a172a051a72151bab1a5a285b563b26351632163b372a1726197a8b5a2859783b563b263b872b3729172b1327132a721a8b59365b563b263b1632163b872b3726197b863b2639582b372b263b372b2637063b372b263b372763265327132703292719286a285728575635382b082508286528032)) = box12112_22_gram182_run0 := by decide +kernel

private def box12112_22_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram182_run0.bind (run row12112Orientation.signs 32 0x21a5a165a194a6b3a2b3a653b372a941a321a150a31051baa0b8a3b7a0b7a8b5b1a5b563b263b063b872b372a172a051a72151bab1a5a285b563b26351632163b372a1726197a8b5a2859783b563b263b872b3729172b1327132a721a8b59365))).map Grid.toRows)
private def box12112_22_gram182_run32 : Option (Grid 12) := box12112_22_gram182_run32Rows.map Grid.ofRows
private theorem box12112_22_gram182_run32_eq : (box12112_22_gram182_run0.bind (run row12112Orientation.signs 32 0x21a5a165a194a6b3a2b3a653b372a941a321a150a31051baa0b8a3b7a0b7a8b5b1a5b563b263b063b872b372a172a051a72151bab1a5a285b563b26351632163b372a1726197a8b5a2859783b563b263b872b3729172b1327132a721a8b59365)) = box12112_22_gram182_run32 := by decide +kernel

private def box12112_22_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram182_run32.bind (run row12112Orientation.signs 16 0x21a5a165a194a6b3a2b3a653b372a941a321a150a31051baa0b8a3b7a0b7a8b5))).map Grid.toRows)
private def box12112_22_gram182_run64 : Option (Grid 12) := box12112_22_gram182_run64Rows.map Grid.ofRows
private theorem box12112_22_gram182_run64_eq : (box12112_22_gram182_run32.bind (run row12112Orientation.signs 16 0x21a5a165a194a6b3a2b3a653b372a941a321a150a31051baa0b8a3b7a0b7a8b5)) = box12112_22_gram182_run64 := by decide +kernel

private theorem box12112_22_gram182_run : box12112_22_gram180_right.bind (run row12112Orientation.signs 80 0x21a5a165a194a6b3a2b3a653b372a941a321a150a31051baa0b8a3b7a0b7a8b5b1a5b563b263b063b872b372a172a051a72151bab1a5a285b563b26351632163b372a1726197a8b5a2859783b563b263b872b3729172b1327132a721a8b59365b563b263b1632163b872b3726197b863b2639582b372b263b372b2637063b372b263b372763265327132703292719286a285728575635382b082508286528032) = box12112_22_gram182_run64 :=
  run_from_eq row12112Orientation.signs 32 48 0x21a5a165a194a6b3a2b3a653b372a941a321a150a31051baa0b8a3b7a0b7a8b5b1a5b563b263b063b872b372a172a051a72151bab1a5a285b563b26351632163b372a1726197a8b5a2859783b563b263b872b3729172b1327132a721a8b59365b563b263b1632163b872b3726197b863b2639582b372b263b372b2637063b372b263b372763265327132703292719286a285728575635382b082508286528032 box12112_22_gram182_run0_eq (run_from_eq row12112Orientation.signs 32 16 0x21a5a165a194a6b3a2b3a653b372a941a321a150a31051baa0b8a3b7a0b7a8b5b1a5b563b263b063b872b372a172a051a72151bab1a5a285b563b26351632163b372a1726197a8b5a2859783b563b263b872b3729172b1327132a721a8b59365 box12112_22_gram182_run32_eq (box12112_22_gram182_run64_eq))

def box12112_22_gram182 : Tree 12 := .close 80 0x21a5a165a194a6b3a2b3a653b372a941a321a150a31051baa0b8a3b7a0b7a8b5b1a5b563b263b063b872b372a172a051a72151bab1a5a285b563b26351632163b372a1726197a8b5a2859783b563b263b872b3729172b1327132a721a8b59365b563b263b1632163b872b3726197b863b2639582b372b263b372b2637063b372b263b372763265327132703292719286a285728575635382b082508286528032
private theorem box12112_22_gram182_checked : box12112_22_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram180_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram182_run (by decide +kernel)

def box12112_22_gram180 : Tree 12 := .split 17 0xb263b376a19476329176728575636197917676839183867381635062653261326032 2 8 (-168105677954429) box12112_22_gram181 box12112_22_gram182
private theorem box12112_22_gram180_checked : box12112_22_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram178_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram180_run box12112_22_gram180_left_eq box12112_22_gram180_right_eq box12112_22_gram181_checked box12112_22_gram182_checked

def box12112_22_gram178 : Tree 12 := .split 12 0x713272859365958292717283756353826532513280322130 3 6 (-23055117899487) box12112_22_gram179 box12112_22_gram180
private theorem box12112_22_gram178_checked : box12112_22_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram177_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram178_run box12112_22_gram178_left_eq box12112_22_gram178_right_eq box12112_22_gram179_checked box12112_22_gram180_checked

private def box12112_22_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram177_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram183_run0 : Option (Grid 12) := box12112_22_gram183_run0Rows.map Grid.ofRows
private theorem box12112_22_gram183_run0_eq : (box12112_22_gram177_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram183_run0 := by decide +kernel

private theorem box12112_22_gram183_run : box12112_22_gram177_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram183_run0 :=
  box12112_22_gram183_run0_eq

def box12112_22_gram183 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram183_checked : box12112_22_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram177_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram183_run (by decide +kernel)

def box12112_22_gram177 : Tree 12 := .split 1 0x5082 2 3 (36508606836405) box12112_22_gram178 box12112_22_gram183
private theorem box12112_22_gram177_checked : box12112_22_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram175_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram177_run box12112_22_gram177_left_eq box12112_22_gram177_right_eq box12112_22_gram178_checked box12112_22_gram183_checked

def box12112_22_gram175 : Tree 12 := .split 2 0x76838632 2 8 (-173810066256402) box12112_22_gram176 box12112_22_gram177
private theorem box12112_22_gram175_checked : box12112_22_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram174_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram175_run box12112_22_gram175_left_eq box12112_22_gram175_right_eq box12112_22_gram176_checked box12112_22_gram177_checked

private theorem box12112_22_gram184_run : box12112_22_gram174_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram174_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram174_right

private def box12112_22_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram174_right 0 0 2 8 (-173810066256402) false).map Grid.toRows)
private def box12112_22_gram184_left : Option (Grid 12) := box12112_22_gram184_leftRows.map Grid.ofRows
private theorem box12112_22_gram184_left_eq : splitChild? row12112Orientation.signs box12112_22_gram174_right 0 0 2 8 (-173810066256402) false = box12112_22_gram184_left := by decide +kernel

private def box12112_22_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram174_right 0 0 2 8 (-173810066256402) true).map Grid.toRows)
private def box12112_22_gram184_right : Option (Grid 12) := box12112_22_gram184_rightRows.map Grid.ofRows
private theorem box12112_22_gram184_right_eq : splitChild? row12112Orientation.signs box12112_22_gram174_right 0 0 2 8 (-173810066256402) true = box12112_22_gram184_right := by decide +kernel

private def box12112_22_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram184_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram185_run0 : Option (Grid 12) := box12112_22_gram185_run0Rows.map Grid.ofRows
private theorem box12112_22_gram185_run0_eq : (box12112_22_gram184_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram185_run0 := by decide +kernel

private theorem box12112_22_gram185_run : box12112_22_gram184_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram185_run0 :=
  box12112_22_gram185_run0_eq

def box12112_22_gram185 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram185_checked : box12112_22_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram184_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram185_run (by decide +kernel)

private theorem box12112_22_gram186_run : box12112_22_gram184_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram184_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram184_right

private def box12112_22_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram184_right 0 0 2 3 (36508606836405) false).map Grid.toRows)
private def box12112_22_gram186_left : Option (Grid 12) := box12112_22_gram186_leftRows.map Grid.ofRows
private theorem box12112_22_gram186_left_eq : splitChild? row12112Orientation.signs box12112_22_gram184_right 0 0 2 3 (36508606836405) false = box12112_22_gram186_left := by decide +kernel

private def box12112_22_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram184_right 0 0 2 3 (36508606836405) true).map Grid.toRows)
private def box12112_22_gram186_right : Option (Grid 12) := box12112_22_gram186_rightRows.map Grid.ofRows
private theorem box12112_22_gram186_right_eq : splitChild? row12112Orientation.signs box12112_22_gram184_right 0 0 2 3 (36508606836405) true = box12112_22_gram186_right := by decide +kernel

private def box12112_22_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram186_left.bind (run row12112Orientation.signs 13 0x936595829286b165728351635382865286326532613251322130))).map Grid.toRows)
private def box12112_22_gram187_run0 : Option (Grid 12) := box12112_22_gram187_run0Rows.map Grid.ofRows
private theorem box12112_22_gram187_run0_eq : (box12112_22_gram186_left.bind (run row12112Orientation.signs 13 0x936595829286b165728351635382865286326532613251322130)) = box12112_22_gram187_run0 := by decide +kernel

private theorem box12112_22_gram187_run : box12112_22_gram186_left.bind (run row12112Orientation.signs 13 0x936595829286b165728351635382865286326532613251322130) = box12112_22_gram187_run0 :=
  box12112_22_gram187_run0_eq

private def box12112_22_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram187_run0 0 0 3 6 (-11204271029347) false).map Grid.toRows)
private def box12112_22_gram187_left : Option (Grid 12) := box12112_22_gram187_leftRows.map Grid.ofRows
private theorem box12112_22_gram187_left_eq : splitChild? row12112Orientation.signs box12112_22_gram187_run0 0 0 3 6 (-11204271029347) false = box12112_22_gram187_left := by decide +kernel

private def box12112_22_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram187_run0 0 0 3 6 (-11204271029347) true).map Grid.toRows)
private def box12112_22_gram187_right : Option (Grid 12) := box12112_22_gram187_rightRows.map Grid.ofRows
private theorem box12112_22_gram187_right_eq : splitChild? row12112Orientation.signs box12112_22_gram187_run0 0 0 3 6 (-11204271029347) true = box12112_22_gram187_right := by decide +kernel

private def box12112_22_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram187_left.bind (run row12112Orientation.signs 32 0xa8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372a194b2638163b372619791769365b263958292716197b3769176728586737563763271327285768391837563816350628632763261326032))).map Grid.toRows)
private def box12112_22_gram188_run0 : Option (Grid 12) := box12112_22_gram188_run0Rows.map Grid.ofRows
private theorem box12112_22_gram188_run0_eq : (box12112_22_gram187_left.bind (run row12112Orientation.signs 32 0xa8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372a194b2638163b372619791769365b263958292716197b3769176728586737563763271327285768391837563816350628632763261326032)) = box12112_22_gram188_run0 := by decide +kernel

private def box12112_22_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram188_run0.bind (run row12112Orientation.signs 14 0xa8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_22_gram188_run32 : Option (Grid 12) := box12112_22_gram188_run32Rows.map Grid.ofRows
private theorem box12112_22_gram188_run32_eq : (box12112_22_gram188_run0.bind (run row12112Orientation.signs 14 0xa8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372)) = box12112_22_gram188_run32 := by decide +kernel

private theorem box12112_22_gram188_run : box12112_22_gram187_left.bind (run row12112Orientation.signs 46 0xa8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372a194b2638163b372619791769365b263958292716197b3769176728586737563763271327285768391837563816350628632763261326032) = box12112_22_gram188_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xa8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372a194b2638163b372619791769365b263958292716197b3769176728586737563763271327285768391837563816350628632763261326032 box12112_22_gram188_run0_eq (box12112_22_gram188_run32_eq)

private def box12112_22_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram188_run32 0 0 2 8 (-168105677954429) false).map Grid.toRows)
private def box12112_22_gram188_left : Option (Grid 12) := box12112_22_gram188_leftRows.map Grid.ofRows
private theorem box12112_22_gram188_left_eq : splitChild? row12112Orientation.signs box12112_22_gram188_run32 0 0 2 8 (-168105677954429) false = box12112_22_gram188_left := by decide +kernel

private def box12112_22_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram188_run32 0 0 2 8 (-168105677954429) true).map Grid.toRows)
private def box12112_22_gram188_right : Option (Grid 12) := box12112_22_gram188_rightRows.map Grid.ofRows
private theorem box12112_22_gram188_right_eq : splitChild? row12112Orientation.signs box12112_22_gram188_run32 0 0 2 8 (-168105677954429) true = box12112_22_gram188_right := by decide +kernel

private def box12112_22_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram188_left.bind (run row12112Orientation.signs 18 0x51baa1b881969176a8b5b1a5a19476839183b863b563516365825382b3728632b1328132))).map Grid.toRows)
private def box12112_22_gram189_run0 : Option (Grid 12) := box12112_22_gram189_run0Rows.map Grid.ofRows
private theorem box12112_22_gram189_run0_eq : (box12112_22_gram188_left.bind (run row12112Orientation.signs 18 0x51baa1b881969176a8b5b1a5a19476839183b863b563516365825382b3728632b1328132)) = box12112_22_gram189_run0 := by decide +kernel

private theorem box12112_22_gram189_run : box12112_22_gram188_left.bind (run row12112Orientation.signs 18 0x51baa1b881969176a8b5b1a5a19476839183b863b563516365825382b3728632b1328132) = box12112_22_gram189_run0 :=
  box12112_22_gram189_run0_eq

def box12112_22_gram189 : Tree 12 := .close 18 0x51baa1b881969176a8b5b1a5a19476839183b863b563516365825382b3728632b1328132
private theorem box12112_22_gram189_checked : box12112_22_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram188_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram189_run (by decide +kernel)

private def box12112_22_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram188_right.bind (run row12112Orientation.signs 32 0xa365a6b3b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b563b263b0637063b872b3729172763265327032a051a7219286a28572857563b26351635382b0825082b372a172b1328032))).map Grid.toRows)
private def box12112_22_gram190_run0 : Option (Grid 12) := box12112_22_gram190_run0Rows.map Grid.ofRows
private theorem box12112_22_gram190_run0_eq : (box12112_22_gram188_right.bind (run row12112Orientation.signs 32 0xa365a6b3b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b563b263b0637063b872b3729172763265327032a051a7219286a28572857563b26351635382b0825082b372a172b1328032)) = box12112_22_gram190_run0 := by decide +kernel

private def box12112_22_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram190_run0.bind (run row12112Orientation.signs 6 0xa365a6b3b372a321a150a310))).map Grid.toRows)
private def box12112_22_gram190_run32 : Option (Grid 12) := box12112_22_gram190_run32Rows.map Grid.ofRows
private theorem box12112_22_gram190_run32_eq : (box12112_22_gram190_run0.bind (run row12112Orientation.signs 6 0xa365a6b3b372a321a150a310)) = box12112_22_gram190_run32 := by decide +kernel

private theorem box12112_22_gram190_run : box12112_22_gram188_right.bind (run row12112Orientation.signs 38 0xa365a6b3b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b563b263b0637063b872b3729172763265327032a051a7219286a28572857563b26351635382b0825082b372a172b1328032) = box12112_22_gram190_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xa365a6b3b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b563b263b0637063b872b3729172763265327032a051a7219286a28572857563b26351635382b0825082b372a172b1328032 box12112_22_gram190_run0_eq (box12112_22_gram190_run32_eq)

def box12112_22_gram190 : Tree 12 := .close 38 0xa365a6b3b372a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b563b263b0637063b872b3729172763265327032a051a7219286a28572857563b26351635382b0825082b372a172b1328032
private theorem box12112_22_gram190_checked : box12112_22_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram188_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram190_run (by decide +kernel)

def box12112_22_gram188 : Tree 12 := .split 46 0xa8b5a285b563b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372a194b2638163b372619791769365b263958292716197b3769176728586737563763271327285768391837563816350628632763261326032 2 8 (-168105677954429) box12112_22_gram189 box12112_22_gram190
private theorem box12112_22_gram188_checked : box12112_22_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram187_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram188_run box12112_22_gram188_left_eq box12112_22_gram188_right_eq box12112_22_gram189_checked box12112_22_gram190_checked

private def box12112_22_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram187_right.bind (run row12112Orientation.signs 32 0xa285b263b372a8b5b863b563b263b372b263b372b263b3729365a194b2639582b372917292868673b263b37276327132927172857563b263b37676835062653261326032))).map Grid.toRows)
private def box12112_22_gram191_run0 : Option (Grid 12) := box12112_22_gram191_run0Rows.map Grid.ofRows
private theorem box12112_22_gram191_run0_eq : (box12112_22_gram187_right.bind (run row12112Orientation.signs 32 0xa285b263b372a8b5b863b563b263b372b263b372b263b3729365a194b2639582b372917292868673b263b37276327132927172857563b263b37676835062653261326032)) = box12112_22_gram191_run0 := by decide +kernel

private def box12112_22_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram191_run0.bind (run row12112Orientation.signs 2 0xa285b263))).map Grid.toRows)
private def box12112_22_gram191_run32 : Option (Grid 12) := box12112_22_gram191_run32Rows.map Grid.ofRows
private theorem box12112_22_gram191_run32_eq : (box12112_22_gram191_run0.bind (run row12112Orientation.signs 2 0xa285b263)) = box12112_22_gram191_run32 := by decide +kernel

private theorem box12112_22_gram191_run : box12112_22_gram187_right.bind (run row12112Orientation.signs 34 0xa285b263b372a8b5b863b563b263b372b263b372b263b3729365a194b2639582b372917292868673b263b37276327132927172857563b263b37676835062653261326032) = box12112_22_gram191_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xa285b263b372a8b5b863b563b263b372b263b372b263b3729365a194b2639582b372917292868673b263b37276327132927172857563b263b37676835062653261326032 box12112_22_gram191_run0_eq (box12112_22_gram191_run32_eq)

private def box12112_22_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram191_run32 0 0 2 8 (-168105677954429) false).map Grid.toRows)
private def box12112_22_gram191_left : Option (Grid 12) := box12112_22_gram191_leftRows.map Grid.ofRows
private theorem box12112_22_gram191_left_eq : splitChild? row12112Orientation.signs box12112_22_gram191_run32 0 0 2 8 (-168105677954429) false = box12112_22_gram191_left := by decide +kernel

private def box12112_22_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram191_run32 0 0 2 8 (-168105677954429) true).map Grid.toRows)
private def box12112_22_gram191_right : Option (Grid 12) := box12112_22_gram191_rightRows.map Grid.ofRows
private theorem box12112_22_gram191_right_eq : splitChild? row12112Orientation.signs box12112_22_gram191_run32 0 0 2 8 (-168105677954429) true = box12112_22_gram191_right := by decide +kernel

private def box12112_22_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram191_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5a1949183b863b5638163516365825382a1728632b132))).map Grid.toRows)
private def box12112_22_gram192_run0 : Option (Grid 12) := box12112_22_gram192_run0Rows.map Grid.ofRows
private theorem box12112_22_gram192_run0_eq : (box12112_22_gram191_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5a1949183b863b5638163516365825382a1728632b132)) = box12112_22_gram192_run0 := by decide +kernel

private theorem box12112_22_gram192_run : box12112_22_gram191_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5a1949183b863b5638163516365825382a1728632b132) = box12112_22_gram192_run0 :=
  box12112_22_gram192_run0_eq

def box12112_22_gram192 : Tree 12 := .close 15 0x51baa1b8a8b5b1a5a1949183b863b5638163516365825382a1728632b132
private theorem box12112_22_gram192_checked : box12112_22_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram191_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram192_run (by decide +kernel)

private def box12112_22_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram191_right.bind (run row12112Orientation.signs 32 0xa6b3a653a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b863b5635163b0637063b372a17291726532b1327132a051a721928672857563b26351635382b0825082b372a17286528032))).map Grid.toRows)
private def box12112_22_gram193_run0 : Option (Grid 12) := box12112_22_gram193_run0Rows.map Grid.ofRows
private theorem box12112_22_gram193_run0_eq : (box12112_22_gram191_right.bind (run row12112Orientation.signs 32 0xa6b3a653a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b863b5635163b0637063b372a17291726532b1327132a051a721928672857563b26351635382b0825082b372a17286528032)) = box12112_22_gram193_run0 := by decide +kernel

private def box12112_22_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram193_run0.bind (run row12112Orientation.signs 5 0xa6b3a653a321a150a310))).map Grid.toRows)
private def box12112_22_gram193_run32 : Option (Grid 12) := box12112_22_gram193_run32Rows.map Grid.ofRows
private theorem box12112_22_gram193_run32_eq : (box12112_22_gram193_run0.bind (run row12112Orientation.signs 5 0xa6b3a653a321a150a310)) = box12112_22_gram193_run32 := by decide +kernel

private theorem box12112_22_gram193_run : box12112_22_gram191_right.bind (run row12112Orientation.signs 37 0xa6b3a653a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b863b5635163b0637063b372a17291726532b1327132a051a721928672857563b26351635382b0825082b372a17286528032) = box12112_22_gram193_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xa6b3a653a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b863b5635163b0637063b372a17291726532b1327132a051a721928672857563b26351635382b0825082b372a17286528032 box12112_22_gram193_run0_eq (box12112_22_gram193_run32_eq)

def box12112_22_gram193 : Tree 12 := .close 37 0xa6b3a653a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b863b5635163b0637063b372a17291726532b1327132a051a721928672857563b26351635382b0825082b372a17286528032
private theorem box12112_22_gram193_checked : box12112_22_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram191_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram193_run (by decide +kernel)

def box12112_22_gram191 : Tree 12 := .split 34 0xa285b263b372a8b5b863b563b263b372b263b372b263b3729365a194b2639582b372917292868673b263b37276327132927172857563b263b37676835062653261326032 2 8 (-168105677954429) box12112_22_gram192 box12112_22_gram193
private theorem box12112_22_gram191_checked : box12112_22_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram187_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram191_run box12112_22_gram191_left_eq box12112_22_gram191_right_eq box12112_22_gram192_checked box12112_22_gram193_checked

def box12112_22_gram187 : Tree 12 := .split 13 0x936595829286b165728351635382865286326532613251322130 3 6 (-11204271029347) box12112_22_gram188 box12112_22_gram191
private theorem box12112_22_gram187_checked : box12112_22_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram186_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram187_run box12112_22_gram187_left_eq box12112_22_gram187_right_eq box12112_22_gram188_checked box12112_22_gram191_checked

private def box12112_22_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram186_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram194_run0 : Option (Grid 12) := box12112_22_gram194_run0Rows.map Grid.ofRows
private theorem box12112_22_gram194_run0_eq : (box12112_22_gram186_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram194_run0 := by decide +kernel

private theorem box12112_22_gram194_run : box12112_22_gram186_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram194_run0 :=
  box12112_22_gram194_run0_eq

def box12112_22_gram194 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram194_checked : box12112_22_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram186_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram194_run (by decide +kernel)

def box12112_22_gram186 : Tree 12 := .split 0 0x0 2 3 (36508606836405) box12112_22_gram187 box12112_22_gram194
private theorem box12112_22_gram186_checked : box12112_22_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram184_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram186_run box12112_22_gram186_left_eq box12112_22_gram186_right_eq box12112_22_gram187_checked box12112_22_gram194_checked

def box12112_22_gram184 : Tree 12 := .split 0 0x0 2 8 (-173810066256402) box12112_22_gram185 box12112_22_gram186
private theorem box12112_22_gram184_checked : box12112_22_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram174_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram184_run box12112_22_gram184_left_eq box12112_22_gram184_right_eq box12112_22_gram185_checked box12112_22_gram186_checked

def box12112_22_gram174 : Tree 12 := .split 0 0x0 3 6 (-17129694464417) box12112_22_gram175 box12112_22_gram184
private theorem box12112_22_gram174_checked : box12112_22_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram173_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram174_run box12112_22_gram174_left_eq box12112_22_gram174_right_eq box12112_22_gram175_checked box12112_22_gram184_checked

private def box12112_22_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram173_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram195_run0 : Option (Grid 12) := box12112_22_gram195_run0Rows.map Grid.ofRows
private theorem box12112_22_gram195_run0_eq : (box12112_22_gram173_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram195_run0 := by decide +kernel

private theorem box12112_22_gram195_run : box12112_22_gram173_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram195_run0 :=
  box12112_22_gram195_run0_eq

def box12112_22_gram195 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram195_checked : box12112_22_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram173_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram195_run (by decide +kernel)

def box12112_22_gram173 : Tree 12 := .split 0 0x0 2 3 (47521243267712) box12112_22_gram174 box12112_22_gram195
private theorem box12112_22_gram173_checked : box12112_22_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram171_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram173_run box12112_22_gram173_left_eq box12112_22_gram173_right_eq box12112_22_gram174_checked box12112_22_gram195_checked

def box12112_22_gram171 : Tree 12 := .split 0 0x0 2 8 (-185218842860348) box12112_22_gram172 box12112_22_gram173
theorem box12112_22_gram171_checked : box12112_22_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram170_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram171_run box12112_22_gram171_left_eq box12112_22_gram171_right_eq box12112_22_gram172_checked box12112_22_gram173_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
