module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

/-! # Gram checks for row 21995 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_5_gram60_run : box21995_5_gram59_left.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram59_left :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram59_left

private def box21995_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram59_left 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box21995_5_gram60_left : Option (Grid 12) := box21995_5_gram60_leftRows.map Grid.ofRows
private theorem box21995_5_gram60_left_eq : splitChild? row21995Orientation.signs box21995_5_gram59_left 0 0 0 5 (195238138242054) false = box21995_5_gram60_left := by decide +kernel

private def box21995_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram59_left 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box21995_5_gram60_right : Option (Grid 12) := box21995_5_gram60_rightRows.map Grid.ofRows
private theorem box21995_5_gram60_right_eq : splitChild? row21995Orientation.signs box21995_5_gram59_left 0 0 0 5 (195238138242054) true = box21995_5_gram60_right := by decide +kernel

private def box21995_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram60_left.bind (run row21995Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box21995_5_gram61_run0 : Option (Grid 12) := box21995_5_gram61_run0Rows.map Grid.ofRows
private theorem box21995_5_gram61_run0_eq : (box21995_5_gram60_left.bind (run row21995Orientation.signs 3 0x321021505310)) = box21995_5_gram61_run0 := by decide +kernel

private theorem box21995_5_gram61_run : box21995_5_gram60_left.bind (run row21995Orientation.signs 3 0x321021505310) = box21995_5_gram61_run0 :=
  box21995_5_gram61_run0_eq

private def box21995_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram61_run0 0 0 1 11 (94960812876795) false).map Grid.toRows)
private def box21995_5_gram61_left : Option (Grid 12) := box21995_5_gram61_leftRows.map Grid.ofRows
private theorem box21995_5_gram61_left_eq : splitChild? row21995Orientation.signs box21995_5_gram61_run0 0 0 1 11 (94960812876795) false = box21995_5_gram61_left := by decide +kernel

private def box21995_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram61_run0 0 0 1 11 (94960812876795) true).map Grid.toRows)
private def box21995_5_gram61_right : Option (Grid 12) := box21995_5_gram61_rightRows.map Grid.ofRows
private theorem box21995_5_gram61_right_eq : splitChild? row21995Orientation.signs box21995_5_gram61_run0 0 0 1 11 (94960812876795) true = box21995_5_gram61_right := by decide +kernel

private def box21995_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram61_left.bind (run row21995Orientation.signs 32 0x40517385753254b1b4607385405154b1b4604051753254b1b4607385405154b1b4607491b690946090837153976276527532a3b8738598b39783a8b2753265b192b091b061b0b690b310738598b3825385b180b1b351b251b051))).map Grid.toRows)
private def box21995_5_gram62_run0 : Option (Grid 12) := box21995_5_gram62_run0Rows.map Grid.ofRows
private theorem box21995_5_gram62_run0_eq : (box21995_5_gram61_left.bind (run row21995Orientation.signs 32 0x40517385753254b1b4607385405154b1b4604051753254b1b4607385405154b1b4607491b690946090837153976276527532a3b8738598b39783a8b2753265b192b091b061b0b690b310738598b3825385b180b1b351b251b051)) = box21995_5_gram62_run0 := by decide +kernel

private def box21995_5_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram62_run0.bind (run row21995Orientation.signs 13 0x40517385753254b1b4607385405154b1b4604051753254b1b460))).map Grid.toRows)
private def box21995_5_gram62_run32 : Option (Grid 12) := box21995_5_gram62_run32Rows.map Grid.ofRows
private theorem box21995_5_gram62_run32_eq : (box21995_5_gram62_run0.bind (run row21995Orientation.signs 13 0x40517385753254b1b4607385405154b1b4604051753254b1b460)) = box21995_5_gram62_run32 := by decide +kernel

private theorem box21995_5_gram62_run : box21995_5_gram61_left.bind (run row21995Orientation.signs 45 0x40517385753254b1b4607385405154b1b4604051753254b1b4607385405154b1b4607491b690946090837153976276527532a3b8738598b39783a8b2753265b192b091b061b0b690b310738598b3825385b180b1b351b251b051) = box21995_5_gram62_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x40517385753254b1b4607385405154b1b4604051753254b1b4607385405154b1b4607491b690946090837153976276527532a3b8738598b39783a8b2753265b192b091b061b0b690b310738598b3825385b180b1b351b251b051 box21995_5_gram62_run0_eq (box21995_5_gram62_run32_eq)

private def box21995_5_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram62_run32 0 0 0 5 (189854958073026) false).map Grid.toRows)
private def box21995_5_gram62_left : Option (Grid 12) := box21995_5_gram62_leftRows.map Grid.ofRows
private theorem box21995_5_gram62_left_eq : splitChild? row21995Orientation.signs box21995_5_gram62_run32 0 0 0 5 (189854958073026) false = box21995_5_gram62_left := by decide +kernel

private def box21995_5_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram62_run32 0 0 0 5 (189854958073026) true).map Grid.toRows)
private def box21995_5_gram62_right : Option (Grid 12) := box21995_5_gram62_rightRows.map Grid.ofRows
private theorem box21995_5_gram62_right_eq : splitChild? row21995Orientation.signs box21995_5_gram62_run32 0 0 0 5 (189854958073026) true = box21995_5_gram62_right := by decide +kernel

private def box21995_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram62_left.bind (run row21995Orientation.signs 27 0xb1a7a187b7a4a194a16471647451b741a6b091b0b690b46074baa0877053a8b261b2a0b2b732713280b1b251b0519460325021505310))).map Grid.toRows)
private def box21995_5_gram63_run0 : Option (Grid 12) := box21995_5_gram63_run0Rows.map Grid.ofRows
private theorem box21995_5_gram63_run0_eq : (box21995_5_gram62_left.bind (run row21995Orientation.signs 27 0xb1a7a187b7a4a194a16471647451b741a6b091b0b690b46074baa0877053a8b261b2a0b2b732713280b1b251b0519460325021505310)) = box21995_5_gram63_run0 := by decide +kernel

private theorem box21995_5_gram63_run : box21995_5_gram62_left.bind (run row21995Orientation.signs 27 0xb1a7a187b7a4a194a16471647451b741a6b091b0b690b46074baa0877053a8b261b2a0b2b732713280b1b251b0519460325021505310) = box21995_5_gram63_run0 :=
  box21995_5_gram63_run0_eq

def box21995_5_gram63 : Tree 12 := .close 27 0xb1a7a187b7a4a194a16471647451b741a6b091b0b690b46074baa0877053a8b261b2a0b2b732713280b1b251b0519460325021505310
private theorem box21995_5_gram63_checked : box21995_5_gram63.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram62_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram63_run (by decide +kernel)

private def box21995_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram62_right.bind (run row21995Orientation.signs 32 0xb1a771a4a194a164b732a132713274b1b7817451a6b091b061b0b4609460321074baa3b8a0877385a2b3908380537053a8b2a3b2a0b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram64_run0 : Option (Grid 12) := box21995_5_gram64_run0Rows.map Grid.ofRows
private theorem box21995_5_gram64_run0_eq : (box21995_5_gram62_right.bind (run row21995Orientation.signs 32 0xb1a771a4a194a164b732a132713274b1b7817451a6b091b061b0b4609460321074baa3b8a0877385a2b3908380537053a8b2a3b2a0b2b73275327132b351b251b051325021505310)) = box21995_5_gram64_run0 := by decide +kernel

private def box21995_5_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram64_run0.bind (run row21995Orientation.signs 4 0xb1a771a4a194a164))).map Grid.toRows)
private def box21995_5_gram64_run32 : Option (Grid 12) := box21995_5_gram64_run32Rows.map Grid.ofRows
private theorem box21995_5_gram64_run32_eq : (box21995_5_gram64_run0.bind (run row21995Orientation.signs 4 0xb1a771a4a194a164)) = box21995_5_gram64_run32 := by decide +kernel

private theorem box21995_5_gram64_run : box21995_5_gram62_right.bind (run row21995Orientation.signs 36 0xb1a771a4a194a164b732a132713274b1b7817451a6b091b061b0b4609460321074baa3b8a0877385a2b3908380537053a8b2a3b2a0b2b73275327132b351b251b051325021505310) = box21995_5_gram64_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb1a771a4a194a164b732a132713274b1b7817451a6b091b061b0b4609460321074baa3b8a0877385a2b3908380537053a8b2a3b2a0b2b73275327132b351b251b051325021505310 box21995_5_gram64_run0_eq (box21995_5_gram64_run32_eq)

def box21995_5_gram64 : Tree 12 := .close 36 0xb1a771a4a194a164b732a132713274b1b7817451a6b091b061b0b4609460321074baa3b8a0877385a2b3908380537053a8b2a3b2a0b2b73275327132b351b251b051325021505310
private theorem box21995_5_gram64_checked : box21995_5_gram64.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram62_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram64_run (by decide +kernel)

def box21995_5_gram62 : Tree 12 := .split 45 0x40517385753254b1b4607385405154b1b4604051753254b1b4607385405154b1b4607491b690946090837153976276527532a3b8738598b39783a8b2753265b192b091b061b0b690b310738598b3825385b180b1b351b251b051 0 5 (189854958073026) box21995_5_gram63 box21995_5_gram64
private theorem box21995_5_gram62_checked : box21995_5_gram62.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram61_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram62_run box21995_5_gram62_left_eq box21995_5_gram62_right_eq box21995_5_gram63_checked box21995_5_gram64_checked

private def box21995_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram61_right.bind (run row21995Orientation.signs 20 0x7385978371537053b7327532713273857532b4607385753291b0b690738598b385b1b351b251b051))).map Grid.toRows)
private def box21995_5_gram65_run0 : Option (Grid 12) := box21995_5_gram65_run0Rows.map Grid.ofRows
private theorem box21995_5_gram65_run0_eq : (box21995_5_gram61_right.bind (run row21995Orientation.signs 20 0x7385978371537053b7327532713273857532b4607385753291b0b690738598b385b1b351b251b051)) = box21995_5_gram65_run0 := by decide +kernel

private theorem box21995_5_gram65_run : box21995_5_gram61_right.bind (run row21995Orientation.signs 20 0x7385978371537053b7327532713273857532b4607385753291b0b690738598b385b1b351b251b051) = box21995_5_gram65_run0 :=
  box21995_5_gram65_run0_eq

private def box21995_5_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram65_run0 0 0 0 5 (189854958073026) false).map Grid.toRows)
private def box21995_5_gram65_left : Option (Grid 12) := box21995_5_gram65_leftRows.map Grid.ofRows
private theorem box21995_5_gram65_left_eq : splitChild? row21995Orientation.signs box21995_5_gram65_run0 0 0 0 5 (189854958073026) false = box21995_5_gram65_left := by decide +kernel

private def box21995_5_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram65_run0 0 0 0 5 (189854958073026) true).map Grid.toRows)
private def box21995_5_gram65_right : Option (Grid 12) := box21995_5_gram65_rightRows.map Grid.ofRows
private theorem box21995_5_gram65_right_eq : splitChild? row21995Orientation.signs box21995_5_gram65_run0 0 0 0 5 (189854958073026) true = box21995_5_gram65_right := by decide +kernel

private def box21995_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram65_left.bind (run row21995Orientation.signs 32 0xb1a7a187a164716461b276527532713274b1b781b741a6b061b0b690b46074baa087738580b37053a8b265b2a0b2b7327532713282b17491b351b251b05197b0325021505310))).map Grid.toRows)
private def box21995_5_gram66_run0 : Option (Grid 12) := box21995_5_gram66_run0Rows.map Grid.ofRows
private theorem box21995_5_gram66_run0_eq : (box21995_5_gram65_left.bind (run row21995Orientation.signs 32 0xb1a7a187a164716461b276527532713274b1b781b741a6b061b0b690b46074baa087738580b37053a8b265b2a0b2b7327532713282b17491b351b251b05197b0325021505310)) = box21995_5_gram66_run0 := by decide +kernel

private def box21995_5_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram66_run0.bind (run row21995Orientation.signs 3 0xb1a7a187a164))).map Grid.toRows)
private def box21995_5_gram66_run32 : Option (Grid 12) := box21995_5_gram66_run32Rows.map Grid.ofRows
private theorem box21995_5_gram66_run32_eq : (box21995_5_gram66_run0.bind (run row21995Orientation.signs 3 0xb1a7a187a164)) = box21995_5_gram66_run32 := by decide +kernel

private theorem box21995_5_gram66_run : box21995_5_gram65_left.bind (run row21995Orientation.signs 35 0xb1a7a187a164716461b276527532713274b1b781b741a6b061b0b690b46074baa087738580b37053a8b265b2a0b2b7327532713282b17491b351b251b05197b0325021505310) = box21995_5_gram66_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xb1a7a187a164716461b276527532713274b1b781b741a6b061b0b690b46074baa087738580b37053a8b265b2a0b2b7327532713282b17491b351b251b05197b0325021505310 box21995_5_gram66_run0_eq (box21995_5_gram66_run32_eq)

def box21995_5_gram66 : Tree 12 := .close 35 0xb1a7a187a164716461b276527532713274b1b781b741a6b061b0b690b46074baa087738580b37053a8b265b2a0b2b7327532713282b17491b351b251b05197b0325021505310
private theorem box21995_5_gram66_checked : box21995_5_gram66.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram65_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram66_run (by decide +kernel)

private def box21995_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram65_right.bind (run row21995Orientation.signs 32 0xb471b45174515431b490946074ba4375719497839083b7327532713254b1b78197b0b460321074ba738598b38053b732753271327491b351b251b05197b0325021505310))).map Grid.toRows)
private def box21995_5_gram67_run0 : Option (Grid 12) := box21995_5_gram67_run0Rows.map Grid.ofRows
private theorem box21995_5_gram67_run0_eq : (box21995_5_gram65_right.bind (run row21995Orientation.signs 32 0xb471b45174515431b490946074ba4375719497839083b7327532713254b1b78197b0b460321074ba738598b38053b732753271327491b351b251b05197b0325021505310)) = box21995_5_gram67_run0 := by decide +kernel

private def box21995_5_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram67_run0.bind (run row21995Orientation.signs 2 0xb471b451))).map Grid.toRows)
private def box21995_5_gram67_run32 : Option (Grid 12) := box21995_5_gram67_run32Rows.map Grid.ofRows
private theorem box21995_5_gram67_run32_eq : (box21995_5_gram67_run0.bind (run row21995Orientation.signs 2 0xb471b451)) = box21995_5_gram67_run32 := by decide +kernel

private theorem box21995_5_gram67_run : box21995_5_gram65_right.bind (run row21995Orientation.signs 34 0xb471b45174515431b490946074ba4375719497839083b7327532713254b1b78197b0b460321074ba738598b38053b732753271327491b351b251b05197b0325021505310) = box21995_5_gram67_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xb471b45174515431b490946074ba4375719497839083b7327532713254b1b78197b0b460321074ba738598b38053b732753271327491b351b251b05197b0325021505310 box21995_5_gram67_run0_eq (box21995_5_gram67_run32_eq)

def box21995_5_gram67 : Tree 12 := .close 34 0xb471b45174515431b490946074ba4375719497839083b7327532713254b1b78197b0b460321074ba738598b38053b732753271327491b351b251b05197b0325021505310
private theorem box21995_5_gram67_checked : box21995_5_gram67.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram65_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram67_run (by decide +kernel)

def box21995_5_gram65 : Tree 12 := .split 20 0x7385978371537053b7327532713273857532b4607385753291b0b690738598b385b1b351b251b051 0 5 (189854958073026) box21995_5_gram66 box21995_5_gram67
private theorem box21995_5_gram65_checked : box21995_5_gram65.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram61_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram65_run box21995_5_gram65_left_eq box21995_5_gram65_right_eq box21995_5_gram66_checked box21995_5_gram67_checked

def box21995_5_gram61 : Tree 12 := .split 3 0x321021505310 1 11 (94960812876795) box21995_5_gram62 box21995_5_gram65
private theorem box21995_5_gram61_checked : box21995_5_gram61.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram60_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram61_run box21995_5_gram61_left_eq box21995_5_gram61_right_eq box21995_5_gram62_checked box21995_5_gram65_checked

private def box21995_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram60_right.bind (run row21995Orientation.signs 6 0x321082532153325021505310))).map Grid.toRows)
private def box21995_5_gram68_run0 : Option (Grid 12) := box21995_5_gram68_run0Rows.map Grid.ofRows
private theorem box21995_5_gram68_run0_eq : (box21995_5_gram60_right.bind (run row21995Orientation.signs 6 0x321082532153325021505310)) = box21995_5_gram68_run0 := by decide +kernel

private theorem box21995_5_gram68_run : box21995_5_gram60_right.bind (run row21995Orientation.signs 6 0x321082532153325021505310) = box21995_5_gram68_run0 :=
  box21995_5_gram68_run0_eq

private def box21995_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram68_run0 0 0 1 11 (94960812876795) false).map Grid.toRows)
private def box21995_5_gram68_left : Option (Grid 12) := box21995_5_gram68_leftRows.map Grid.ofRows
private theorem box21995_5_gram68_left_eq : splitChild? row21995Orientation.signs box21995_5_gram68_run0 0 0 1 11 (94960812876795) false = box21995_5_gram68_left := by decide +kernel

private def box21995_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram68_run0 0 0 1 11 (94960812876795) true).map Grid.toRows)
private def box21995_5_gram68_right : Option (Grid 12) := box21995_5_gram68_rightRows.map Grid.ofRows
private theorem box21995_5_gram68_right_eq : splitChild? row21995Orientation.signs box21995_5_gram68_run0 0 0 1 11 (94960812876795) true = box21995_5_gram68_right := by decide +kernel

private def box21995_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram68_left.bind (run row21995Orientation.signs 29 0xa3b87385753254b140b1a891b4607385a1647532409191b061b0b690a69094607385a0b39083a3b898b382538053a8b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_5_gram69_run0 : Option (Grid 12) := box21995_5_gram69_run0Rows.map Grid.ofRows
private theorem box21995_5_gram69_run0_eq : (box21995_5_gram68_left.bind (run row21995Orientation.signs 29 0xa3b87385753254b140b1a891b4607385a1647532409191b061b0b690a69094607385a0b39083a3b898b382538053a8b2a0b285b1b351b251b051)) = box21995_5_gram69_run0 := by decide +kernel

private theorem box21995_5_gram69_run : box21995_5_gram68_left.bind (run row21995Orientation.signs 29 0xa3b87385753254b140b1a891b4607385a1647532409191b061b0b690a69094607385a0b39083a3b898b382538053a8b2a0b285b1b351b251b051) = box21995_5_gram69_run0 :=
  box21995_5_gram69_run0_eq

private def box21995_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram69_run0 0 0 0 5 (200621318411082) false).map Grid.toRows)
private def box21995_5_gram69_left : Option (Grid 12) := box21995_5_gram69_leftRows.map Grid.ofRows
private theorem box21995_5_gram69_left_eq : splitChild? row21995Orientation.signs box21995_5_gram69_run0 0 0 0 5 (200621318411082) false = box21995_5_gram69_left := by decide +kernel

private def box21995_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram69_run0 0 0 0 5 (200621318411082) true).map Grid.toRows)
private def box21995_5_gram69_right : Option (Grid 12) := box21995_5_gram69_rightRows.map Grid.ofRows
private theorem box21995_5_gram69_right_eq : splitChild? row21995Orientation.signs box21995_5_gram69_run0 0 0 0 5 (200621318411082) true = box21995_5_gram69_right := by decide +kernel

private def box21995_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram69_left.bind (run row21995Orientation.signs 32 0x41baa1b881a7a18771a4a194a164a132713274b1a8917491b781a341a6b091b0b4909460321074baa3b8a1b5738598b3a5b3a2b3a0b3978390838053a8b2b7327132b3514351b251b0514051325021505310))).map Grid.toRows)
private def box21995_5_gram70_run0 : Option (Grid 12) := box21995_5_gram70_run0Rows.map Grid.ofRows
private theorem box21995_5_gram70_run0_eq : (box21995_5_gram69_left.bind (run row21995Orientation.signs 32 0x41baa1b881a7a18771a4a194a164a132713274b1a8917491b781a341a6b091b0b4909460321074baa3b8a1b5738598b3a5b3a2b3a0b3978390838053a8b2b7327132b3514351b251b0514051325021505310)) = box21995_5_gram70_run0 := by decide +kernel

private def box21995_5_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram70_run0.bind (run row21995Orientation.signs 9 0x41baa1b881a7a18771a4a194a164a1327132))).map Grid.toRows)
private def box21995_5_gram70_run32 : Option (Grid 12) := box21995_5_gram70_run32Rows.map Grid.ofRows
private theorem box21995_5_gram70_run32_eq : (box21995_5_gram70_run0.bind (run row21995Orientation.signs 9 0x41baa1b881a7a18771a4a194a164a1327132)) = box21995_5_gram70_run32 := by decide +kernel

private theorem box21995_5_gram70_run : box21995_5_gram69_left.bind (run row21995Orientation.signs 41 0x41baa1b881a7a18771a4a194a164a132713274b1a8917491b781a341a6b091b0b4909460321074baa3b8a1b5738598b3a5b3a2b3a0b3978390838053a8b2b7327132b3514351b251b0514051325021505310) = box21995_5_gram70_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0x41baa1b881a7a18771a4a194a164a132713274b1a8917491b781a341a6b091b0b4909460321074baa3b8a1b5738598b3a5b3a2b3a0b3978390838053a8b2b7327132b3514351b251b0514051325021505310 box21995_5_gram70_run0_eq (box21995_5_gram70_run32_eq)

def box21995_5_gram70 : Tree 12 := .close 41 0x41baa1b881a7a18771a4a194a164a132713274b1a8917491b781a341a6b091b0b4909460321074baa3b8a1b5738598b3a5b3a2b3a0b3978390838053a8b2b7327132b3514351b251b0514051325021505310
private theorem box21995_5_gram70_checked : box21995_5_gram70.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram69_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram70_run (by decide +kernel)

private def box21995_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram69_right.bind (run row21995Orientation.signs 32 0xa18771a4a194a1648153a132713285b174b1a8917491a34191b0a690b4909460b720321074baa3b8a1b5738598b3a5b3a2b397839083815371538053a8b2b73275327132703240b1b3514351b251b051b490b460325021505310))).map Grid.toRows)
private def box21995_5_gram71_run0 : Option (Grid 12) := box21995_5_gram71_run0Rows.map Grid.ofRows
private theorem box21995_5_gram71_run0_eq : (box21995_5_gram69_right.bind (run row21995Orientation.signs 32 0xa18771a4a194a1648153a132713285b174b1a8917491a34191b0a690b4909460b720321074baa3b8a1b5738598b3a5b3a2b397839083815371538053a8b2b73275327132703240b1b3514351b251b051b490b460325021505310)) = box21995_5_gram71_run0 := by decide +kernel

private def box21995_5_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram71_run0.bind (run row21995Orientation.signs 13 0xa18771a4a194a1648153a132713285b174b1a8917491a34191b0))).map Grid.toRows)
private def box21995_5_gram71_run32 : Option (Grid 12) := box21995_5_gram71_run32Rows.map Grid.ofRows
private theorem box21995_5_gram71_run32_eq : (box21995_5_gram71_run0.bind (run row21995Orientation.signs 13 0xa18771a4a194a1648153a132713285b174b1a8917491a34191b0)) = box21995_5_gram71_run32 := by decide +kernel

private theorem box21995_5_gram71_run : box21995_5_gram69_right.bind (run row21995Orientation.signs 45 0xa18771a4a194a1648153a132713285b174b1a8917491a34191b0a690b4909460b720321074baa3b8a1b5738598b3a5b3a2b397839083815371538053a8b2b73275327132703240b1b3514351b251b051b490b460325021505310) = box21995_5_gram71_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0xa18771a4a194a1648153a132713285b174b1a8917491a34191b0a690b4909460b720321074baa3b8a1b5738598b3a5b3a2b397839083815371538053a8b2b73275327132703240b1b3514351b251b051b490b460325021505310 box21995_5_gram71_run0_eq (box21995_5_gram71_run32_eq)

def box21995_5_gram71 : Tree 12 := .close 45 0xa18771a4a194a1648153a132713285b174b1a8917491a34191b0a690b4909460b720321074baa3b8a1b5738598b3a5b3a2b397839083815371538053a8b2b73275327132703240b1b3514351b251b051b490b460325021505310
private theorem box21995_5_gram71_checked : box21995_5_gram71.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram69_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram71_run (by decide +kernel)

def box21995_5_gram69 : Tree 12 := .split 29 0xa3b87385753254b140b1a891b4607385a1647532409191b061b0b690a69094607385a0b39083a3b898b382538053a8b2a0b285b1b351b251b051 0 5 (200621318411082) box21995_5_gram70 box21995_5_gram71
private theorem box21995_5_gram69_checked : box21995_5_gram69.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram68_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram69_run box21995_5_gram69_left_eq box21995_5_gram69_right_eq box21995_5_gram70_checked box21995_5_gram71_checked

private def box21995_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram68_right.bind (run row21995Orientation.signs 19 0xb4607385753240b1b4607385b69090837532a3b8738598b382538053a8b285b1b351b251b051))).map Grid.toRows)
private def box21995_5_gram72_run0 : Option (Grid 12) := box21995_5_gram72_run0Rows.map Grid.ofRows
private theorem box21995_5_gram72_run0_eq : (box21995_5_gram68_right.bind (run row21995Orientation.signs 19 0xb4607385753240b1b4607385b69090837532a3b8738598b382538053a8b285b1b351b251b051)) = box21995_5_gram72_run0 := by decide +kernel

private theorem box21995_5_gram72_run : box21995_5_gram68_right.bind (run row21995Orientation.signs 19 0xb4607385753240b1b4607385b69090837532a3b8738598b382538053a8b285b1b351b251b051) = box21995_5_gram72_run0 :=
  box21995_5_gram72_run0_eq

private def box21995_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram72_run0 0 0 0 5 (200621318411082) false).map Grid.toRows)
private def box21995_5_gram72_left : Option (Grid 12) := box21995_5_gram72_leftRows.map Grid.ofRows
private theorem box21995_5_gram72_left_eq : splitChild? row21995Orientation.signs box21995_5_gram72_run0 0 0 0 5 (200621318411082) false = box21995_5_gram72_left := by decide +kernel

private def box21995_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram72_run0 0 0 0 5 (200621318411082) true).map Grid.toRows)
private def box21995_5_gram72_right : Option (Grid 12) := box21995_5_gram72_rightRows.map Grid.ofRows
private theorem box21995_5_gram72_right_eq : splitChild? row21995Orientation.signs box21995_5_gram72_run0 0 0 0 5 (200621318411082) true = box21995_5_gram72_right := by decide +kernel

private def box21995_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram72_left.bind (run row21995Orientation.signs 32 0x7541753174ba71ba7385a194a164b7327532a132713254b191b061b0b690a6909460b7203210a3b87385a2b3a0b390838053a8b2a3b2a0b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram73_run0 : Option (Grid 12) := box21995_5_gram73_run0Rows.map Grid.ofRows
private theorem box21995_5_gram73_run0_eq : (box21995_5_gram72_left.bind (run row21995Orientation.signs 32 0x7541753174ba71ba7385a194a164b7327532a132713254b191b061b0b690a6909460b7203210a3b87385a2b3a0b390838053a8b2a3b2a0b27532b351b251b051325021505310)) = box21995_5_gram73_run0 := by decide +kernel

private def box21995_5_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram73_run0.bind (run row21995Orientation.signs 3 0x7541753174ba))).map Grid.toRows)
private def box21995_5_gram73_run32 : Option (Grid 12) := box21995_5_gram73_run32Rows.map Grid.ofRows
private theorem box21995_5_gram73_run32_eq : (box21995_5_gram73_run0.bind (run row21995Orientation.signs 3 0x7541753174ba)) = box21995_5_gram73_run32 := by decide +kernel

private theorem box21995_5_gram73_run : box21995_5_gram72_left.bind (run row21995Orientation.signs 35 0x7541753174ba71ba7385a194a164b7327532a132713254b191b061b0b690a6909460b7203210a3b87385a2b3a0b390838053a8b2a3b2a0b27532b351b251b051325021505310) = box21995_5_gram73_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x7541753174ba71ba7385a194a164b7327532a132713254b191b061b0b690a6909460b7203210a3b87385a2b3a0b390838053a8b2a3b2a0b27532b351b251b051325021505310 box21995_5_gram73_run0_eq (box21995_5_gram73_run32_eq)

def box21995_5_gram73 : Tree 12 := .close 35 0x7541753174ba71ba7385a194a164b7327532a132713254b191b061b0b690a6909460b7203210a3b87385a2b3a0b390838053a8b2a3b2a0b27532b351b251b051325021505310
private theorem box21995_5_gram73_checked : box21995_5_gram73.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram72_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram73_run (by decide +kernel)

private def box21995_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram72_right.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164b732a132713274b1749191b0a6909460b720321074ba97b8a3b87385a2b3a0b390838053a8b2a3b261b2a0b2b7327532713240b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram74_run0 : Option (Grid 12) := box21995_5_gram74_run0Rows.map Grid.ofRows
private theorem box21995_5_gram74_run0_eq : (box21995_5_gram72_right.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164b732a132713274b1749191b0a6909460b720321074ba97b8a3b87385a2b3a0b390838053a8b2a3b261b2a0b2b7327532713240b1b351b251b051325021505310)) = box21995_5_gram74_run0 := by decide +kernel

private def box21995_5_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram74_run0.bind (run row21995Orientation.signs 5 0xb1a7a18771a4a194a164))).map Grid.toRows)
private def box21995_5_gram74_run32 : Option (Grid 12) := box21995_5_gram74_run32Rows.map Grid.ofRows
private theorem box21995_5_gram74_run32_eq : (box21995_5_gram74_run0.bind (run row21995Orientation.signs 5 0xb1a7a18771a4a194a164)) = box21995_5_gram74_run32 := by decide +kernel

private theorem box21995_5_gram74_run : box21995_5_gram72_right.bind (run row21995Orientation.signs 37 0xb1a7a18771a4a194a164b732a132713274b1749191b0a6909460b720321074ba97b8a3b87385a2b3a0b390838053a8b2a3b261b2a0b2b7327532713240b1b351b251b051325021505310) = box21995_5_gram74_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0xb1a7a18771a4a194a164b732a132713274b1749191b0a6909460b720321074ba97b8a3b87385a2b3a0b390838053a8b2a3b261b2a0b2b7327532713240b1b351b251b051325021505310 box21995_5_gram74_run0_eq (box21995_5_gram74_run32_eq)

def box21995_5_gram74 : Tree 12 := .close 37 0xb1a7a18771a4a194a164b732a132713274b1749191b0a6909460b720321074ba97b8a3b87385a2b3a0b390838053a8b2a3b261b2a0b2b7327532713240b1b351b251b051325021505310
private theorem box21995_5_gram74_checked : box21995_5_gram74.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram72_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram74_run (by decide +kernel)

def box21995_5_gram72 : Tree 12 := .split 19 0xb4607385753240b1b4607385b69090837532a3b8738598b382538053a8b285b1b351b251b051 0 5 (200621318411082) box21995_5_gram73 box21995_5_gram74
private theorem box21995_5_gram72_checked : box21995_5_gram72.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram68_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram72_run box21995_5_gram72_left_eq box21995_5_gram72_right_eq box21995_5_gram73_checked box21995_5_gram74_checked

def box21995_5_gram68 : Tree 12 := .split 6 0x321082532153325021505310 1 11 (94960812876795) box21995_5_gram69 box21995_5_gram72
private theorem box21995_5_gram68_checked : box21995_5_gram68.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram60_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram68_run box21995_5_gram68_left_eq box21995_5_gram68_right_eq box21995_5_gram69_checked box21995_5_gram72_checked

def box21995_5_gram60 : Tree 12 := .split 0 0x0 0 5 (195238138242054) box21995_5_gram61 box21995_5_gram68
theorem box21995_5_gram60_checked : box21995_5_gram60.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram60_run box21995_5_gram60_left_eq box21995_5_gram60_right_eq box21995_5_gram61_checked box21995_5_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
