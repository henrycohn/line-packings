module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.Bounds

/-! # Gram checks for row 8141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram40_right.bind (run row8141Orientation.signs 4 0x7240b19740717031))).map Grid.toRows)
private def box8141_12_gram64_run0 : Option (Grid 12) := box8141_12_gram64_run0Rows.map Grid.ofRows
private theorem box8141_12_gram64_run0_eq : (box8141_12_gram40_right.bind (run row8141Orientation.signs 4 0x7240b19740717031)) = box8141_12_gram64_run0 := by decide +kernel

private theorem box8141_12_gram64_run : box8141_12_gram40_right.bind (run row8141Orientation.signs 4 0x7240b19740717031) = box8141_12_gram64_run0 :=
  box8141_12_gram64_run0_eq

private def box8141_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram64_run0 0 0 1 9 (143023359605661) false).map Grid.toRows)
private def box8141_12_gram64_left : Option (Grid 12) := box8141_12_gram64_leftRows.map Grid.ofRows
private theorem box8141_12_gram64_left_eq : splitChild? row8141Orientation.signs box8141_12_gram64_run0 0 0 1 9 (143023359605661) false = box8141_12_gram64_left := by decide +kernel

private def box8141_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram64_run0 0 0 1 9 (143023359605661) true).map Grid.toRows)
private def box8141_12_gram64_right : Option (Grid 12) := box8141_12_gram64_rightRows.map Grid.ofRows
private theorem box8141_12_gram64_right_eq : splitChild? row8141Orientation.signs box8141_12_gram64_run0 0 0 1 9 (143023359605661) true = box8141_12_gram64_right := by decide +kernel

private def box8141_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram64_left.bind (run row8141Orientation.signs 6 0xb2a5a28582b6b27676b1b194))).map Grid.toRows)
private def box8141_12_gram65_run0 : Option (Grid 12) := box8141_12_gram65_run0Rows.map Grid.ofRows
private theorem box8141_12_gram65_run0_eq : (box8141_12_gram64_left.bind (run row8141Orientation.signs 6 0xb2a5a28582b6b27676b1b194)) = box8141_12_gram65_run0 := by decide +kernel

private theorem box8141_12_gram65_run : box8141_12_gram64_left.bind (run row8141Orientation.signs 6 0xb2a5a28582b6b27676b1b194) = box8141_12_gram65_run0 :=
  box8141_12_gram65_run0_eq

private def box8141_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram65_run0 0 0 1 7 (63308658828608) false).map Grid.toRows)
private def box8141_12_gram65_left : Option (Grid 12) := box8141_12_gram65_leftRows.map Grid.ofRows
private theorem box8141_12_gram65_left_eq : splitChild? row8141Orientation.signs box8141_12_gram65_run0 0 0 1 7 (63308658828608) false = box8141_12_gram65_left := by decide +kernel

private def box8141_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram65_run0 0 0 1 7 (63308658828608) true).map Grid.toRows)
private def box8141_12_gram65_right : Option (Grid 12) := box8141_12_gram65_rightRows.map Grid.ofRows
private theorem box8141_12_gram65_right_eq : splitChild? row8141Orientation.signs box8141_12_gram65_run0 0 0 1 7 (63308658828608) true = box8141_12_gram65_right := by decide +kernel

private def box8141_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram65_left.bind (run row8141Orientation.signs 6 0x72402140b062607140717031))).map Grid.toRows)
private def box8141_12_gram66_run0 : Option (Grid 12) := box8141_12_gram66_run0Rows.map Grid.ofRows
private theorem box8141_12_gram66_run0_eq : (box8141_12_gram65_left.bind (run row8141Orientation.signs 6 0x72402140b062607140717031)) = box8141_12_gram66_run0 := by decide +kernel

private theorem box8141_12_gram66_run : box8141_12_gram65_left.bind (run row8141Orientation.signs 6 0x72402140b062607140717031) = box8141_12_gram66_run0 :=
  box8141_12_gram66_run0_eq

private def box8141_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram66_run0 0 0 1 9 (132913866736456) false).map Grid.toRows)
private def box8141_12_gram66_left : Option (Grid 12) := box8141_12_gram66_leftRows.map Grid.ofRows
private theorem box8141_12_gram66_left_eq : splitChild? row8141Orientation.signs box8141_12_gram66_run0 0 0 1 9 (132913866736456) false = box8141_12_gram66_left := by decide +kernel

private def box8141_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram66_run0 0 0 1 9 (132913866736456) true).map Grid.toRows)
private def box8141_12_gram66_right : Option (Grid 12) := box8141_12_gram66_rightRows.map Grid.ofRows
private theorem box8141_12_gram66_right_eq : splitChild? row8141Orientation.signs box8141_12_gram66_run0 0 0 1 9 (132913866736456) true = box8141_12_gram66_right := by decide +kernel

private def box8141_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram66_left.bind (run row8141Orientation.signs 32 0x519896b761949864816496b176b196b7619476b196b78196619476b1b37096b7b17376b1b071b321217051b9b197b194b47172b6b496b2a5a285b19496b782b6b496b276806276b196b7b17376b1b370b097b173b0719041b3703240b1734371b0714071b370b198b0979674817474919041))).map Grid.toRows)
private def box8141_12_gram67_run0 : Option (Grid 12) := box8141_12_gram67_run0Rows.map Grid.ofRows
private theorem box8141_12_gram67_run0_eq : (box8141_12_gram66_left.bind (run row8141Orientation.signs 32 0x519896b761949864816496b176b196b7619476b196b78196619476b1b37096b7b17376b1b071b321217051b9b197b194b47172b6b496b2a5a285b19496b782b6b496b276806276b196b7b17376b1b370b097b173b0719041b3703240b1734371b0714071b370b198b0979674817474919041)) = box8141_12_gram67_run0 := by decide +kernel

private def box8141_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram67_run0.bind (run row8141Orientation.signs 25 0x519896b761949864816496b176b196b7619476b196b78196619476b1b37096b7b17376b1b071b321217051b9b197b194b471))).map Grid.toRows)
private def box8141_12_gram67_run32 : Option (Grid 12) := box8141_12_gram67_run32Rows.map Grid.ofRows
private theorem box8141_12_gram67_run32_eq : (box8141_12_gram67_run0.bind (run row8141Orientation.signs 25 0x519896b761949864816496b176b196b7619476b196b78196619476b1b37096b7b17376b1b071b321217051b9b197b194b471)) = box8141_12_gram67_run32 := by decide +kernel

private theorem box8141_12_gram67_run : box8141_12_gram66_left.bind (run row8141Orientation.signs 57 0x519896b761949864816496b176b196b7619476b196b78196619476b1b37096b7b17376b1b071b321217051b9b197b194b47172b6b496b2a5a285b19496b782b6b496b276806276b196b7b17376b1b370b097b173b0719041b3703240b1734371b0714071b370b198b0979674817474919041) = box8141_12_gram67_run32 :=
  run_from_eq row8141Orientation.signs 32 25 0x519896b761949864816496b176b196b7619476b196b78196619476b1b37096b7b17376b1b071b321217051b9b197b194b47172b6b496b2a5a285b19496b782b6b496b276806276b196b7b17376b1b370b097b173b0719041b3703240b1734371b0714071b370b198b0979674817474919041 box8141_12_gram67_run0_eq (box8141_12_gram67_run32_eq)

private def box8141_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram67_run32 0 0 1 7 (57188575937916) false).map Grid.toRows)
private def box8141_12_gram67_left : Option (Grid 12) := box8141_12_gram67_leftRows.map Grid.ofRows
private theorem box8141_12_gram67_left_eq : splitChild? row8141Orientation.signs box8141_12_gram67_run32 0 0 1 7 (57188575937916) false = box8141_12_gram67_left := by decide +kernel

private def box8141_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram67_run32 0 0 1 7 (57188575937916) true).map Grid.toRows)
private def box8141_12_gram67_right : Option (Grid 12) := box8141_12_gram67_rightRows.map Grid.ofRows
private theorem box8141_12_gram67_right_eq : splitChild? row8141Orientation.signs box8141_12_gram67_run32 0 0 1 7 (57188575937916) true = box8141_12_gram67_right := by decide +kernel

private def box8141_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram67_left.bind (run row8141Orientation.signs 32 0xb29792b672b6b276b2a592a5a2959263a9b16371a27121707240324076b9a9b8a1b8b59896b793b763b7b197a1b5a18461749864b173769174919671b371437140717031))).map Grid.toRows)
private def box8141_12_gram68_run0 : Option (Grid 12) := box8141_12_gram68_run0Rows.map Grid.ofRows
private theorem box8141_12_gram68_run0_eq : (box8141_12_gram67_left.bind (run row8141Orientation.signs 32 0xb29792b672b6b276b2a592a5a2959263a9b16371a27121707240324076b9a9b8a1b8b59896b793b763b7b197a1b5a18461749864b173769174919671b371437140717031)) = box8141_12_gram68_run0 := by decide +kernel

private def box8141_12_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram68_run0.bind (run row8141Orientation.signs 2 0xb29792b6))).map Grid.toRows)
private def box8141_12_gram68_run32 : Option (Grid 12) := box8141_12_gram68_run32Rows.map Grid.ofRows
private theorem box8141_12_gram68_run32_eq : (box8141_12_gram68_run0.bind (run row8141Orientation.signs 2 0xb29792b6)) = box8141_12_gram68_run32 := by decide +kernel

private theorem box8141_12_gram68_run : box8141_12_gram67_left.bind (run row8141Orientation.signs 34 0xb29792b672b6b276b2a592a5a2959263a9b16371a27121707240324076b9a9b8a1b8b59896b793b763b7b197a1b5a18461749864b173769174919671b371437140717031) = box8141_12_gram68_run32 :=
  run_from_eq row8141Orientation.signs 32 2 0xb29792b672b6b276b2a592a5a2959263a9b16371a27121707240324076b9a9b8a1b8b59896b793b763b7b197a1b5a18461749864b173769174919671b371437140717031 box8141_12_gram68_run0_eq (box8141_12_gram68_run32_eq)

def box8141_12_gram68 : Tree 12 := .close 34 0xb29792b672b6b276b2a592a5a2959263a9b16371a27121707240324076b9a9b8a1b8b59896b793b763b7b197a1b5a18461749864b173769174919671b371437140717031
private theorem box8141_12_gram68_checked : box8141_12_gram68.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram68_run (by decide +kernel)

private def box8141_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram67_right.bind (run row8141Orientation.signs 32 0xa684a671a470a170a1b8a48661748164a073a05276b1a671a371a271407121707240a1b85098b197a1b5a18461748164b17380625062749180919071607140717031))).map Grid.toRows)
private def box8141_12_gram69_run0 : Option (Grid 12) := box8141_12_gram69_run0Rows.map Grid.ofRows
private theorem box8141_12_gram69_run0_eq : (box8141_12_gram67_right.bind (run row8141Orientation.signs 32 0xa684a671a470a170a1b8a48661748164a073a05276b1a671a371a271407121707240a1b85098b197a1b5a18461748164b17380625062749180919071607140717031)) = box8141_12_gram69_run0 := by decide +kernel

private def box8141_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram69_run0.bind (run row8141Orientation.signs 1 0xa684))).map Grid.toRows)
private def box8141_12_gram69_run32 : Option (Grid 12) := box8141_12_gram69_run32Rows.map Grid.ofRows
private theorem box8141_12_gram69_run32_eq : (box8141_12_gram69_run0.bind (run row8141Orientation.signs 1 0xa684)) = box8141_12_gram69_run32 := by decide +kernel

private theorem box8141_12_gram69_run : box8141_12_gram67_right.bind (run row8141Orientation.signs 33 0xa684a671a470a170a1b8a48661748164a073a05276b1a671a371a271407121707240a1b85098b197a1b5a18461748164b17380625062749180919071607140717031) = box8141_12_gram69_run32 :=
  run_from_eq row8141Orientation.signs 32 1 0xa684a671a470a170a1b8a48661748164a073a05276b1a671a371a271407121707240a1b85098b197a1b5a18461748164b17380625062749180919071607140717031 box8141_12_gram69_run0_eq (box8141_12_gram69_run32_eq)

def box8141_12_gram69 : Tree 12 := .close 33 0xa684a671a470a170a1b8a48661748164a073a05276b1a671a371a271407121707240a1b85098b197a1b5a18461748164b17380625062749180919071607140717031
private theorem box8141_12_gram69_checked : box8141_12_gram69.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram69_run (by decide +kernel)

def box8141_12_gram67 : Tree 12 := .split 57 0x519896b761949864816496b176b196b7619476b196b78196619476b1b37096b7b17376b1b071b321217051b9b197b194b47172b6b496b2a5a285b19496b782b6b496b276806276b196b7b17376b1b370b097b173b0719041b3703240b1734371b0714071b370b198b0979674817474919041 1 7 (57188575937916) box8141_12_gram68 box8141_12_gram69
private theorem box8141_12_gram67_checked : box8141_12_gram67.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram67_run box8141_12_gram67_left_eq box8141_12_gram67_right_eq box8141_12_gram68_checked box8141_12_gram69_checked

private def box8141_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram66_right.bind (run row8141Orientation.signs 9 0xb194b471b49696b776b1b194b470b071b197))).map Grid.toRows)
private def box8141_12_gram70_run0 : Option (Grid 12) := box8141_12_gram70_run0Rows.map Grid.ofRows
private theorem box8141_12_gram70_run0_eq : (box8141_12_gram66_right.bind (run row8141Orientation.signs 9 0xb194b471b49696b776b1b194b470b071b197)) = box8141_12_gram70_run0 := by decide +kernel

private theorem box8141_12_gram70_run : box8141_12_gram66_right.bind (run row8141Orientation.signs 9 0xb194b471b49696b776b1b194b470b071b197) = box8141_12_gram70_run0 :=
  box8141_12_gram70_run0_eq

private def box8141_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram70_run0 0 0 1 7 (57188575937916) false).map Grid.toRows)
private def box8141_12_gram70_left : Option (Grid 12) := box8141_12_gram70_leftRows.map Grid.ofRows
private theorem box8141_12_gram70_left_eq : splitChild? row8141Orientation.signs box8141_12_gram70_run0 0 0 1 7 (57188575937916) false = box8141_12_gram70_left := by decide +kernel

private def box8141_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram70_run0 0 0 1 7 (57188575937916) true).map Grid.toRows)
private def box8141_12_gram70_right : Option (Grid 12) := box8141_12_gram70_rightRows.map Grid.ofRows
private theorem box8141_12_gram70_right_eq : splitChild? row8141Orientation.signs box8141_12_gram70_run0 0 0 1 7 (57188575937916) true = box8141_12_gram70_right := by decide +kernel

private def box8141_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram70_left.bind (run row8141Orientation.signs 32 0x764276b172b14271b2617421217072b6b2a5a295b162a2719241217072b6b2a5a271a1b551b2217072b6b2a5a28582b6b27676b1724051b8b197b194b47140717031))).map Grid.toRows)
private def box8141_12_gram71_run0 : Option (Grid 12) := box8141_12_gram71_run0Rows.map Grid.ofRows
private theorem box8141_12_gram71_run0_eq : (box8141_12_gram70_left.bind (run row8141Orientation.signs 32 0x764276b172b14271b2617421217072b6b2a5a295b162a2719241217072b6b2a5a271a1b551b2217072b6b2a5a28582b6b27676b1724051b8b197b194b47140717031)) = box8141_12_gram71_run0 := by decide +kernel

private def box8141_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram71_run0.bind (run row8141Orientation.signs 1 0x7642))).map Grid.toRows)
private def box8141_12_gram71_run32 : Option (Grid 12) := box8141_12_gram71_run32Rows.map Grid.ofRows
private theorem box8141_12_gram71_run32_eq : (box8141_12_gram71_run0.bind (run row8141Orientation.signs 1 0x7642)) = box8141_12_gram71_run32 := by decide +kernel

private theorem box8141_12_gram71_run : box8141_12_gram70_left.bind (run row8141Orientation.signs 33 0x764276b172b14271b2617421217072b6b2a5a295b162a2719241217072b6b2a5a271a1b551b2217072b6b2a5a28582b6b27676b1724051b8b197b194b47140717031) = box8141_12_gram71_run32 :=
  run_from_eq row8141Orientation.signs 32 1 0x764276b172b14271b2617421217072b6b2a5a295b162a2719241217072b6b2a5a271a1b551b2217072b6b2a5a28582b6b27676b1724051b8b197b194b47140717031 box8141_12_gram71_run0_eq (box8141_12_gram71_run32_eq)

def box8141_12_gram71 : Tree 12 := .close 33 0x764276b172b14271b2617421217072b6b2a5a295b162a2719241217072b6b2a5a271a1b551b2217072b6b2a5a28582b6b27676b1724051b8b197b194b47140717031
private theorem box8141_12_gram71_checked : box8141_12_gram71.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram71_run (by decide +kernel)

private def box8141_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram70_right.bind (run row8141Orientation.signs 26 0x219551b2b2619241217072b6b2a5a271a1b551b2217072b6b276b2a5a28576b1724051b8b19782b6b276b19476b1b47140717031))).map Grid.toRows)
private def box8141_12_gram72_run0 : Option (Grid 12) := box8141_12_gram72_run0Rows.map Grid.ofRows
private theorem box8141_12_gram72_run0_eq : (box8141_12_gram70_right.bind (run row8141Orientation.signs 26 0x219551b2b2619241217072b6b2a5a271a1b551b2217072b6b276b2a5a28576b1724051b8b19782b6b276b19476b1b47140717031)) = box8141_12_gram72_run0 := by decide +kernel

private theorem box8141_12_gram72_run : box8141_12_gram70_right.bind (run row8141Orientation.signs 26 0x219551b2b2619241217072b6b2a5a271a1b551b2217072b6b276b2a5a28576b1724051b8b19782b6b276b19476b1b47140717031) = box8141_12_gram72_run0 :=
  box8141_12_gram72_run0_eq

def box8141_12_gram72 : Tree 12 := .close 26 0x219551b2b2619241217072b6b2a5a271a1b551b2217072b6b276b2a5a28576b1724051b8b19782b6b276b19476b1b47140717031
private theorem box8141_12_gram72_checked : box8141_12_gram72.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram72_run (by decide +kernel)

def box8141_12_gram70 : Tree 12 := .split 9 0xb194b471b49696b776b1b194b470b071b197 1 7 (57188575937916) box8141_12_gram71 box8141_12_gram72
private theorem box8141_12_gram70_checked : box8141_12_gram70.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram70_run box8141_12_gram70_left_eq box8141_12_gram70_right_eq box8141_12_gram71_checked box8141_12_gram72_checked

def box8141_12_gram66 : Tree 12 := .split 6 0x72402140b062607140717031 1 9 (132913866736456) box8141_12_gram67 box8141_12_gram70
private theorem box8141_12_gram66_checked : box8141_12_gram66.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram65_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram66_run box8141_12_gram66_left_eq box8141_12_gram66_right_eq box8141_12_gram67_checked box8141_12_gram70_checked

private def box8141_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram65_right.bind (run row8141Orientation.signs 13 0xb071b173b370b071b194b470b0712140b197b062607140717031))).map Grid.toRows)
private def box8141_12_gram73_run0 : Option (Grid 12) := box8141_12_gram73_run0Rows.map Grid.ofRows
private theorem box8141_12_gram73_run0_eq : (box8141_12_gram65_right.bind (run row8141Orientation.signs 13 0xb071b173b370b071b194b470b0712140b197b062607140717031)) = box8141_12_gram73_run0 := by decide +kernel

private theorem box8141_12_gram73_run : box8141_12_gram65_right.bind (run row8141Orientation.signs 13 0xb071b173b370b071b194b470b0712140b197b062607140717031) = box8141_12_gram73_run0 :=
  box8141_12_gram73_run0_eq

private def box8141_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram73_run0 0 0 1 9 (132913866736456) false).map Grid.toRows)
private def box8141_12_gram73_left : Option (Grid 12) := box8141_12_gram73_leftRows.map Grid.ofRows
private theorem box8141_12_gram73_left_eq : splitChild? row8141Orientation.signs box8141_12_gram73_run0 0 0 1 9 (132913866736456) false = box8141_12_gram73_left := by decide +kernel

private def box8141_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram73_run0 0 0 1 9 (132913866736456) true).map Grid.toRows)
private def box8141_12_gram73_right : Option (Grid 12) := box8141_12_gram73_rightRows.map Grid.ofRows
private theorem box8141_12_gram73_right_eq : splitChild? row8141Orientation.signs box8141_12_gram73_run0 0 0 1 9 (132913866736456) true = box8141_12_gram73_right := by decide +kernel

private def box8141_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram73_left.bind (run row8141Orientation.signs 21 0x96b78196619476b196b7b19476b1b47151b8b1946194b173b471b37096b7b071b19476b1b471b194b470))).map Grid.toRows)
private def box8141_12_gram74_run0 : Option (Grid 12) := box8141_12_gram74_run0Rows.map Grid.ofRows
private theorem box8141_12_gram74_run0_eq : (box8141_12_gram73_left.bind (run row8141Orientation.signs 21 0x96b78196619476b196b7b19476b1b47151b8b1946194b173b471b37096b7b071b19476b1b471b194b470)) = box8141_12_gram74_run0 := by decide +kernel

private theorem box8141_12_gram74_run : box8141_12_gram73_left.bind (run row8141Orientation.signs 21 0x96b78196619476b196b7b19476b1b47151b8b1946194b173b471b37096b7b071b19476b1b471b194b470) = box8141_12_gram74_run0 :=
  box8141_12_gram74_run0_eq

private def box8141_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram74_run0 0 0 1 7 (69428741719300) false).map Grid.toRows)
private def box8141_12_gram74_left : Option (Grid 12) := box8141_12_gram74_leftRows.map Grid.ofRows
private theorem box8141_12_gram74_left_eq : splitChild? row8141Orientation.signs box8141_12_gram74_run0 0 0 1 7 (69428741719300) false = box8141_12_gram74_left := by decide +kernel

private def box8141_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram74_run0 0 0 1 7 (69428741719300) true).map Grid.toRows)
private def box8141_12_gram74_right : Option (Grid 12) := box8141_12_gram74_rightRows.map Grid.ofRows
private theorem box8141_12_gram74_right_eq : splitChild? row8141Orientation.signs box8141_12_gram74_run0 0 0 1 7 (69428741719300) true = box8141_12_gram74_right := by decide +kernel

private def box8141_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram74_left.bind (run row8141Orientation.signs 32 0x721072b6b2a5a295219551b2b162a271b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271217072b6b2a5a271217072b6b2a5a271217072b6a1b5b2a5a285519882b6b276816476b172406194b17340717031))).map Grid.toRows)
private def box8141_12_gram75_run0 : Option (Grid 12) := box8141_12_gram75_run0Rows.map Grid.ofRows
private theorem box8141_12_gram75_run0_eq : (box8141_12_gram74_left.bind (run row8141Orientation.signs 32 0x721072b6b2a5a295219551b2b162a271b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271217072b6b2a5a271217072b6b2a5a271217072b6a1b5b2a5a285519882b6b276816476b172406194b17340717031)) = box8141_12_gram75_run0 := by decide +kernel

private def box8141_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram75_run0.bind (run row8141Orientation.signs 11 0x721072b6b2a5a295219551b2b162a271b26192412170))).map Grid.toRows)
private def box8141_12_gram75_run32 : Option (Grid 12) := box8141_12_gram75_run32Rows.map Grid.ofRows
private theorem box8141_12_gram75_run32_eq : (box8141_12_gram75_run0.bind (run row8141Orientation.signs 11 0x721072b6b2a5a295219551b2b162a271b26192412170)) = box8141_12_gram75_run32 := by decide +kernel

private theorem box8141_12_gram75_run : box8141_12_gram74_left.bind (run row8141Orientation.signs 43 0x721072b6b2a5a295219551b2b162a271b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271217072b6b2a5a271217072b6b2a5a271217072b6a1b5b2a5a285519882b6b276816476b172406194b17340717031) = box8141_12_gram75_run32 :=
  run_from_eq row8141Orientation.signs 32 11 0x721072b6b2a5a295219551b2b162a271b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271217072b6b2a5a271217072b6b2a5a271217072b6a1b5b2a5a285519882b6b276816476b172406194b17340717031 box8141_12_gram75_run0_eq (box8141_12_gram75_run32_eq)

def box8141_12_gram75 : Tree 12 := .close 43 0x721072b6b2a5a295219551b2b162a271b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271217072b6b2a5a271217072b6b2a5a271217072b6a1b5b2a5a285519882b6b276816476b172406194b17340717031
private theorem box8141_12_gram75_checked : box8141_12_gram75.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram75_run (by decide +kernel)

private def box8141_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram74_right.bind (run row8141Orientation.signs 32 0xa572a271217075207210a1b872b6a1b5b2a52195a1b251b2b162a271b26192415190217090b772b6b2a5b0625062a2716071217072b6b2a576b1a271217072b6a1b5b2a5a2712170519872b6a1b5b2a58164a271217050b8519872b6a1b5b2a5a28561948164519896b782b6b2766194816476b18091b071724096b790b7b197b1946194806276b1b4719071607140717031))).map Grid.toRows)
private def box8141_12_gram76_run0 : Option (Grid 12) := box8141_12_gram76_run0Rows.map Grid.ofRows
private theorem box8141_12_gram76_run0_eq : (box8141_12_gram74_right.bind (run row8141Orientation.signs 32 0xa572a271217075207210a1b872b6a1b5b2a52195a1b251b2b162a271b26192415190217090b772b6b2a5b0625062a2716071217072b6b2a576b1a271217072b6a1b5b2a5a2712170519872b6a1b5b2a58164a271217050b8519872b6a1b5b2a5a28561948164519896b782b6b2766194816476b18091b071724096b790b7b197b1946194806276b1b4719071607140717031)) = box8141_12_gram76_run0 := by decide +kernel

private def box8141_12_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram76_run0.bind (run row8141Orientation.signs 32 0xa572a271217075207210a1b872b6a1b5b2a52195a1b251b2b162a271b26192415190217090b772b6b2a5b0625062a2716071217072b6b2a576b1a271217072b6a1b5b2a5a2712170519872b6a1b5b2a58164))).map Grid.toRows)
private def box8141_12_gram76_run32 : Option (Grid 12) := box8141_12_gram76_run32Rows.map Grid.ofRows
private theorem box8141_12_gram76_run32_eq : (box8141_12_gram76_run0.bind (run row8141Orientation.signs 32 0xa572a271217075207210a1b872b6a1b5b2a52195a1b251b2b162a271b26192415190217090b772b6b2a5b0625062a2716071217072b6b2a576b1a271217072b6a1b5b2a5a2712170519872b6a1b5b2a58164)) = box8141_12_gram76_run32 := by decide +kernel

private def box8141_12_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram76_run32.bind (run row8141Orientation.signs 9 0xa572a271217075207210a1b872b6a1b5b2a5))).map Grid.toRows)
private def box8141_12_gram76_run64 : Option (Grid 12) := box8141_12_gram76_run64Rows.map Grid.ofRows
private theorem box8141_12_gram76_run64_eq : (box8141_12_gram76_run32.bind (run row8141Orientation.signs 9 0xa572a271217075207210a1b872b6a1b5b2a5)) = box8141_12_gram76_run64 := by decide +kernel

private theorem box8141_12_gram76_run : box8141_12_gram74_right.bind (run row8141Orientation.signs 73 0xa572a271217075207210a1b872b6a1b5b2a52195a1b251b2b162a271b26192415190217090b772b6b2a5b0625062a2716071217072b6b2a576b1a271217072b6a1b5b2a5a2712170519872b6a1b5b2a58164a271217050b8519872b6a1b5b2a5a28561948164519896b782b6b2766194816476b18091b071724096b790b7b197b1946194806276b1b4719071607140717031) = box8141_12_gram76_run64 :=
  run_from_eq row8141Orientation.signs 32 41 0xa572a271217075207210a1b872b6a1b5b2a52195a1b251b2b162a271b26192415190217090b772b6b2a5b0625062a2716071217072b6b2a576b1a271217072b6a1b5b2a5a2712170519872b6a1b5b2a58164a271217050b8519872b6a1b5b2a5a28561948164519896b782b6b2766194816476b18091b071724096b790b7b197b1946194806276b1b4719071607140717031 box8141_12_gram76_run0_eq (run_from_eq row8141Orientation.signs 32 9 0xa572a271217075207210a1b872b6a1b5b2a52195a1b251b2b162a271b26192415190217090b772b6b2a5b0625062a2716071217072b6b2a576b1a271217072b6a1b5b2a5a2712170519872b6a1b5b2a58164 box8141_12_gram76_run32_eq (box8141_12_gram76_run64_eq))

def box8141_12_gram76 : Tree 12 := .close 73 0xa572a271217075207210a1b872b6a1b5b2a52195a1b251b2b162a271b26192415190217090b772b6b2a5b0625062a2716071217072b6b2a576b1a271217072b6a1b5b2a5a2712170519872b6a1b5b2a58164a271217050b8519872b6a1b5b2a5a28561948164519896b782b6b2766194816476b18091b071724096b790b7b197b1946194806276b1b4719071607140717031
private theorem box8141_12_gram76_checked : box8141_12_gram76.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram76_run (by decide +kernel)

def box8141_12_gram74 : Tree 12 := .split 21 0x96b78196619476b196b7b19476b1b47151b8b1946194b173b471b37096b7b071b19476b1b471b194b470 1 7 (69428741719300) box8141_12_gram75 box8141_12_gram76
private theorem box8141_12_gram74_checked : box8141_12_gram74.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram74_run box8141_12_gram74_left_eq box8141_12_gram74_right_eq box8141_12_gram75_checked box8141_12_gram76_checked

private def box8141_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram73_right.bind (run row8141Orientation.signs 20 0x72b6b2a5a28561948062607196b782b6b27676b17240b1944071b47081b951b8b197b09774919071))).map Grid.toRows)
private def box8141_12_gram77_run0 : Option (Grid 12) := box8141_12_gram77_run0Rows.map Grid.ofRows
private theorem box8141_12_gram77_run0_eq : (box8141_12_gram73_right.bind (run row8141Orientation.signs 20 0x72b6b2a5a28561948062607196b782b6b27676b17240b1944071b47081b951b8b197b09774919071)) = box8141_12_gram77_run0 := by decide +kernel

private theorem box8141_12_gram77_run : box8141_12_gram73_right.bind (run row8141Orientation.signs 20 0x72b6b2a5a28561948062607196b782b6b27676b17240b1944071b47081b951b8b197b09774919071) = box8141_12_gram77_run0 :=
  box8141_12_gram77_run0_eq

private def box8141_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram77_run0 0 0 1 7 (69428741719300) false).map Grid.toRows)
private def box8141_12_gram77_left : Option (Grid 12) := box8141_12_gram77_leftRows.map Grid.ofRows
private theorem box8141_12_gram77_left_eq : splitChild? row8141Orientation.signs box8141_12_gram77_run0 0 0 1 7 (69428741719300) false = box8141_12_gram77_left := by decide +kernel

private def box8141_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram77_run0 0 0 1 7 (69428741719300) true).map Grid.toRows)
private def box8141_12_gram77_right : Option (Grid 12) := box8141_12_gram77_rightRows.map Grid.ofRows
private theorem box8141_12_gram77_right_eq : splitChild? row8141Orientation.signs box8141_12_gram77_run0 0 0 1 7 (69428741719300) true = box8141_12_gram77_right := by decide +kernel

private def box8141_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram77_left.bind (run row8141Orientation.signs 31 0x219551b2b261924151902170724072b6b2a550625091a2716071407151902170724051b850b890b7b197a1b5506276b174918091b0719071607140717031))).map Grid.toRows)
private def box8141_12_gram78_run0 : Option (Grid 12) := box8141_12_gram78_run0Rows.map Grid.ofRows
private theorem box8141_12_gram78_run0_eq : (box8141_12_gram77_left.bind (run row8141Orientation.signs 31 0x219551b2b261924151902170724072b6b2a550625091a2716071407151902170724051b850b890b7b197a1b5506276b174918091b0719071607140717031)) = box8141_12_gram78_run0 := by decide +kernel

private theorem box8141_12_gram78_run : box8141_12_gram77_left.bind (run row8141Orientation.signs 31 0x219551b2b261924151902170724072b6b2a550625091a2716071407151902170724051b850b890b7b197a1b5506276b174918091b0719071607140717031) = box8141_12_gram78_run0 :=
  box8141_12_gram78_run0_eq

def box8141_12_gram78 : Tree 12 := .close 31 0x219551b2b261924151902170724072b6b2a550625091a2716071407151902170724051b850b890b7b197a1b5506276b174918091b0719071607140717031
private theorem box8141_12_gram78_checked : box8141_12_gram78.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram78_run (by decide +kernel)

private def box8141_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram77_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_12_gram79_run0 : Option (Grid 12) := box8141_12_gram79_run0Rows.map Grid.ofRows
private theorem box8141_12_gram79_run0_eq : (box8141_12_gram77_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_12_gram79_run0 := by decide +kernel

private theorem box8141_12_gram79_run : box8141_12_gram77_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_12_gram79_run0 :=
  box8141_12_gram79_run0_eq

def box8141_12_gram79 : Tree 12 := .close 1 0x9071
private theorem box8141_12_gram79_checked : box8141_12_gram79.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram79_run (by decide +kernel)

def box8141_12_gram77 : Tree 12 := .split 20 0x72b6b2a5a28561948062607196b782b6b27676b17240b1944071b47081b951b8b197b09774919071 1 7 (69428741719300) box8141_12_gram78 box8141_12_gram79
private theorem box8141_12_gram77_checked : box8141_12_gram77.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram73_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram77_run box8141_12_gram77_left_eq box8141_12_gram77_right_eq box8141_12_gram78_checked box8141_12_gram79_checked

def box8141_12_gram73 : Tree 12 := .split 13 0xb071b173b370b071b194b470b0712140b197b062607140717031 1 9 (132913866736456) box8141_12_gram74 box8141_12_gram77
private theorem box8141_12_gram73_checked : box8141_12_gram73.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram65_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram73_run box8141_12_gram73_left_eq box8141_12_gram73_right_eq box8141_12_gram74_checked box8141_12_gram77_checked

def box8141_12_gram65 : Tree 12 := .split 6 0xb2a5a28582b6b27676b1b194 1 7 (63308658828608) box8141_12_gram66 box8141_12_gram73
private theorem box8141_12_gram65_checked : box8141_12_gram65.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram64_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram65_run box8141_12_gram65_left_eq box8141_12_gram65_right_eq box8141_12_gram66_checked box8141_12_gram73_checked

private def box8141_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram64_right.bind (run row8141Orientation.signs 3 0xb0626071b197))).map Grid.toRows)
private def box8141_12_gram80_run0 : Option (Grid 12) := box8141_12_gram80_run0Rows.map Grid.ofRows
private theorem box8141_12_gram80_run0_eq : (box8141_12_gram64_right.bind (run row8141Orientation.signs 3 0xb0626071b197)) = box8141_12_gram80_run0 := by decide +kernel

private theorem box8141_12_gram80_run : box8141_12_gram64_right.bind (run row8141Orientation.signs 3 0xb0626071b197) = box8141_12_gram80_run0 :=
  box8141_12_gram80_run0_eq

private def box8141_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram80_run0 0 0 1 7 (63308658828608) false).map Grid.toRows)
private def box8141_12_gram80_left : Option (Grid 12) := box8141_12_gram80_leftRows.map Grid.ofRows
private theorem box8141_12_gram80_left_eq : splitChild? row8141Orientation.signs box8141_12_gram80_run0 0 0 1 7 (63308658828608) false = box8141_12_gram80_left := by decide +kernel

private def box8141_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram80_run0 0 0 1 7 (63308658828608) true).map Grid.toRows)
private def box8141_12_gram80_right : Option (Grid 12) := box8141_12_gram80_rightRows.map Grid.ofRows
private theorem box8141_12_gram80_right_eq : splitChild? row8141Orientation.signs box8141_12_gram80_run0 0 0 1 7 (63308658828608) true = box8141_12_gram80_right := by decide +kernel

private def box8141_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram80_left.bind (run row8141Orientation.signs 11 0xa1b5b471213051b8b194b4707240b197b07140717031))).map Grid.toRows)
private def box8141_12_gram81_run0 : Option (Grid 12) := box8141_12_gram81_run0Rows.map Grid.ofRows
private theorem box8141_12_gram81_run0_eq : (box8141_12_gram80_left.bind (run row8141Orientation.signs 11 0xa1b5b471213051b8b194b4707240b197b07140717031)) = box8141_12_gram81_run0 := by decide +kernel

private theorem box8141_12_gram81_run : box8141_12_gram80_left.bind (run row8141Orientation.signs 11 0xa1b5b471213051b8b194b4707240b197b07140717031) = box8141_12_gram81_run0 :=
  box8141_12_gram81_run0_eq

private def box8141_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram81_run0 0 0 1 9 (153132852474866) false).map Grid.toRows)
private def box8141_12_gram81_left : Option (Grid 12) := box8141_12_gram81_leftRows.map Grid.ofRows
private theorem box8141_12_gram81_left_eq : splitChild? row8141Orientation.signs box8141_12_gram81_run0 0 0 1 9 (153132852474866) false = box8141_12_gram81_left := by decide +kernel

private def box8141_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram81_run0 0 0 1 9 (153132852474866) true).map Grid.toRows)
private def box8141_12_gram81_right : Option (Grid 12) := box8141_12_gram81_rightRows.map Grid.ofRows
private theorem box8141_12_gram81_right_eq : splitChild? row8141Orientation.signs box8141_12_gram81_run0 0 0 1 9 (153132852474866) true = box8141_12_gram81_right := by decide +kernel

private def box8141_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram81_left.bind (run row8141Orientation.signs 15 0x806276b16071819692a5a2856194759896b782b6b276876476b1b1947491))).map Grid.toRows)
private def box8141_12_gram82_run0 : Option (Grid 12) := box8141_12_gram82_run0Rows.map Grid.ofRows
private theorem box8141_12_gram82_run0_eq : (box8141_12_gram81_left.bind (run row8141Orientation.signs 15 0x806276b16071819692a5a2856194759896b782b6b276876476b1b1947491)) = box8141_12_gram82_run0 := by decide +kernel

private theorem box8141_12_gram82_run : box8141_12_gram81_left.bind (run row8141Orientation.signs 15 0x806276b16071819692a5a2856194759896b782b6b276876476b1b1947491) = box8141_12_gram82_run0 :=
  box8141_12_gram82_run0_eq

private def box8141_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram82_run0 0 0 1 7 (57188575937916) false).map Grid.toRows)
private def box8141_12_gram82_left : Option (Grid 12) := box8141_12_gram82_leftRows.map Grid.ofRows
private theorem box8141_12_gram82_left_eq : splitChild? row8141Orientation.signs box8141_12_gram82_run0 0 0 1 7 (57188575937916) false = box8141_12_gram82_left := by decide +kernel

private def box8141_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram82_run0 0 0 1 7 (57188575937916) true).map Grid.toRows)
private def box8141_12_gram82_right : Option (Grid 12) := box8141_12_gram82_rightRows.map Grid.ofRows
private theorem box8141_12_gram82_right_eq : splitChild? row8141Orientation.signs box8141_12_gram82_run0 0 0 1 7 (57188575937916) true = box8141_12_gram82_right := by decide +kernel

private def box8141_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram82_left.bind (run row8141Orientation.signs 14 0x219551b2b2619241217072b6b2a5a2712170724072b6b2a540717031))).map Grid.toRows)
private def box8141_12_gram83_run0 : Option (Grid 12) := box8141_12_gram83_run0Rows.map Grid.ofRows
private theorem box8141_12_gram83_run0_eq : (box8141_12_gram82_left.bind (run row8141Orientation.signs 14 0x219551b2b2619241217072b6b2a5a2712170724072b6b2a540717031)) = box8141_12_gram83_run0 := by decide +kernel

private theorem box8141_12_gram83_run : box8141_12_gram82_left.bind (run row8141Orientation.signs 14 0x219551b2b2619241217072b6b2a5a2712170724072b6b2a540717031) = box8141_12_gram83_run0 :=
  box8141_12_gram83_run0_eq

def box8141_12_gram83 : Tree 12 := .close 14 0x219551b2b2619241217072b6b2a5a2712170724072b6b2a540717031
private theorem box8141_12_gram83_checked : box8141_12_gram83.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram83_run (by decide +kernel)

private def box8141_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram82_right.bind (run row8141Orientation.signs 29 0xb261b251b52151902170724051baa1b874a8509891b7b197819772958095617498648764506276b1749180915091967192719071607140717031))).map Grid.toRows)
private def box8141_12_gram84_run0 : Option (Grid 12) := box8141_12_gram84_run0Rows.map Grid.ofRows
private theorem box8141_12_gram84_run0_eq : (box8141_12_gram82_right.bind (run row8141Orientation.signs 29 0xb261b251b52151902170724051baa1b874a8509891b7b197819772958095617498648764506276b1749180915091967192719071607140717031)) = box8141_12_gram84_run0 := by decide +kernel

private theorem box8141_12_gram84_run : box8141_12_gram82_right.bind (run row8141Orientation.signs 29 0xb261b251b52151902170724051baa1b874a8509891b7b197819772958095617498648764506276b1749180915091967192719071607140717031) = box8141_12_gram84_run0 :=
  box8141_12_gram84_run0_eq

def box8141_12_gram84 : Tree 12 := .close 29 0xb261b251b52151902170724051baa1b874a8509891b7b197819772958095617498648764506276b1749180915091967192719071607140717031
private theorem box8141_12_gram84_checked : box8141_12_gram84.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram82_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram84_run (by decide +kernel)

def box8141_12_gram82 : Tree 12 := .split 15 0x806276b16071819692a5a2856194759896b782b6b276876476b1b1947491 1 7 (57188575937916) box8141_12_gram83 box8141_12_gram84
private theorem box8141_12_gram82_checked : box8141_12_gram82.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram82_run box8141_12_gram82_left_eq box8141_12_gram82_right_eq box8141_12_gram83_checked box8141_12_gram84_checked

private def box8141_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram81_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_12_gram85_run0 : Option (Grid 12) := box8141_12_gram85_run0Rows.map Grid.ofRows
private theorem box8141_12_gram85_run0_eq : (box8141_12_gram81_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_12_gram85_run0 := by decide +kernel

private theorem box8141_12_gram85_run : box8141_12_gram81_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_12_gram85_run0 :=
  box8141_12_gram85_run0_eq

def box8141_12_gram85 : Tree 12 := .close 1 0x9071
private theorem box8141_12_gram85_checked : box8141_12_gram85.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram85_run (by decide +kernel)

def box8141_12_gram81 : Tree 12 := .split 11 0xa1b5b471213051b8b194b4707240b197b07140717031 1 9 (153132852474866) box8141_12_gram82 box8141_12_gram85
private theorem box8141_12_gram81_checked : box8141_12_gram81.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram81_run box8141_12_gram81_left_eq box8141_12_gram81_right_eq box8141_12_gram82_checked box8141_12_gram85_checked

private def box8141_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram80_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_12_gram86_run0 : Option (Grid 12) := box8141_12_gram86_run0Rows.map Grid.ofRows
private theorem box8141_12_gram86_run0_eq : (box8141_12_gram80_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_12_gram86_run0 := by decide +kernel

private theorem box8141_12_gram86_run : box8141_12_gram80_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_12_gram86_run0 :=
  box8141_12_gram86_run0_eq

def box8141_12_gram86 : Tree 12 := .close 1 0x9071
private theorem box8141_12_gram86_checked : box8141_12_gram86.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram80_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram86_run (by decide +kernel)

def box8141_12_gram80 : Tree 12 := .split 3 0xb0626071b197 1 7 (63308658828608) box8141_12_gram81 box8141_12_gram86
private theorem box8141_12_gram80_checked : box8141_12_gram80.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram64_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram80_run box8141_12_gram80_left_eq box8141_12_gram80_right_eq box8141_12_gram81_checked box8141_12_gram86_checked

def box8141_12_gram64 : Tree 12 := .split 4 0x7240b19740717031 1 9 (143023359605661) box8141_12_gram65 box8141_12_gram80
theorem box8141_12_gram64_checked : box8141_12_gram64.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram64_run box8141_12_gram64_left_eq box8141_12_gram64_right_eq box8141_12_gram65_checked box8141_12_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
