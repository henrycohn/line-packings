module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.Bounds

/-! # Gram checks for row 23817 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram11_right.bind (run row23817Orientation.signs 16 0x2130321061524251823121303210546142612130321061522130321021303210))).map Grid.toRows)
private def box23817_8_gram29_run0 : Option (Grid 12) := box23817_8_gram29_run0Rows.map Grid.ofRows
private theorem box23817_8_gram29_run0_eq : (box23817_8_gram11_right.bind (run row23817Orientation.signs 16 0x2130321061524251823121303210546142612130321061522130321021303210)) = box23817_8_gram29_run0 := by decide +kernel

private theorem box23817_8_gram29_run : box23817_8_gram11_right.bind (run row23817Orientation.signs 16 0x2130321061524251823121303210546142612130321061522130321021303210) = box23817_8_gram29_run0 :=
  box23817_8_gram29_run0_eq

private def box23817_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram29_run0 0 0 0 7 (151663292305666) false).map Grid.toRows)
private def box23817_8_gram29_left : Option (Grid 12) := box23817_8_gram29_leftRows.map Grid.ofRows
private theorem box23817_8_gram29_left_eq : splitChild? row23817Orientation.signs box23817_8_gram29_run0 0 0 0 7 (151663292305666) false = box23817_8_gram29_left := by decide +kernel

private def box23817_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram29_run0 0 0 0 7 (151663292305666) true).map Grid.toRows)
private def box23817_8_gram29_right : Option (Grid 12) := box23817_8_gram29_rightRows.map Grid.ofRows
private theorem box23817_8_gram29_right_eq : splitChild? row23817Orientation.signs box23817_8_gram29_run0 0 0 0 7 (151663292305666) true = box23817_8_gram29_right := by decide +kernel

private theorem box23817_8_gram30_run : box23817_8_gram29_left.bind (run row23817Orientation.signs 0 0x0) = box23817_8_gram29_left :=
  run_from_zero row23817Orientation.signs 0 box23817_8_gram29_left

private def box23817_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram29_left 0 0 1 2 (93254990809796) false).map Grid.toRows)
private def box23817_8_gram30_left : Option (Grid 12) := box23817_8_gram30_leftRows.map Grid.ofRows
private theorem box23817_8_gram30_left_eq : splitChild? row23817Orientation.signs box23817_8_gram29_left 0 0 1 2 (93254990809796) false = box23817_8_gram30_left := by decide +kernel

private def box23817_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram29_left 0 0 1 2 (93254990809796) true).map Grid.toRows)
private def box23817_8_gram30_right : Option (Grid 12) := box23817_8_gram30_rightRows.map Grid.ofRows
private theorem box23817_8_gram30_right_eq : splitChild? row23817Orientation.signs box23817_8_gram29_left 0 0 1 2 (93254990809796) true = box23817_8_gram30_right := by decide +kernel

private def box23817_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram30_left.bind (run row23817Orientation.signs 32 0x30a773a670a6a396a096a076a693a372a67176a9a396a296a671a641923176219160a1769163975363526152605275327132a641762173215321502171203210))).map Grid.toRows)
private def box23817_8_gram31_run0 : Option (Grid 12) := box23817_8_gram31_run0Rows.map Grid.ofRows
private theorem box23817_8_gram31_run0_eq : (box23817_8_gram30_left.bind (run row23817Orientation.signs 32 0x30a773a670a6a396a096a076a693a372a67176a9a396a296a671a641923176219160a1769163975363526152605275327132a641762173215321502171203210)) = box23817_8_gram31_run0 := by decide +kernel

private theorem box23817_8_gram31_run : box23817_8_gram30_left.bind (run row23817Orientation.signs 32 0x30a773a670a6a396a096a076a693a372a67176a9a396a296a671a641923176219160a1769163975363526152605275327132a641762173215321502171203210) = box23817_8_gram31_run0 :=
  box23817_8_gram31_run0_eq

def box23817_8_gram31 : Tree 12 := .close 32 0x30a773a670a6a396a096a076a693a372a67176a9a396a296a671a641923176219160a1769163975363526152605275327132a641762173215321502171203210
private theorem box23817_8_gram31_checked : box23817_8_gram31.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram31_run (by decide +kernel)

private def box23817_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram30_right.bind (run row23817Orientation.signs 27 0xa096a0769053a072a6715371762153215021213071203210a69797536152605276327532713276217321632153215021213071203210))).map Grid.toRows)
private def box23817_8_gram32_run0 : Option (Grid 12) := box23817_8_gram32_run0Rows.map Grid.ofRows
private theorem box23817_8_gram32_run0_eq : (box23817_8_gram30_right.bind (run row23817Orientation.signs 27 0xa096a0769053a072a6715371762153215021213071203210a69797536152605276327532713276217321632153215021213071203210)) = box23817_8_gram32_run0 := by decide +kernel

private theorem box23817_8_gram32_run : box23817_8_gram30_right.bind (run row23817Orientation.signs 27 0xa096a0769053a072a6715371762153215021213071203210a69797536152605276327532713276217321632153215021213071203210) = box23817_8_gram32_run0 :=
  box23817_8_gram32_run0_eq

def box23817_8_gram32 : Tree 12 := .close 27 0xa096a0769053a072a6715371762153215021213071203210a69797536152605276327532713276217321632153215021213071203210
private theorem box23817_8_gram32_checked : box23817_8_gram32.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box23817_8_gram32_run (by decide +kernel)

def box23817_8_gram30 : Tree 12 := .split 0 0x0 1 2 (93254990809796) box23817_8_gram31 box23817_8_gram32
private theorem box23817_8_gram30_checked : box23817_8_gram30.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box23817_8_gram30_run box23817_8_gram30_left_eq box23817_8_gram30_right_eq box23817_8_gram31_checked box23817_8_gram32_checked

private def box23817_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram29_right.bind (run row23817Orientation.signs 7 0x8132827181328271813282717120))).map Grid.toRows)
private def box23817_8_gram33_run0 : Option (Grid 12) := box23817_8_gram33_run0Rows.map Grid.ofRows
private theorem box23817_8_gram33_run0_eq : (box23817_8_gram29_right.bind (run row23817Orientation.signs 7 0x8132827181328271813282717120)) = box23817_8_gram33_run0 := by decide +kernel

private theorem box23817_8_gram33_run : box23817_8_gram29_right.bind (run row23817Orientation.signs 7 0x8132827181328271813282717120) = box23817_8_gram33_run0 :=
  box23817_8_gram33_run0_eq

private def box23817_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram33_run0 0 0 1 2 (93254990809796) false).map Grid.toRows)
private def box23817_8_gram33_left : Option (Grid 12) := box23817_8_gram33_leftRows.map Grid.ofRows
private theorem box23817_8_gram33_left_eq : splitChild? row23817Orientation.signs box23817_8_gram33_run0 0 0 1 2 (93254990809796) false = box23817_8_gram33_left := by decide +kernel

private def box23817_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram33_run0 0 0 1 2 (93254990809796) true).map Grid.toRows)
private def box23817_8_gram33_right : Option (Grid 12) := box23817_8_gram33_rightRows.map Grid.ofRows
private theorem box23817_8_gram33_right_eq : splitChild? row23817Orientation.signs box23817_8_gram33_run0 0 0 1 2 (93254990809796) true = box23817_8_gram33_right := by decide +kernel

private def box23817_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram33_left.bind (run row23817Orientation.signs 20 0xa641a176a6414321a1764261a6417621642164b0b062635261526052425140515421532150217120))).map Grid.toRows)
private def box23817_8_gram34_run0 : Option (Grid 12) := box23817_8_gram34_run0Rows.map Grid.ofRows
private theorem box23817_8_gram34_run0_eq : (box23817_8_gram33_left.bind (run row23817Orientation.signs 20 0xa641a176a6414321a1764261a6417621642164b0b062635261526052425140515421532150217120)) = box23817_8_gram34_run0 := by decide +kernel

private theorem box23817_8_gram34_run : box23817_8_gram33_left.bind (run row23817Orientation.signs 20 0xa641a176a6414321a1764261a6417621642164b0b062635261526052425140515421532150217120) = box23817_8_gram34_run0 :=
  box23817_8_gram34_run0_eq

private def box23817_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram34_run0 0 0 0 7 (160904877971539) false).map Grid.toRows)
private def box23817_8_gram34_left : Option (Grid 12) := box23817_8_gram34_leftRows.map Grid.ofRows
private theorem box23817_8_gram34_left_eq : splitChild? row23817Orientation.signs box23817_8_gram34_run0 0 0 0 7 (160904877971539) false = box23817_8_gram34_left := by decide +kernel

private def box23817_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram34_run0 0 0 0 7 (160904877971539) true).map Grid.toRows)
private def box23817_8_gram34_right : Option (Grid 12) := box23817_8_gram34_rightRows.map Grid.ofRows
private theorem box23817_8_gram34_right_eq : splitChild? row23817Orientation.signs box23817_8_gram34_run0 0 0 0 7 (160904877971539) true = box23817_8_gram34_right := by decide +kernel

private def box23817_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram34_left.bind (run row23817Orientation.signs 22 0x415254324361426164a0a690a07690434361a061406194a064a0a690a640a076a061a690a076a07176217120))).map Grid.toRows)
private def box23817_8_gram35_run0 : Option (Grid 12) := box23817_8_gram35_run0Rows.map Grid.ofRows
private theorem box23817_8_gram35_run0_eq : (box23817_8_gram34_left.bind (run row23817Orientation.signs 22 0x415254324361426164a0a690a07690434361a061406194a064a0a690a640a076a061a690a076a07176217120)) = box23817_8_gram35_run0 := by decide +kernel

private theorem box23817_8_gram35_run : box23817_8_gram34_left.bind (run row23817Orientation.signs 22 0x415254324361426164a0a690a07690434361a061406194a064a0a690a640a076a061a690a076a07176217120) = box23817_8_gram35_run0 :=
  box23817_8_gram35_run0_eq

def box23817_8_gram35 : Tree 12 := .close 22 0x415254324361426164a0a690a07690434361a061406194a064a0a690a640a076a061a690a076a07176217120
private theorem box23817_8_gram35_checked : box23817_8_gram35.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram35_run (by decide +kernel)

private def box23817_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram34_right.bind (run row23817Orientation.signs 26 0x81b686b4b16484b284324261432164a0a690a07690434261a061406194a064a0a690a640a076a690a07686718271a07176217120))).map Grid.toRows)
private def box23817_8_gram36_run0 : Option (Grid 12) := box23817_8_gram36_run0Rows.map Grid.ofRows
private theorem box23817_8_gram36_run0_eq : (box23817_8_gram34_right.bind (run row23817Orientation.signs 26 0x81b686b4b16484b284324261432164a0a690a07690434261a061406194a064a0a690a640a076a690a07686718271a07176217120)) = box23817_8_gram36_run0 := by decide +kernel

private theorem box23817_8_gram36_run : box23817_8_gram34_right.bind (run row23817Orientation.signs 26 0x81b686b4b16484b284324261432164a0a690a07690434261a061406194a064a0a690a640a076a690a07686718271a07176217120) = box23817_8_gram36_run0 :=
  box23817_8_gram36_run0_eq

def box23817_8_gram36 : Tree 12 := .close 26 0x81b686b4b16484b284324261432164a0a690a07690434261a061406194a064a0a690a640a076a690a07686718271a07176217120
private theorem box23817_8_gram36_checked : box23817_8_gram36.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box23817_8_gram36_run (by decide +kernel)

def box23817_8_gram34 : Tree 12 := .split 20 0xa641a176a6414321a1764261a6417621642164b0b062635261526052425140515421532150217120 0 7 (160904877971539) box23817_8_gram35 box23817_8_gram36
private theorem box23817_8_gram34_checked : box23817_8_gram34.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box23817_8_gram34_run box23817_8_gram34_left_eq box23817_8_gram34_right_eq box23817_8_gram35_checked box23817_8_gram36_checked

private def box23817_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram33_right.bind (run row23817Orientation.signs 32 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461b261a06180614061a641a541a24192318231903176218521542173215321432164b09460213071203210b09894a7a1767385b9639863916398539753b382b182b362635261526052753281327132803286718271b26142614061745142514051a641853182318621762173215321502164b09160213071203210b098a1767385b0838073b96398639853b382b182b362b162b062635261526052b342863275328132713286718271405185318231762154217321632153215021213071203210))).map Grid.toRows)
private def box23817_8_gram37_run0 : Option (Grid 12) := box23817_8_gram37_run0Rows.map Grid.ofRows
private theorem box23817_8_gram37_run0_eq : (box23817_8_gram33_right.bind (run row23817Orientation.signs 32 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461b261a06180614061a641a541a24192318231903176218521542173215321432164b09460213071203210b09894a7a1767385b9639863916398539753b382b182b362635261526052753281327132803286718271b26142614061745142514051a641853182318621762173215321502164b09160213071203210b098a1767385b0838073b96398639853b382b182b362b162b062635261526052b342863275328132713286718271405185318231762154217321632153215021213071203210)) = box23817_8_gram37_run0 := by decide +kernel

private def box23817_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram37_run0.bind (run row23817Orientation.signs 32 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461b261a06180614061a641a541a24192318231903176218521542173215321432164b09460213071203210b09894a7a1767385b9639863916398539753b382b182b362635261526052753281327132803286718271b26142614061745142514051a641853182318621762173215321502164b09160213071203210b098a1767385))).map Grid.toRows)
private def box23817_8_gram37_run32 : Option (Grid 12) := box23817_8_gram37_run32Rows.map Grid.ofRows
private theorem box23817_8_gram37_run32_eq : (box23817_8_gram37_run0.bind (run row23817Orientation.signs 32 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461b261a06180614061a641a541a24192318231903176218521542173215321432164b09460213071203210b09894a7a1767385b9639863916398539753b382b182b362635261526052753281327132803286718271b26142614061745142514051a641853182318621762173215321502164b09160213071203210b098a1767385)) = box23817_8_gram37_run32 := by decide +kernel

private def box23817_8_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram37_run32.bind (run row23817Orientation.signs 32 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461b261a06180614061a641a541a24192318231903176218521542173215321432164b09460213071203210b09894a7a1767385b9639863916398539753b382b182))).map Grid.toRows)
private def box23817_8_gram37_run64 : Option (Grid 12) := box23817_8_gram37_run64Rows.map Grid.ofRows
private theorem box23817_8_gram37_run64_eq : (box23817_8_gram37_run32.bind (run row23817Orientation.signs 32 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461b261a06180614061a641a541a24192318231903176218521542173215321432164b09460213071203210b09894a7a1767385b9639863916398539753b382b182)) = box23817_8_gram37_run64 := by decide +kernel

private def box23817_8_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram37_run64.bind (run row23817Orientation.signs 32 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461))).map Grid.toRows)
private def box23817_8_gram37_run96 : Option (Grid 12) := box23817_8_gram37_run96Rows.map Grid.ofRows
private theorem box23817_8_gram37_run96_eq : (box23817_8_gram37_run64.bind (run row23817Orientation.signs 32 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461)) = box23817_8_gram37_run96 := by decide +kernel

private def box23817_8_gram37_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram37_run96.bind (run row23817Orientation.signs 8 0xa064a6936472a372a0726471a0614061))).map Grid.toRows)
private def box23817_8_gram37_run128 : Option (Grid 12) := box23817_8_gram37_run128Rows.map Grid.ofRows
private theorem box23817_8_gram37_run128_eq : (box23817_8_gram37_run96.bind (run row23817Orientation.signs 8 0xa064a6936472a372a0726471a0614061)) = box23817_8_gram37_run128 := by decide +kernel

private theorem box23817_8_gram37_run : box23817_8_gram33_right.bind (run row23817Orientation.signs 136 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461b261a06180614061a641a541a24192318231903176218521542173215321432164b09460213071203210b09894a7a1767385b9639863916398539753b382b182b362635261526052753281327132803286718271b26142614061745142514051a641853182318621762173215321502164b09160213071203210b098a1767385b0838073b96398639853b382b182b362b162b062635261526052b342863275328132713286718271405185318231762154217321632153215021213071203210) = box23817_8_gram37_run128 :=
  run_from_eq row23817Orientation.signs 32 104 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461b261a06180614061a641a541a24192318231903176218521542173215321432164b09460213071203210b09894a7a1767385b9639863916398539753b382b182b362635261526052753281327132803286718271b26142614061745142514051a641853182318621762173215321502164b09160213071203210b098a1767385b0838073b96398639853b382b182b362b162b062635261526052b342863275328132713286718271405185318231762154217321632153215021213071203210 box23817_8_gram37_run0_eq (run_from_eq row23817Orientation.signs 32 72 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461b261a06180614061a641a541a24192318231903176218521542173215321432164b09460213071203210b09894a7a1767385b9639863916398539753b382b182b362635261526052753281327132803286718271b26142614061745142514051a641853182318621762173215321502164b09160213071203210b098a1767385 box23817_8_gram37_run32_eq (run_from_eq row23817Orientation.signs 32 40 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461b261a06180614061a641a541a24192318231903176218521542173215321432164b09460213071203210b09894a7a1767385b9639863916398539753b382b182 box23817_8_gram37_run64_eq (run_from_eq row23817Orientation.signs 32 8 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461 box23817_8_gram37_run96_eq (box23817_8_gram37_run128_eq))))

def box23817_8_gram37 : Tree 12 := .close 136 0xa064a6936472a372a0726471a061406142517641a24164b0a6904270a64073407120321074a9b09894a7a297a176a076a39597a4a693a593b963986398539753b382a372635275327132867182717461b261a06180614061a641a541a24192318231903176218521542173215321432164b09460213071203210b09894a7a1767385b9639863916398539753b382b182b362635261526052753281327132803286718271b26142614061745142514051a641853182318621762173215321502164b09160213071203210b098a1767385b0838073b96398639853b382b182b362b162b062635261526052b342863275328132713286718271405185318231762154217321632153215021213071203210
private theorem box23817_8_gram37_checked : box23817_8_gram37.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box23817_8_gram37_run (by decide +kernel)

def box23817_8_gram33 : Tree 12 := .split 7 0x8132827181328271813282717120 1 2 (93254990809796) box23817_8_gram34 box23817_8_gram37
private theorem box23817_8_gram33_checked : box23817_8_gram33.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram33_run box23817_8_gram33_left_eq box23817_8_gram33_right_eq box23817_8_gram34_checked box23817_8_gram37_checked

def box23817_8_gram29 : Tree 12 := .split 16 0x2130321061524251823121303210546142612130321061522130321021303210 0 7 (151663292305666) box23817_8_gram30 box23817_8_gram33
theorem box23817_8_gram29_checked : box23817_8_gram29.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram29_run box23817_8_gram29_left_eq box23817_8_gram29_right_eq box23817_8_gram30_checked box23817_8_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
