module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds

/-! # Gram checks for row 30129 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_10_gram60_run : box30129_10_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram2_right

private def box30129_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram2_right 0 0 5 8 (-84802342849890) false).map Grid.toRows)
private def box30129_10_gram60_left : Option (Grid 12) := box30129_10_gram60_leftRows.map Grid.ofRows
private theorem box30129_10_gram60_left_eq : splitChild? row30129Orientation.signs box30129_10_gram2_right 0 0 5 8 (-84802342849890) false = box30129_10_gram60_left := by decide +kernel

private def box30129_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram2_right 0 0 5 8 (-84802342849890) true).map Grid.toRows)
private def box30129_10_gram60_right : Option (Grid 12) := box30129_10_gram60_rightRows.map Grid.ofRows
private theorem box30129_10_gram60_right_eq : splitChild? row30129Orientation.signs box30129_10_gram2_right 0 0 5 8 (-84802342849890) true = box30129_10_gram60_right := by decide +kernel

private def box30129_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram60_left.bind (run row30129Orientation.signs 11 0xb2a5a28585ba42b8b2a5ba85a28585ba86b5ba85b485))).map Grid.toRows)
private def box30129_10_gram61_run0 : Option (Grid 12) := box30129_10_gram61_run0Rows.map Grid.ofRows
private theorem box30129_10_gram61_run0_eq : (box30129_10_gram60_left.bind (run row30129Orientation.signs 11 0xb2a5a28585ba42b8b2a5ba85a28585ba86b5ba85b485)) = box30129_10_gram61_run0 := by decide +kernel

private theorem box30129_10_gram61_run : box30129_10_gram60_left.bind (run row30129Orientation.signs 11 0xb2a5a28585ba42b8b2a5ba85a28585ba86b5ba85b485) = box30129_10_gram61_run0 :=
  box30129_10_gram61_run0_eq

private def box30129_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram61_run0 0 0 4 5 (72829797055200) false).map Grid.toRows)
private def box30129_10_gram61_left : Option (Grid 12) := box30129_10_gram61_leftRows.map Grid.ofRows
private theorem box30129_10_gram61_left_eq : splitChild? row30129Orientation.signs box30129_10_gram61_run0 0 0 4 5 (72829797055200) false = box30129_10_gram61_left := by decide +kernel

private def box30129_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram61_run0 0 0 4 5 (72829797055200) true).map Grid.toRows)
private def box30129_10_gram61_right : Option (Grid 12) := box30129_10_gram61_rightRows.map Grid.ofRows
private theorem box30129_10_gram61_right_eq : splitChild? row30129Orientation.signs box30129_10_gram61_run0 0 0 4 5 (72829797055200) true = box30129_10_gram61_right := by decide +kernel

private def box30129_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram61_left.bind (run row30129Orientation.signs 9 0xb49598549154549142b872a5b49542959154))).map Grid.toRows)
private def box30129_10_gram62_run0 : Option (Grid 12) := box30129_10_gram62_run0Rows.map Grid.ofRows
private theorem box30129_10_gram62_run0_eq : (box30129_10_gram61_left.bind (run row30129Orientation.signs 9 0xb49598549154549142b872a5b49542959154)) = box30129_10_gram62_run0 := by decide +kernel

private theorem box30129_10_gram62_run : box30129_10_gram61_left.bind (run row30129Orientation.signs 9 0xb49598549154549142b872a5b49542959154) = box30129_10_gram62_run0 :=
  box30129_10_gram62_run0_eq

private def box30129_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram62_run0 0 0 2 8 (-100718128811785) false).map Grid.toRows)
private def box30129_10_gram62_left : Option (Grid 12) := box30129_10_gram62_leftRows.map Grid.ofRows
private theorem box30129_10_gram62_left_eq : splitChild? row30129Orientation.signs box30129_10_gram62_run0 0 0 2 8 (-100718128811785) false = box30129_10_gram62_left := by decide +kernel

private def box30129_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram62_run0 0 0 2 8 (-100718128811785) true).map Grid.toRows)
private def box30129_10_gram62_right : Option (Grid 12) := box30129_10_gram62_rightRows.map Grid.ofRows
private theorem box30129_10_gram62_right_eq : splitChild? row30129Orientation.signs box30129_10_gram62_run0 0 0 2 8 (-100718128811785) true = box30129_10_gram62_right := by decide +kernel

private def box30129_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram62_left.bind (run row30129Orientation.signs 32 0x7063764270426042749140717120721042b864b5b2652194b284925472547063b56260527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b142b8b49864b5b265b194b2847254b562b062b052984265426032321064b842b8b49864b5b265b2849254215498426542502142b864b5b265925421546582b562317085ba64b842b8b4987195b28486b2ba829842549142b8a2b57594b284b254925491545491b498219491549842549142b8))).map Grid.toRows)
private def box30129_10_gram63_run0 : Option (Grid 12) := box30129_10_gram63_run0Rows.map Grid.ofRows
private theorem box30129_10_gram63_run0_eq : (box30129_10_gram62_left.bind (run row30129Orientation.signs 32 0x7063764270426042749140717120721042b864b5b2652194b284925472547063b56260527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b142b8b49864b5b265b194b2847254b562b062b052984265426032321064b842b8b49864b5b265b2849254215498426542502142b864b5b265925421546582b562317085ba64b842b8b4987195b28486b2ba829842549142b8a2b57594b284b254925491545491b498219491549842549142b8)) = box30129_10_gram63_run0 := by decide +kernel

private def box30129_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram63_run0.bind (run row30129Orientation.signs 32 0x7063764270426042749140717120721042b864b5b2652194b284925472547063b56260527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b142b8b49864b5b265b194b2847254b562b062b052984265426032321064b842b8b49864b5b265b28492542154984265425021))).map Grid.toRows)
private def box30129_10_gram63_run32 : Option (Grid 12) := box30129_10_gram63_run32Rows.map Grid.ofRows
private theorem box30129_10_gram63_run32_eq : (box30129_10_gram63_run0.bind (run row30129Orientation.signs 32 0x7063764270426042749140717120721042b864b5b2652194b284925472547063b56260527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b142b8b49864b5b265b194b2847254b562b062b052984265426032321064b842b8b49864b5b265b28492542154984265425021)) = box30129_10_gram63_run32 := by decide +kernel

private def box30129_10_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram63_run32.bind (run row30129Orientation.signs 28 0x7063764270426042749140717120721042b864b5b2652194b284925472547063b56260527642654250b1721042b864b5b265b194b2847254))).map Grid.toRows)
private def box30129_10_gram63_run64 : Option (Grid 12) := box30129_10_gram63_run64Rows.map Grid.ofRows
private theorem box30129_10_gram63_run64_eq : (box30129_10_gram63_run32.bind (run row30129Orientation.signs 28 0x7063764270426042749140717120721042b864b5b2652194b284925472547063b56260527642654250b1721042b864b5b265b194b2847254)) = box30129_10_gram63_run64 := by decide +kernel

private theorem box30129_10_gram63_run : box30129_10_gram62_left.bind (run row30129Orientation.signs 92 0x7063764270426042749140717120721042b864b5b2652194b284925472547063b56260527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b142b8b49864b5b265b194b2847254b562b062b052984265426032321064b842b8b49864b5b265b2849254215498426542502142b864b5b265925421546582b562317085ba64b842b8b4987195b28486b2ba829842549142b8a2b57594b284b254925491545491b498219491549842549142b8) = box30129_10_gram63_run64 :=
  run_from_eq row30129Orientation.signs 32 60 0x7063764270426042749140717120721042b864b5b2652194b284925472547063b56260527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b142b8b49864b5b265b194b2847254b562b062b052984265426032321064b842b8b49864b5b265b2849254215498426542502142b864b5b265925421546582b562317085ba64b842b8b4987195b28486b2ba829842549142b8a2b57594b284b254925491545491b498219491549842549142b8 box30129_10_gram63_run0_eq (run_from_eq row30129Orientation.signs 32 28 0x7063764270426042749140717120721042b864b5b2652194b284925472547063b56260527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b142b8b49864b5b265b194b2847254b562b062b052984265426032321064b842b8b49864b5b265b28492542154984265425021 box30129_10_gram63_run32_eq (box30129_10_gram63_run64_eq))

def box30129_10_gram63 : Tree 12 := .close 92 0x7063764270426042749140717120721042b864b5b2652194b284925472547063b56260527642654250b1721042b864b5b265b194b28472547063b562b06260527642654250b142b8b49864b5b265b194b2847254b562b062b052984265426032321064b842b8b49864b5b265b2849254215498426542502142b864b5b265925421546582b562317085ba64b842b8b4987195b28486b2ba829842549142b8a2b57594b284b254925491545491b498219491549842549142b8
private theorem box30129_10_gram63_checked : box30129_10_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram63_run (by decide +kernel)

private def box30129_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram62_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491))).map Grid.toRows)
private def box30129_10_gram64_run0 : Option (Grid 12) := box30129_10_gram64_run0Rows.map Grid.ofRows
private theorem box30129_10_gram64_run0_eq : (box30129_10_gram62_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491)) = box30129_10_gram64_run0 := by decide +kernel

private theorem box30129_10_gram64_run : box30129_10_gram62_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491) = box30129_10_gram64_run0 :=
  box30129_10_gram64_run0_eq

def box30129_10_gram64 : Tree 12 := .close 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491
private theorem box30129_10_gram64_checked : box30129_10_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram64_run (by decide +kernel)

def box30129_10_gram62 : Tree 12 := .split 9 0xb49598549154549142b872a5b49542959154 2 8 (-100718128811785) box30129_10_gram63 box30129_10_gram64
private theorem box30129_10_gram62_checked : box30129_10_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram61_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram62_run box30129_10_gram62_left_eq box30129_10_gram62_right_eq box30129_10_gram63_checked box30129_10_gram64_checked

private def box30129_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram61_right.bind (run row30129Orientation.signs 8 0x42512194425142b8b485219491544251))).map Grid.toRows)
private def box30129_10_gram65_run0 : Option (Grid 12) := box30129_10_gram65_run0Rows.map Grid.ofRows
private theorem box30129_10_gram65_run0_eq : (box30129_10_gram61_right.bind (run row30129Orientation.signs 8 0x42512194425142b8b485219491544251)) = box30129_10_gram65_run0 := by decide +kernel

private theorem box30129_10_gram65_run : box30129_10_gram61_right.bind (run row30129Orientation.signs 8 0x42512194425142b8b485219491544251) = box30129_10_gram65_run0 :=
  box30129_10_gram65_run0_eq

private def box30129_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram65_run0 0 0 2 8 (-100718128811785) false).map Grid.toRows)
private def box30129_10_gram65_left : Option (Grid 12) := box30129_10_gram65_leftRows.map Grid.ofRows
private theorem box30129_10_gram65_left_eq : splitChild? row30129Orientation.signs box30129_10_gram65_run0 0 0 2 8 (-100718128811785) false = box30129_10_gram65_left := by decide +kernel

private def box30129_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram65_run0 0 0 2 8 (-100718128811785) true).map Grid.toRows)
private def box30129_10_gram65_right : Option (Grid 12) := box30129_10_gram65_rightRows.map Grid.ofRows
private theorem box30129_10_gram65_right_eq : splitChild? row30129Orientation.signs box30129_10_gram65_run0 0 0 2 8 (-100718128811785) true = box30129_10_gram65_right := by decide +kernel

private def box30129_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram65_left.bind (run row30129Orientation.signs 4 0xb29442b865829852))).map Grid.toRows)
private def box30129_10_gram66_run0 : Option (Grid 12) := box30129_10_gram66_run0Rows.map Grid.ofRows
private theorem box30129_10_gram66_run0_eq : (box30129_10_gram65_left.bind (run row30129Orientation.signs 4 0xb29442b865829852)) = box30129_10_gram66_run0 := by decide +kernel

private theorem box30129_10_gram66_run : box30129_10_gram65_left.bind (run row30129Orientation.signs 4 0xb29442b865829852) = box30129_10_gram66_run0 :=
  box30129_10_gram66_run0_eq

private def box30129_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram66_run0 0 0 5 8 (-111676104192289) false).map Grid.toRows)
private def box30129_10_gram66_left : Option (Grid 12) := box30129_10_gram66_leftRows.map Grid.ofRows
private theorem box30129_10_gram66_left_eq : splitChild? row30129Orientation.signs box30129_10_gram66_run0 0 0 5 8 (-111676104192289) false = box30129_10_gram66_left := by decide +kernel

private def box30129_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram66_run0 0 0 5 8 (-111676104192289) true).map Grid.toRows)
private def box30129_10_gram66_right : Option (Grid 12) := box30129_10_gram66_rightRows.map Grid.ofRows
private theorem box30129_10_gram66_right_eq : splitChild? row30129Orientation.signs box30129_10_gram66_run0 0 0 5 8 (-111676104192289) true = box30129_10_gram66_right := by decide +kernel

private def box30129_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram66_left.bind (run row30129Orientation.signs 32 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a1645142517230321085ba54b893a764b5a2b572a57195ba85a2857063b062a952615260527642654250b1b2a1a36164514251a62150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a5ba85a28572857654b062a0626152a64265426032b2a1645142513120321085ba61ba54b842b864b5a2b5a1b521b5b2a5ba85a28565b261526542b25142513120321085ba54b842b87598a9b5a6b564b521b5b2a5ba85a28598b4b1942194654285baa4b864b842b8b5a886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_10_gram67_run0 : Option (Grid 12) := box30129_10_gram67_run0Rows.map Grid.ofRows
private theorem box30129_10_gram67_run0_eq : (box30129_10_gram66_left.bind (run row30129Orientation.signs 32 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a1645142517230321085ba54b893a764b5a2b572a57195ba85a2857063b062a952615260527642654250b1b2a1a36164514251a62150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a5ba85a28572857654b062a0626152a64265426032b2a1645142513120321085ba61ba54b842b864b5a2b5a1b521b5b2a5ba85a28565b261526542b25142513120321085ba54b842b87598a9b5a6b564b521b5b2a5ba85a28598b4b1942194654285baa4b864b842b8b5a886b5b2a5ba85b485a285b185)) = box30129_10_gram67_run0 := by decide +kernel

private def box30129_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram67_run0.bind (run row30129Orientation.signs 32 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a1645142517230321085ba54b893a764b5a2b572a57195ba85a2857063b062a952615260527642654250b1b2a1a36164514251a62150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a5ba85a28572857654b062a0626152a64265426032b2a1645142513120321085ba61ba54b842b864b5a2b5a1b521b5b2a5ba85a28565b2))).map Grid.toRows)
private def box30129_10_gram67_run32 : Option (Grid 12) := box30129_10_gram67_run32Rows.map Grid.ofRows
private theorem box30129_10_gram67_run32_eq : (box30129_10_gram67_run0.bind (run row30129Orientation.signs 32 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a1645142517230321085ba54b893a764b5a2b572a57195ba85a2857063b062a952615260527642654250b1b2a1a36164514251a62150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a5ba85a28572857654b062a0626152a64265426032b2a1645142513120321085ba61ba54b842b864b5a2b5a1b521b5b2a5ba85a28565b2)) = box30129_10_gram67_run32 := by decide +kernel

private def box30129_10_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram67_run32.bind (run row30129Orientation.signs 32 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a1645142517230321085ba54b893a764b5a2b572a57195ba85a2857063b062a952615260527642654250b1b2a1a36164514251a62150213120321085ba54b842b864b5a2b5))).map Grid.toRows)
private def box30129_10_gram67_run64 : Option (Grid 12) := box30129_10_gram67_run64Rows.map Grid.ofRows
private theorem box30129_10_gram67_run64_eq : (box30129_10_gram67_run32.bind (run row30129Orientation.signs 32 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a1645142517230321085ba54b893a764b5a2b572a57195ba85a2857063b062a952615260527642654250b1b2a1a36164514251a62150213120321085ba54b842b864b5a2b5)) = box30129_10_gram67_run64 := by decide +kernel

private def box30129_10_gram67_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram67_run64.bind (run row30129Orientation.signs 18 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a164514251))).map Grid.toRows)
private def box30129_10_gram67_run96 : Option (Grid 12) := box30129_10_gram67_run96Rows.map Grid.ofRows
private theorem box30129_10_gram67_run96_eq : (box30129_10_gram67_run64.bind (run row30129Orientation.signs 18 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a164514251)) = box30129_10_gram67_run96 := by decide +kernel

private theorem box30129_10_gram67_run : box30129_10_gram66_left.bind (run row30129Orientation.signs 114 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a1645142517230321085ba54b893a764b5a2b572a57195ba85a2857063b062a952615260527642654250b1b2a1a36164514251a62150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a5ba85a28572857654b062a0626152a64265426032b2a1645142513120321085ba61ba54b842b864b5a2b5a1b521b5b2a5ba85a28565b261526542b25142513120321085ba54b842b87598a9b5a6b564b521b5b2a5ba85a28598b4b1942194654285baa4b864b842b8b5a886b5b2a5ba85b485a285b185) = box30129_10_gram67_run96 :=
  run_from_eq row30129Orientation.signs 32 82 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a1645142517230321085ba54b893a764b5a2b572a57195ba85a2857063b062a952615260527642654250b1b2a1a36164514251a62150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a5ba85a28572857654b062a0626152a64265426032b2a1645142513120321085ba61ba54b842b864b5a2b5a1b521b5b2a5ba85a28565b261526542b25142513120321085ba54b842b87598a9b5a6b564b521b5b2a5ba85a28598b4b1942194654285baa4b864b842b8b5a886b5b2a5ba85b485a285b185 box30129_10_gram67_run0_eq (run_from_eq row30129Orientation.signs 32 50 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a1645142517230321085ba54b893a764b5a2b572a57195ba85a2857063b062a952615260527642654250b1b2a1a36164514251a62150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a5ba85a28572857654b062a0626152a64265426032b2a1645142513120321085ba61ba54b842b864b5a2b5a1b521b5b2a5ba85a28565b2 box30129_10_gram67_run32_eq (run_from_eq row30129Orientation.signs 32 18 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a1645142517230321085ba54b893a764b5a2b572a57195ba85a2857063b062a952615260527642654250b1b2a1a36164514251a62150213120321085ba54b842b864b5a2b5 box30129_10_gram67_run64_eq (box30129_10_gram67_run96_eq)))

def box30129_10_gram67 : Tree 12 := .close 114 0xa0717120a097a0b5ba8590737063b062a952b052905260527642654250b1b2a1645142517230321085ba54b893a764b5a2b572a57195ba85a2857063b062a952615260527642654250b1b2a1a36164514251a62150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a5ba85a28572857654b062a0626152a64265426032b2a1645142513120321085ba61ba54b842b864b5a2b5a1b521b5b2a5ba85a28565b261526542b25142513120321085ba54b842b87598a9b5a6b564b521b5b2a5ba85a28598b4b1942194654285baa4b864b842b8b5a886b5b2a5ba85b485a285b185
private theorem box30129_10_gram67_checked : box30129_10_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram67_run (by decide +kernel)

private def box30129_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram66_right.bind (run row30129Orientation.signs 5 0x219442b8b2a5a285b185))).map Grid.toRows)
private def box30129_10_gram68_run0 : Option (Grid 12) := box30129_10_gram68_run0Rows.map Grid.ofRows
private theorem box30129_10_gram68_run0_eq : (box30129_10_gram66_right.bind (run row30129Orientation.signs 5 0x219442b8b2a5a285b185)) = box30129_10_gram68_run0 := by decide +kernel

private theorem box30129_10_gram68_run : box30129_10_gram66_right.bind (run row30129Orientation.signs 5 0x219442b8b2a5a285b185) = box30129_10_gram68_run0 :=
  box30129_10_gram68_run0_eq

private def box30129_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram68_run0 0 0 4 5 (94945605382629) false).map Grid.toRows)
private def box30129_10_gram68_left : Option (Grid 12) := box30129_10_gram68_leftRows.map Grid.ofRows
private theorem box30129_10_gram68_left_eq : splitChild? row30129Orientation.signs box30129_10_gram68_run0 0 0 4 5 (94945605382629) false = box30129_10_gram68_left := by decide +kernel

private def box30129_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram68_run0 0 0 4 5 (94945605382629) true).map Grid.toRows)
private def box30129_10_gram68_right : Option (Grid 12) := box30129_10_gram68_rightRows.map Grid.ofRows
private theorem box30129_10_gram68_right_eq : splitChild? row30129Orientation.signs box30129_10_gram68_run0 0 0 4 5 (94945605382629) true = box30129_10_gram68_right := by decide +kernel

private def box30129_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram68_left.bind (run row30129Orientation.signs 7 0x6032321031203210759421544251))).map Grid.toRows)
private def box30129_10_gram69_run0 : Option (Grid 12) := box30129_10_gram69_run0Rows.map Grid.ofRows
private theorem box30129_10_gram69_run0_eq : (box30129_10_gram68_left.bind (run row30129Orientation.signs 7 0x6032321031203210759421544251)) = box30129_10_gram69_run0 := by decide +kernel

private theorem box30129_10_gram69_run : box30129_10_gram68_left.bind (run row30129Orientation.signs 7 0x6032321031203210759421544251) = box30129_10_gram69_run0 :=
  box30129_10_gram69_run0_eq

private def box30129_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram69_run0 0 0 2 8 (-118573720362283) false).map Grid.toRows)
private def box30129_10_gram69_left : Option (Grid 12) := box30129_10_gram69_leftRows.map Grid.ofRows
private theorem box30129_10_gram69_left_eq : splitChild? row30129Orientation.signs box30129_10_gram69_run0 0 0 2 8 (-118573720362283) false = box30129_10_gram69_left := by decide +kernel

private def box30129_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram69_run0 0 0 2 8 (-118573720362283) true).map Grid.toRows)
private def box30129_10_gram69_right : Option (Grid 12) := box30129_10_gram69_rightRows.map Grid.ofRows
private theorem box30129_10_gram69_right_eq : splitChild? row30129Orientation.signs box30129_10_gram69_run0 0 0 2 8 (-118573720362283) true = box30129_10_gram69_right := by decide +kernel

private def box30129_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram69_left.bind (run row30129Orientation.signs 32 0x741071957564705470636582406240528642764250b1645172306120321042b864b560b5b265b165b065b194605470636582b4826152b052605240527642504250b1312061ba42b8a6b564b5ba85b185b265b194b28486b26582b482b562b062b05261424051502142b886b564b5b265b284725421546582b48264b842b8b49886b572a5b265658281529842))).map Grid.toRows)
private def box30129_10_gram70_run0 : Option (Grid 12) := box30129_10_gram70_run0Rows.map Grid.ofRows
private theorem box30129_10_gram70_run0_eq : (box30129_10_gram69_left.bind (run row30129Orientation.signs 32 0x741071957564705470636582406240528642764250b1645172306120321042b864b560b5b265b165b065b194605470636582b4826152b052605240527642504250b1312061ba42b8a6b564b5ba85b185b265b194b28486b26582b482b562b062b05261424051502142b886b564b5b265b284725421546582b48264b842b8b49886b572a5b265658281529842)) = box30129_10_gram70_run0 := by decide +kernel

private def box30129_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram70_run0.bind (run row30129Orientation.signs 32 0x741071957564705470636582406240528642764250b1645172306120321042b864b560b5b265b165b065b194605470636582b4826152b052605240527642504250b1312061ba42b8a6b564b5))).map Grid.toRows)
private def box30129_10_gram70_run32 : Option (Grid 12) := box30129_10_gram70_run32Rows.map Grid.ofRows
private theorem box30129_10_gram70_run32_eq : (box30129_10_gram70_run0.bind (run row30129Orientation.signs 32 0x741071957564705470636582406240528642764250b1645172306120321042b864b560b5b265b165b065b194605470636582b4826152b052605240527642504250b1312061ba42b8a6b564b5)) = box30129_10_gram70_run32 := by decide +kernel

private def box30129_10_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram70_run32.bind (run row30129Orientation.signs 6 0x741071957564705470636582))).map Grid.toRows)
private def box30129_10_gram70_run64 : Option (Grid 12) := box30129_10_gram70_run64Rows.map Grid.ofRows
private theorem box30129_10_gram70_run64_eq : (box30129_10_gram70_run32.bind (run row30129Orientation.signs 6 0x741071957564705470636582)) = box30129_10_gram70_run64 := by decide +kernel

private theorem box30129_10_gram70_run : box30129_10_gram69_left.bind (run row30129Orientation.signs 70 0x741071957564705470636582406240528642764250b1645172306120321042b864b560b5b265b165b065b194605470636582b4826152b052605240527642504250b1312061ba42b8a6b564b5ba85b185b265b194b28486b26582b482b562b062b05261424051502142b886b564b5b265b284725421546582b48264b842b8b49886b572a5b265658281529842) = box30129_10_gram70_run64 :=
  run_from_eq row30129Orientation.signs 32 38 0x741071957564705470636582406240528642764250b1645172306120321042b864b560b5b265b165b065b194605470636582b4826152b052605240527642504250b1312061ba42b8a6b564b5ba85b185b265b194b28486b26582b482b562b062b05261424051502142b886b564b5b265b284725421546582b48264b842b8b49886b572a5b265658281529842 box30129_10_gram70_run0_eq (run_from_eq row30129Orientation.signs 32 6 0x741071957564705470636582406240528642764250b1645172306120321042b864b560b5b265b165b065b194605470636582b4826152b052605240527642504250b1312061ba42b8a6b564b5 box30129_10_gram70_run32_eq (box30129_10_gram70_run64_eq))

def box30129_10_gram70 : Tree 12 := .close 70 0x741071957564705470636582406240528642764250b1645172306120321042b864b560b5b265b165b065b194605470636582b4826152b052605240527642504250b1312061ba42b8a6b564b5ba85b185b265b194b28486b26582b482b562b062b05261424051502142b886b564b5b265b284725421546582b48264b842b8b49886b572a5b265658281529842
private theorem box30129_10_gram70_checked : box30129_10_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram70_run (by decide +kernel)

private def box30129_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram69_right.bind (run row30129Orientation.signs 32 0x10b5b065b184607360b250b2b562b0628152b05260527642654250b16451502161ba42b8a6b564b5a1b581b5ba85b26572a4b194b284215465b2b482a482b562b062a452615264b842b8a2b5b2a572a5a285b185b28465828152))).map Grid.toRows)
private def box30129_10_gram71_run0 : Option (Grid 12) := box30129_10_gram71_run0Rows.map Grid.ofRows
private theorem box30129_10_gram71_run0_eq : (box30129_10_gram69_right.bind (run row30129Orientation.signs 32 0x10b5b065b184607360b250b2b562b0628152b05260527642654250b16451502161ba42b8a6b564b5a1b581b5ba85b26572a4b194b284215465b2b482a482b562b062a452615264b842b8a2b5b2a572a5a285b185b28465828152)) = box30129_10_gram71_run0 := by decide +kernel

private def box30129_10_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram71_run0.bind (run row30129Orientation.signs 13 0x10b5b065b184607360b250b2b562b0628152b052605276426542))).map Grid.toRows)
private def box30129_10_gram71_run32 : Option (Grid 12) := box30129_10_gram71_run32Rows.map Grid.ofRows
private theorem box30129_10_gram71_run32_eq : (box30129_10_gram71_run0.bind (run row30129Orientation.signs 13 0x10b5b065b184607360b250b2b562b0628152b052605276426542)) = box30129_10_gram71_run32 := by decide +kernel

private theorem box30129_10_gram71_run : box30129_10_gram69_right.bind (run row30129Orientation.signs 45 0x10b5b065b184607360b250b2b562b0628152b05260527642654250b16451502161ba42b8a6b564b5a1b581b5ba85b26572a4b194b284215465b2b482a482b562b062a452615264b842b8a2b5b2a572a5a285b185b28465828152) = box30129_10_gram71_run32 :=
  run_from_eq row30129Orientation.signs 32 13 0x10b5b065b184607360b250b2b562b0628152b05260527642654250b16451502161ba42b8a6b564b5a1b581b5ba85b26572a4b194b284215465b2b482a482b562b062a452615264b842b8a2b5b2a572a5a285b185b28465828152 box30129_10_gram71_run0_eq (box30129_10_gram71_run32_eq)

def box30129_10_gram71 : Tree 12 := .close 45 0x10b5b065b184607360b250b2b562b0628152b05260527642654250b16451502161ba42b8a6b564b5a1b581b5ba85b26572a4b194b284215465b2b482a482b562b062a452615264b842b8a2b5b2a572a5a285b185b28465828152
private theorem box30129_10_gram71_checked : box30129_10_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram71_run (by decide +kernel)

def box30129_10_gram69 : Tree 12 := .split 7 0x6032321031203210759421544251 2 8 (-118573720362283) box30129_10_gram70 box30129_10_gram71
private theorem box30129_10_gram69_checked : box30129_10_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram68_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram69_run box30129_10_gram69_left_eq box30129_10_gram69_right_eq box30129_10_gram70_checked box30129_10_gram71_checked

private def box30129_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram68_right.bind (run row30129Orientation.signs 32 0xb56465b1b56164516541612064b561b560b5b1656154b054b562b06240626152605240526542504250b1645161bab284b0626152b052a642614242b864b5b265a682658264b8a6b5ba8586b2b56260323210b194b284502131203210b485b29421949154a4524251))).map Grid.toRows)
private def box30129_10_gram72_run0 : Option (Grid 12) := box30129_10_gram72_run0Rows.map Grid.ofRows
private theorem box30129_10_gram72_run0_eq : (box30129_10_gram68_right.bind (run row30129Orientation.signs 32 0xb56465b1b56164516541612064b561b560b5b1656154b054b562b06240626152605240526542504250b1645161bab284b0626152b052a642614242b864b5b265a682658264b8a6b5ba8586b2b56260323210b194b284502131203210b485b29421949154a4524251)) = box30129_10_gram72_run0 := by decide +kernel

private def box30129_10_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram72_run0.bind (run row30129Orientation.signs 20 0xb56465b1b56164516541612064b561b560b5b1656154b054b562b062406261526052405265425042))).map Grid.toRows)
private def box30129_10_gram72_run32 : Option (Grid 12) := box30129_10_gram72_run32Rows.map Grid.ofRows
private theorem box30129_10_gram72_run32_eq : (box30129_10_gram72_run0.bind (run row30129Orientation.signs 20 0xb56465b1b56164516541612064b561b560b5b1656154b054b562b062406261526052405265425042)) = box30129_10_gram72_run32 := by decide +kernel

private theorem box30129_10_gram72_run : box30129_10_gram68_right.bind (run row30129Orientation.signs 52 0xb56465b1b56164516541612064b561b560b5b1656154b054b562b06240626152605240526542504250b1645161bab284b0626152b052a642614242b864b5b265a682658264b8a6b5ba8586b2b56260323210b194b284502131203210b485b29421949154a4524251) = box30129_10_gram72_run32 :=
  run_from_eq row30129Orientation.signs 32 20 0xb56465b1b56164516541612064b561b560b5b1656154b054b562b06240626152605240526542504250b1645161bab284b0626152b052a642614242b864b5b265a682658264b8a6b5ba8586b2b56260323210b194b284502131203210b485b29421949154a4524251 box30129_10_gram72_run0_eq (box30129_10_gram72_run32_eq)

def box30129_10_gram72 : Tree 12 := .close 52 0xb56465b1b56164516541612064b561b560b5b1656154b054b562b06240626152605240526542504250b1645161bab284b0626152b052a642614242b864b5b265a682658264b8a6b5ba8586b2b56260323210b194b284502131203210b485b29421949154a4524251
private theorem box30129_10_gram72_checked : box30129_10_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram72_run (by decide +kernel)

def box30129_10_gram68 : Tree 12 := .split 5 0x219442b8b2a5a285b185 4 5 (94945605382629) box30129_10_gram69 box30129_10_gram72
private theorem box30129_10_gram68_checked : box30129_10_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram66_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram68_run box30129_10_gram68_left_eq box30129_10_gram68_right_eq box30129_10_gram69_checked box30129_10_gram72_checked

def box30129_10_gram66 : Tree 12 := .split 4 0xb29442b865829852 5 8 (-111676104192289) box30129_10_gram67 box30129_10_gram68
private theorem box30129_10_gram66_checked : box30129_10_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram66_run box30129_10_gram66_left_eq box30129_10_gram66_right_eq box30129_10_gram67_checked box30129_10_gram68_checked

private def box30129_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram65_right.bind (run row30129Orientation.signs 20 0x5241542142b882b5b2652194b284b582658242b882b5b28486b2425182b52194b28442b8b2a5a285))).map Grid.toRows)
private def box30129_10_gram73_run0 : Option (Grid 12) := box30129_10_gram73_run0Rows.map Grid.ofRows
private theorem box30129_10_gram73_run0_eq : (box30129_10_gram65_right.bind (run row30129Orientation.signs 20 0x5241542142b882b5b2652194b284b582658242b882b5b28486b2425182b52194b28442b8b2a5a285)) = box30129_10_gram73_run0 := by decide +kernel

private theorem box30129_10_gram73_run : box30129_10_gram65_right.bind (run row30129Orientation.signs 20 0x5241542142b882b5b2652194b284b582658242b882b5b28486b2425182b52194b28442b8b2a5a285) = box30129_10_gram73_run0 :=
  box30129_10_gram73_run0_eq

def box30129_10_gram73 : Tree 12 := .close 20 0x5241542142b882b5b2652194b284b582658242b882b5b28486b2425182b52194b28442b8b2a5a285
private theorem box30129_10_gram73_checked : box30129_10_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram73_run (by decide +kernel)

def box30129_10_gram65 : Tree 12 := .split 8 0x42512194425142b8b485219491544251 2 8 (-100718128811785) box30129_10_gram66 box30129_10_gram73
private theorem box30129_10_gram65_checked : box30129_10_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram65_run box30129_10_gram65_left_eq box30129_10_gram65_right_eq box30129_10_gram66_checked box30129_10_gram73_checked

def box30129_10_gram61 : Tree 12 := .split 11 0xb2a5a28585ba42b8b2a5ba85a28585ba86b5ba85b485 4 5 (72829797055200) box30129_10_gram62 box30129_10_gram65
private theorem box30129_10_gram61_checked : box30129_10_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram61_run box30129_10_gram61_left_eq box30129_10_gram61_right_eq box30129_10_gram62_checked box30129_10_gram65_checked

private theorem box30129_10_gram74_run : box30129_10_gram60_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram60_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram60_right

private def box30129_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram60_right 0 0 4 5 (72829797055200) false).map Grid.toRows)
private def box30129_10_gram74_left : Option (Grid 12) := box30129_10_gram74_leftRows.map Grid.ofRows
private theorem box30129_10_gram74_left_eq : splitChild? row30129Orientation.signs box30129_10_gram60_right 0 0 4 5 (72829797055200) false = box30129_10_gram74_left := by decide +kernel

private def box30129_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram60_right 0 0 4 5 (72829797055200) true).map Grid.toRows)
private def box30129_10_gram74_right : Option (Grid 12) := box30129_10_gram74_rightRows.map Grid.ofRows
private theorem box30129_10_gram74_right_eq : splitChild? row30129Orientation.signs box30129_10_gram60_right 0 0 4 5 (72829797055200) true = box30129_10_gram74_right := by decide +kernel

private def box30129_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram74_left.bind (run row30129Orientation.signs 18 0x758485748754549187b974b9b48798b475b4b784b754875491545491b495b48575949154))).map Grid.toRows)
private def box30129_10_gram75_run0 : Option (Grid 12) := box30129_10_gram75_run0Rows.map Grid.ofRows
private theorem box30129_10_gram75_run0_eq : (box30129_10_gram74_left.bind (run row30129Orientation.signs 18 0x758485748754549187b974b9b48798b475b4b784b754875491545491b495b48575949154)) = box30129_10_gram75_run0 := by decide +kernel

private theorem box30129_10_gram75_run : box30129_10_gram74_left.bind (run row30129Orientation.signs 18 0x758485748754549187b974b9b48798b475b4b784b754875491545491b495b48575949154) = box30129_10_gram75_run0 :=
  box30129_10_gram75_run0_eq

def box30129_10_gram75 : Tree 12 := .close 18 0x758485748754549187b974b9b48798b475b4b784b754875491545491b495b48575949154
private theorem box30129_10_gram75_checked : box30129_10_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram74_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram75_run (by decide +kernel)

private def box30129_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram74_right.bind (run row30129Orientation.signs 2 0xb4859154))).map Grid.toRows)
private def box30129_10_gram76_run0 : Option (Grid 12) := box30129_10_gram76_run0Rows.map Grid.ofRows
private theorem box30129_10_gram76_run0_eq : (box30129_10_gram74_right.bind (run row30129Orientation.signs 2 0xb4859154)) = box30129_10_gram76_run0 := by decide +kernel

private theorem box30129_10_gram76_run : box30129_10_gram74_right.bind (run row30129Orientation.signs 2 0xb4859154) = box30129_10_gram76_run0 :=
  box30129_10_gram76_run0_eq

private def box30129_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram76_run0 0 0 2 8 (-100718128811785) false).map Grid.toRows)
private def box30129_10_gram76_left : Option (Grid 12) := box30129_10_gram76_leftRows.map Grid.ofRows
private theorem box30129_10_gram76_left_eq : splitChild? row30129Orientation.signs box30129_10_gram76_run0 0 0 2 8 (-100718128811785) false = box30129_10_gram76_left := by decide +kernel

private def box30129_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram76_run0 0 0 2 8 (-100718128811785) true).map Grid.toRows)
private def box30129_10_gram76_right : Option (Grid 12) := box30129_10_gram76_rightRows.map Grid.ofRows
private theorem box30129_10_gram76_right_eq : splitChild? row30129Orientation.signs box30129_10_gram76_run0 0 0 2 8 (-100718128811785) true = box30129_10_gram76_right := by decide +kernel

private def box30129_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram76_left.bind (run row30129Orientation.signs 9 0x42b886b5b265658286b5658286b565828652))).map Grid.toRows)
private def box30129_10_gram77_run0 : Option (Grid 12) := box30129_10_gram77_run0Rows.map Grid.ofRows
private theorem box30129_10_gram77_run0_eq : (box30129_10_gram76_left.bind (run row30129Orientation.signs 9 0x42b886b5b265658286b5658286b565828652)) = box30129_10_gram77_run0 := by decide +kernel

private theorem box30129_10_gram77_run : box30129_10_gram76_left.bind (run row30129Orientation.signs 9 0x42b886b5b265658286b5658286b565828652) = box30129_10_gram77_run0 :=
  box30129_10_gram77_run0_eq

private def box30129_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram77_run0 0 0 5 8 (-54604030857070) false).map Grid.toRows)
private def box30129_10_gram77_left : Option (Grid 12) := box30129_10_gram77_leftRows.map Grid.ofRows
private theorem box30129_10_gram77_left_eq : splitChild? row30129Orientation.signs box30129_10_gram77_run0 0 0 5 8 (-54604030857070) false = box30129_10_gram77_left := by decide +kernel

private def box30129_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram77_run0 0 0 5 8 (-54604030857070) true).map Grid.toRows)
private def box30129_10_gram77_right : Option (Grid 12) := box30129_10_gram77_rightRows.map Grid.ofRows
private theorem box30129_10_gram77_right_eq : splitChild? row30129Orientation.signs box30129_10_gram77_run0 0 0 5 8 (-54604030857070) true = box30129_10_gram77_right := by decide +kernel

private def box30129_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram77_left.bind (run row30129Orientation.signs 13 0x86b52194658286b5658286b56582425142b886b5b485b2856582))).map Grid.toRows)
private def box30129_10_gram78_run0 : Option (Grid 12) := box30129_10_gram78_run0Rows.map Grid.ofRows
private theorem box30129_10_gram78_run0_eq : (box30129_10_gram77_left.bind (run row30129Orientation.signs 13 0x86b52194658286b5658286b56582425142b886b5b485b2856582)) = box30129_10_gram78_run0 := by decide +kernel

private theorem box30129_10_gram78_run : box30129_10_gram77_left.bind (run row30129Orientation.signs 13 0x86b52194658286b5658286b56582425142b886b5b485b2856582) = box30129_10_gram78_run0 :=
  box30129_10_gram78_run0_eq

private def box30129_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram78_run0 0 0 4 5 (94945605382629) false).map Grid.toRows)
private def box30129_10_gram78_left : Option (Grid 12) := box30129_10_gram78_leftRows.map Grid.ofRows
private theorem box30129_10_gram78_left_eq : splitChild? row30129Orientation.signs box30129_10_gram78_run0 0 0 4 5 (94945605382629) false = box30129_10_gram78_left := by decide +kernel

private def box30129_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram78_run0 0 0 4 5 (94945605382629) true).map Grid.toRows)
private def box30129_10_gram78_right : Option (Grid 12) := box30129_10_gram78_rightRows.map Grid.ofRows
private theorem box30129_10_gram78_right_eq : splitChild? row30129Orientation.signs box30129_10_gram78_run0 0 0 4 5 (94945605382629) true = box30129_10_gram78_right := by decide +kernel

private def box30129_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram78_left.bind (run row30129Orientation.signs 14 0x82545482854242b8b498b4858254984285424285b265985482544251))).map Grid.toRows)
private def box30129_10_gram79_run0 : Option (Grid 12) := box30129_10_gram79_run0Rows.map Grid.ofRows
private theorem box30129_10_gram79_run0_eq : (box30129_10_gram78_left.bind (run row30129Orientation.signs 14 0x82545482854242b8b498b4858254984285424285b265985482544251)) = box30129_10_gram79_run0 := by decide +kernel

private theorem box30129_10_gram79_run : box30129_10_gram78_left.bind (run row30129Orientation.signs 14 0x82545482854242b8b498b4858254984285424285b265985482544251) = box30129_10_gram79_run0 :=
  box30129_10_gram79_run0_eq

def box30129_10_gram79 : Tree 12 := .close 14 0x82545482854242b8b498b4858254984285424285b265985482544251
private theorem box30129_10_gram79_checked : box30129_10_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram78_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram79_run (by decide +kernel)

private def box30129_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram78_right.bind (run row30129Orientation.signs 32 0x4062405250b1b56165416450b120612061ba42b8a6b564b560b5ba85b265b194b054b482b562b062406260524052614250425041b28440626052502164b8b49864b52194984264b842b8b485b2659854915465824251))).map Grid.toRows)
private def box30129_10_gram80_run0 : Option (Grid 12) := box30129_10_gram80_run0Rows.map Grid.ofRows
private theorem box30129_10_gram80_run0_eq : (box30129_10_gram78_right.bind (run row30129Orientation.signs 32 0x4062405250b1b56165416450b120612061ba42b8a6b564b560b5ba85b265b194b054b482b562b062406260524052614250425041b28440626052502164b8b49864b52194984264b842b8b485b2659854915465824251)) = box30129_10_gram80_run0 := by decide +kernel

private def box30129_10_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram80_run0.bind (run row30129Orientation.signs 11 0x4062405250b1b56165416450b120612061ba42b8a6b5))).map Grid.toRows)
private def box30129_10_gram80_run32 : Option (Grid 12) := box30129_10_gram80_run32Rows.map Grid.ofRows
private theorem box30129_10_gram80_run32_eq : (box30129_10_gram80_run0.bind (run row30129Orientation.signs 11 0x4062405250b1b56165416450b120612061ba42b8a6b5)) = box30129_10_gram80_run32 := by decide +kernel

private theorem box30129_10_gram80_run : box30129_10_gram78_right.bind (run row30129Orientation.signs 43 0x4062405250b1b56165416450b120612061ba42b8a6b564b560b5ba85b265b194b054b482b562b062406260524052614250425041b28440626052502164b8b49864b52194984264b842b8b485b2659854915465824251) = box30129_10_gram80_run32 :=
  run_from_eq row30129Orientation.signs 32 11 0x4062405250b1b56165416450b120612061ba42b8a6b564b560b5ba85b265b194b054b482b562b062406260524052614250425041b28440626052502164b8b49864b52194984264b842b8b485b2659854915465824251 box30129_10_gram80_run0_eq (box30129_10_gram80_run32_eq)

def box30129_10_gram80 : Tree 12 := .close 43 0x4062405250b1b56165416450b120612061ba42b8a6b564b560b5ba85b265b194b054b482b562b062406260524052614250425041b28440626052502164b8b49864b52194984264b842b8b485b2659854915465824251
private theorem box30129_10_gram80_checked : box30129_10_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram80_run (by decide +kernel)

def box30129_10_gram78 : Tree 12 := .split 13 0x86b52194658286b5658286b56582425142b886b5b485b2856582 4 5 (94945605382629) box30129_10_gram79 box30129_10_gram80
private theorem box30129_10_gram78_checked : box30129_10_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram77_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram78_run box30129_10_gram78_left_eq box30129_10_gram78_right_eq box30129_10_gram79_checked box30129_10_gram80_checked

private def box30129_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram77_right.bind (run row30129Orientation.signs 32 0x81b6b18686b561b5b185618581658194b184658285628652815261526142984186b56485218598b4819465828562865281524251b48786b598b42194b75465828652425164b842b886b5b485b2852194658286524251))).map Grid.toRows)
private def box30129_10_gram81_run0 : Option (Grid 12) := box30129_10_gram81_run0Rows.map Grid.ofRows
private theorem box30129_10_gram81_run0_eq : (box30129_10_gram77_right.bind (run row30129Orientation.signs 32 0x81b6b18686b561b5b185618581658194b184658285628652815261526142984186b56485218598b4819465828562865281524251b48786b598b42194b75465828652425164b842b886b5b485b2852194658286524251)) = box30129_10_gram81_run0 := by decide +kernel

private def box30129_10_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram81_run0.bind (run row30129Orientation.signs 11 0x81b6b18686b561b5b185618581658194b18465828562))).map Grid.toRows)
private def box30129_10_gram81_run32 : Option (Grid 12) := box30129_10_gram81_run32Rows.map Grid.ofRows
private theorem box30129_10_gram81_run32_eq : (box30129_10_gram81_run0.bind (run row30129Orientation.signs 11 0x81b6b18686b561b5b185618581658194b18465828562)) = box30129_10_gram81_run32 := by decide +kernel

private theorem box30129_10_gram81_run : box30129_10_gram77_right.bind (run row30129Orientation.signs 43 0x81b6b18686b561b5b185618581658194b184658285628652815261526142984186b56485218598b4819465828562865281524251b48786b598b42194b75465828652425164b842b886b5b485b2852194658286524251) = box30129_10_gram81_run32 :=
  run_from_eq row30129Orientation.signs 32 11 0x81b6b18686b561b5b185618581658194b184658285628652815261526142984186b56485218598b4819465828562865281524251b48786b598b42194b75465828652425164b842b886b5b485b2852194658286524251 box30129_10_gram81_run0_eq (box30129_10_gram81_run32_eq)

def box30129_10_gram81 : Tree 12 := .close 43 0x81b6b18686b561b5b185618581658194b184658285628652815261526142984186b56485218598b4819465828562865281524251b48786b598b42194b75465828652425164b842b886b5b485b2852194658286524251
private theorem box30129_10_gram81_checked : box30129_10_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram81_run (by decide +kernel)

def box30129_10_gram77 : Tree 12 := .split 9 0x42b886b5b265658286b5658286b565828652 5 8 (-54604030857070) box30129_10_gram78 box30129_10_gram81
private theorem box30129_10_gram77_checked : box30129_10_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram76_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram77_run box30129_10_gram77_left_eq box30129_10_gram77_right_eq box30129_10_gram78_checked box30129_10_gram81_checked

private def box30129_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram76_right.bind (run row30129Orientation.signs 6 0x42512194425142b8b2656582))).map Grid.toRows)
private def box30129_10_gram82_run0 : Option (Grid 12) := box30129_10_gram82_run0Rows.map Grid.ofRows
private theorem box30129_10_gram82_run0_eq : (box30129_10_gram76_right.bind (run row30129Orientation.signs 6 0x42512194425142b8b2656582)) = box30129_10_gram82_run0 := by decide +kernel

private theorem box30129_10_gram82_run : box30129_10_gram76_right.bind (run row30129Orientation.signs 6 0x42512194425142b8b2656582) = box30129_10_gram82_run0 :=
  box30129_10_gram82_run0_eq

private def box30129_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram82_run0 0 0 5 8 (-54604030857070) false).map Grid.toRows)
private def box30129_10_gram82_left : Option (Grid 12) := box30129_10_gram82_leftRows.map Grid.ofRows
private theorem box30129_10_gram82_left_eq : splitChild? row30129Orientation.signs box30129_10_gram82_run0 0 0 5 8 (-54604030857070) false = box30129_10_gram82_left := by decide +kernel

private def box30129_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram82_run0 0 0 5 8 (-54604030857070) true).map Grid.toRows)
private def box30129_10_gram82_right : Option (Grid 12) := box30129_10_gram82_rightRows.map Grid.ofRows
private theorem box30129_10_gram82_right_eq : splitChild? row30129Orientation.signs box30129_10_gram82_run0 0 0 5 8 (-54604030857070) true = box30129_10_gram82_right := by decide +kernel

private def box30129_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram82_left.bind (run row30129Orientation.signs 24 0xb842425154b842b8b498b2656582984242b886b5b2656582b56286b2b284425142b8b4982194984242b8b485b2859852))).map Grid.toRows)
private def box30129_10_gram83_run0 : Option (Grid 12) := box30129_10_gram83_run0Rows.map Grid.ofRows
private theorem box30129_10_gram83_run0_eq : (box30129_10_gram82_left.bind (run row30129Orientation.signs 24 0xb842425154b842b8b498b2656582984242b886b5b2656582b56286b2b284425142b8b4982194984242b8b485b2859852)) = box30129_10_gram83_run0 := by decide +kernel

private theorem box30129_10_gram83_run : box30129_10_gram82_left.bind (run row30129Orientation.signs 24 0xb842425154b842b8b498b2656582984242b886b5b2656582b56286b2b284425142b8b4982194984242b8b485b2859852) = box30129_10_gram83_run0 :=
  box30129_10_gram83_run0_eq

def box30129_10_gram83 : Tree 12 := .close 24 0xb842425154b842b8b498b2656582984242b886b5b2656582b56286b2b284425142b8b4982194984242b8b485b2859852
private theorem box30129_10_gram83_checked : box30129_10_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram82_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram83_run (by decide +kernel)

private def box30129_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram82_right.bind (run row30129Orientation.signs 15 0x825454828542425142b8b487b285b2652194b754658242b886b5b4856582))).map Grid.toRows)
private def box30129_10_gram84_run0 : Option (Grid 12) := box30129_10_gram84_run0Rows.map Grid.ofRows
private theorem box30129_10_gram84_run0_eq : (box30129_10_gram82_right.bind (run row30129Orientation.signs 15 0x825454828542425142b8b487b285b2652194b754658242b886b5b4856582)) = box30129_10_gram84_run0 := by decide +kernel

private theorem box30129_10_gram84_run : box30129_10_gram82_right.bind (run row30129Orientation.signs 15 0x825454828542425142b8b487b285b2652194b754658242b886b5b4856582) = box30129_10_gram84_run0 :=
  box30129_10_gram84_run0_eq

def box30129_10_gram84 : Tree 12 := .close 15 0x825454828542425142b8b487b285b2652194b754658242b886b5b4856582
private theorem box30129_10_gram84_checked : box30129_10_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram82_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram84_run (by decide +kernel)

def box30129_10_gram82 : Tree 12 := .split 6 0x42512194425142b8b2656582 5 8 (-54604030857070) box30129_10_gram83 box30129_10_gram84
private theorem box30129_10_gram82_checked : box30129_10_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram76_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram82_run box30129_10_gram82_left_eq box30129_10_gram82_right_eq box30129_10_gram83_checked box30129_10_gram84_checked

def box30129_10_gram76 : Tree 12 := .split 2 0xb4859154 2 8 (-100718128811785) box30129_10_gram77 box30129_10_gram82
private theorem box30129_10_gram76_checked : box30129_10_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram74_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram76_run box30129_10_gram76_left_eq box30129_10_gram76_right_eq box30129_10_gram77_checked box30129_10_gram82_checked

def box30129_10_gram74 : Tree 12 := .split 0 0x0 4 5 (72829797055200) box30129_10_gram75 box30129_10_gram76
private theorem box30129_10_gram74_checked : box30129_10_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram60_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram74_run box30129_10_gram74_left_eq box30129_10_gram74_right_eq box30129_10_gram75_checked box30129_10_gram76_checked

def box30129_10_gram60 : Tree 12 := .split 0 0x0 5 8 (-84802342849890) box30129_10_gram61 box30129_10_gram74
theorem box30129_10_gram60_checked : box30129_10_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram60_run box30129_10_gram60_left_eq box30129_10_gram60_right_eq box30129_10_gram61_checked box30129_10_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
