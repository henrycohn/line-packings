module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds

/-! # Gram checks for row 30129 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram64_left.bind (run row30129Orientation.signs 9 0x42b8b2a5a28585baba8585ba86b5ba85b485))).map Grid.toRows)
private def box30129_11_gram65_run0 : Option (Grid 12) := box30129_11_gram65_run0Rows.map Grid.ofRows
private theorem box30129_11_gram65_run0_eq : (box30129_11_gram64_left.bind (run row30129Orientation.signs 9 0x42b8b2a5a28585baba8585ba86b5ba85b485)) = box30129_11_gram65_run0 := by decide +kernel

private theorem box30129_11_gram65_run : box30129_11_gram64_left.bind (run row30129Orientation.signs 9 0x42b8b2a5a28585baba8585ba86b5ba85b485) = box30129_11_gram65_run0 :=
  box30129_11_gram65_run0_eq

private def box30129_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram65_run0 0 0 4 5 (73370335857619) false).map Grid.toRows)
private def box30129_11_gram65_left : Option (Grid 12) := box30129_11_gram65_leftRows.map Grid.ofRows
private theorem box30129_11_gram65_left_eq : splitChild? row30129Orientation.signs box30129_11_gram65_run0 0 0 4 5 (73370335857619) false = box30129_11_gram65_left := by decide +kernel

private def box30129_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram65_run0 0 0 4 5 (73370335857619) true).map Grid.toRows)
private def box30129_11_gram65_right : Option (Grid 12) := box30129_11_gram65_rightRows.map Grid.ofRows
private theorem box30129_11_gram65_right_eq : splitChild? row30129Orientation.signs box30129_11_gram65_run0 0 0 4 5 (73370335857619) true = box30129_11_gram65_right := by decide +kernel

private def box30129_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram65_left.bind (run row30129Orientation.signs 12 0x91545491b495219498549154549142b872a5b49542959154))).map Grid.toRows)
private def box30129_11_gram66_run0 : Option (Grid 12) := box30129_11_gram66_run0Rows.map Grid.ofRows
private theorem box30129_11_gram66_run0_eq : (box30129_11_gram65_left.bind (run row30129Orientation.signs 12 0x91545491b495219498549154549142b872a5b49542959154)) = box30129_11_gram66_run0 := by decide +kernel

private theorem box30129_11_gram66_run : box30129_11_gram65_left.bind (run row30129Orientation.signs 12 0x91545491b495219498549154549142b872a5b49542959154) = box30129_11_gram66_run0 :=
  box30129_11_gram66_run0_eq

private def box30129_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram66_run0 0 0 2 8 (-102297059168270) false).map Grid.toRows)
private def box30129_11_gram66_left : Option (Grid 12) := box30129_11_gram66_leftRows.map Grid.ofRows
private theorem box30129_11_gram66_left_eq : splitChild? row30129Orientation.signs box30129_11_gram66_run0 0 0 2 8 (-102297059168270) false = box30129_11_gram66_left := by decide +kernel

private def box30129_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram66_run0 0 0 2 8 (-102297059168270) true).map Grid.toRows)
private def box30129_11_gram66_right : Option (Grid 12) := box30129_11_gram66_rightRows.map Grid.ofRows
private theorem box30129_11_gram66_right_eq : splitChild? row30129Orientation.signs box30129_11_gram66_run0 0 0 2 8 (-102297059168270) true = box30129_11_gram66_right := by decide +kernel

private def box30129_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram66_left.bind (run row30129Orientation.signs 32 0x42b864b5b265b1947254215460547063b562b06240626052405276426542504250b1405142b8b49864b5b265b194b2847254b562b06260529842654250b142b8b49864b5b265b194b284b562b062b052984265426032321042b8b49864b5b265b2849254b5629842654264b842b8b49864b5b265b28492546582b56298425021317085ba42b8b265b2849254215486b2ba82654242b864b5a285b2656582549185ba64b8b498a2b5915486b2ba82b56298425491a2b571957594b28492549154b294b4989842549142b8))).map Grid.toRows)
private def box30129_11_gram67_run0 : Option (Grid 12) := box30129_11_gram67_run0Rows.map Grid.ofRows
private theorem box30129_11_gram67_run0_eq : (box30129_11_gram66_left.bind (run row30129Orientation.signs 32 0x42b864b5b265b1947254215460547063b562b06240626052405276426542504250b1405142b8b49864b5b265b194b2847254b562b06260529842654250b142b8b49864b5b265b194b284b562b062b052984265426032321042b8b49864b5b265b2849254b5629842654264b842b8b49864b5b265b28492546582b56298425021317085ba42b8b265b2849254215486b2ba82654242b864b5a285b2656582549185ba64b8b498a2b5915486b2ba82b56298425491a2b571957594b28492549154b294b4989842549142b8)) = box30129_11_gram67_run0 := by decide +kernel

private def box30129_11_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram67_run0.bind (run row30129Orientation.signs 32 0x42b864b5b265b1947254215460547063b562b06240626052405276426542504250b1405142b8b49864b5b265b194b2847254b562b06260529842654250b142b8b49864b5b265b194b284b562b062b052984265426032321042b8b49864b5b265b2849254b5629842654264b842b8b49864b5b265b28492546582b56298425021317085ba42b8b265b284))).map Grid.toRows)
private def box30129_11_gram67_run32 : Option (Grid 12) := box30129_11_gram67_run32Rows.map Grid.ofRows
private theorem box30129_11_gram67_run32_eq : (box30129_11_gram67_run0.bind (run row30129Orientation.signs 32 0x42b864b5b265b1947254215460547063b562b06240626052405276426542504250b1405142b8b49864b5b265b194b2847254b562b06260529842654250b142b8b49864b5b265b194b284b562b062b052984265426032321042b8b49864b5b265b2849254b5629842654264b842b8b49864b5b265b28492546582b56298425021317085ba42b8b265b284)) = box30129_11_gram67_run32 := by decide +kernel

private def box30129_11_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram67_run32.bind (run row30129Orientation.signs 32 0x42b864b5b265b1947254215460547063b562b06240626052405276426542504250b1405142b8b49864b5b265b194b2847254b562b06260529842654250b142b8b49864b5b265b194b284))).map Grid.toRows)
private def box30129_11_gram67_run64 : Option (Grid 12) := box30129_11_gram67_run64Rows.map Grid.ofRows
private theorem box30129_11_gram67_run64_eq : (box30129_11_gram67_run32.bind (run row30129Orientation.signs 32 0x42b864b5b265b1947254215460547063b562b06240626052405276426542504250b1405142b8b49864b5b265b194b2847254b562b06260529842654250b142b8b49864b5b265b194b284)) = box30129_11_gram67_run64 := by decide +kernel

private def box30129_11_gram67_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram67_run64.bind (run row30129Orientation.signs 5 0x42b864b5b265b1947254))).map Grid.toRows)
private def box30129_11_gram67_run96 : Option (Grid 12) := box30129_11_gram67_run96Rows.map Grid.ofRows
private theorem box30129_11_gram67_run96_eq : (box30129_11_gram67_run64.bind (run row30129Orientation.signs 5 0x42b864b5b265b1947254)) = box30129_11_gram67_run96 := by decide +kernel

private theorem box30129_11_gram67_run : box30129_11_gram66_left.bind (run row30129Orientation.signs 101 0x42b864b5b265b1947254215460547063b562b06240626052405276426542504250b1405142b8b49864b5b265b194b2847254b562b06260529842654250b142b8b49864b5b265b194b284b562b062b052984265426032321042b8b49864b5b265b2849254b5629842654264b842b8b49864b5b265b28492546582b56298425021317085ba42b8b265b2849254215486b2ba82654242b864b5a285b2656582549185ba64b8b498a2b5915486b2ba82b56298425491a2b571957594b28492549154b294b4989842549142b8) = box30129_11_gram67_run96 :=
  run_from_eq row30129Orientation.signs 32 69 0x42b864b5b265b1947254215460547063b562b06240626052405276426542504250b1405142b8b49864b5b265b194b2847254b562b06260529842654250b142b8b49864b5b265b194b284b562b062b052984265426032321042b8b49864b5b265b2849254b5629842654264b842b8b49864b5b265b28492546582b56298425021317085ba42b8b265b2849254215486b2ba82654242b864b5a285b2656582549185ba64b8b498a2b5915486b2ba82b56298425491a2b571957594b28492549154b294b4989842549142b8 box30129_11_gram67_run0_eq (run_from_eq row30129Orientation.signs 32 37 0x42b864b5b265b1947254215460547063b562b06240626052405276426542504250b1405142b8b49864b5b265b194b2847254b562b06260529842654250b142b8b49864b5b265b194b284b562b062b052984265426032321042b8b49864b5b265b2849254b5629842654264b842b8b49864b5b265b28492546582b56298425021317085ba42b8b265b284 box30129_11_gram67_run32_eq (run_from_eq row30129Orientation.signs 32 5 0x42b864b5b265b1947254215460547063b562b06240626052405276426542504250b1405142b8b49864b5b265b194b2847254b562b06260529842654250b142b8b49864b5b265b194b284 box30129_11_gram67_run64_eq (box30129_11_gram67_run96_eq)))

private def box30129_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram67_run96 0 0 5 8 (-110198975976690) false).map Grid.toRows)
private def box30129_11_gram67_left : Option (Grid 12) := box30129_11_gram67_leftRows.map Grid.ofRows
private theorem box30129_11_gram67_left_eq : splitChild? row30129Orientation.signs box30129_11_gram67_run96 0 0 5 8 (-110198975976690) false = box30129_11_gram67_left := by decide +kernel

private def box30129_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram67_run96 0 0 5 8 (-110198975976690) true).map Grid.toRows)
private def box30129_11_gram67_right : Option (Grid 12) := box30129_11_gram67_rightRows.map Grid.ofRows
private theorem box30129_11_gram67_right_eq : splitChild? row30129Orientation.signs box30129_11_gram67_run96 0 0 5 8 (-110198975976690) true = box30129_11_gram67_right := by decide +kernel

private def box30129_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram67_left.bind (run row30129Orientation.signs 13 0x5064605460734062405276426542504250b17041645071207210))).map Grid.toRows)
private def box30129_11_gram68_run0 : Option (Grid 12) := box30129_11_gram68_run0Rows.map Grid.ofRows
private theorem box30129_11_gram68_run0_eq : (box30129_11_gram67_left.bind (run row30129Orientation.signs 13 0x5064605460734062405276426542504250b17041645071207210)) = box30129_11_gram68_run0 := by decide +kernel

private theorem box30129_11_gram68_run : box30129_11_gram67_left.bind (run row30129Orientation.signs 13 0x5064605460734062405276426542504250b17041645071207210) = box30129_11_gram68_run0 :=
  box30129_11_gram68_run0_eq

def box30129_11_gram68 : Tree 12 := .close 13 0x5064605460734062405276426542504250b17041645071207210
private theorem box30129_11_gram68_checked : box30129_11_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram68_run (by decide +kernel)

private def box30129_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram67_right.bind (run row30129Orientation.signs 13 0x5064605460734062405276426542504250b17041645071207210))).map Grid.toRows)
private def box30129_11_gram69_run0 : Option (Grid 12) := box30129_11_gram69_run0Rows.map Grid.ofRows
private theorem box30129_11_gram69_run0_eq : (box30129_11_gram67_right.bind (run row30129Orientation.signs 13 0x5064605460734062405276426542504250b17041645071207210)) = box30129_11_gram69_run0 := by decide +kernel

private theorem box30129_11_gram69_run : box30129_11_gram67_right.bind (run row30129Orientation.signs 13 0x5064605460734062405276426542504250b17041645071207210) = box30129_11_gram69_run0 :=
  box30129_11_gram69_run0_eq

def box30129_11_gram69 : Tree 12 := .close 13 0x5064605460734062405276426542504250b17041645071207210
private theorem box30129_11_gram69_checked : box30129_11_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram69_run (by decide +kernel)

def box30129_11_gram67 : Tree 12 := .split 101 0x42b864b5b265b1947254215460547063b562b06240626052405276426542504250b1405142b8b49864b5b265b194b2847254b562b06260529842654250b142b8b49864b5b265b194b284b562b062b052984265426032321042b8b49864b5b265b2849254b5629842654264b842b8b49864b5b265b28492546582b56298425021317085ba42b8b265b2849254215486b2ba82654242b864b5a285b2656582549185ba64b8b498a2b5915486b2ba82b56298425491a2b571957594b28492549154b294b4989842549142b8 5 8 (-110198975976690) box30129_11_gram68 box30129_11_gram69
private theorem box30129_11_gram67_checked : box30129_11_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram67_run box30129_11_gram67_left_eq box30129_11_gram67_right_eq box30129_11_gram68_checked box30129_11_gram69_checked

private def box30129_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram66_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491))).map Grid.toRows)
private def box30129_11_gram70_run0 : Option (Grid 12) := box30129_11_gram70_run0Rows.map Grid.ofRows
private theorem box30129_11_gram70_run0_eq : (box30129_11_gram66_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491)) = box30129_11_gram70_run0 := by decide +kernel

private theorem box30129_11_gram70_run : box30129_11_gram66_right.bind (run row30129Orientation.signs 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491) = box30129_11_gram70_run0 :=
  box30129_11_gram70_run0_eq

def box30129_11_gram70 : Tree 12 := .close 10 0xa482a45242b8a2b582b5b2a5a285b284b2545491
private theorem box30129_11_gram70_checked : box30129_11_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram70_run (by decide +kernel)

def box30129_11_gram66 : Tree 12 := .split 12 0x91545491b495219498549154549142b872a5b49542959154 2 8 (-102297059168270) box30129_11_gram67 box30129_11_gram70
private theorem box30129_11_gram66_checked : box30129_11_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram66_run box30129_11_gram66_left_eq box30129_11_gram66_right_eq box30129_11_gram67_checked box30129_11_gram70_checked

private def box30129_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram65_right.bind (run row30129Orientation.signs 10 0x4251b1942194425142b8b4852194985491544251))).map Grid.toRows)
private def box30129_11_gram71_run0 : Option (Grid 12) := box30129_11_gram71_run0Rows.map Grid.ofRows
private theorem box30129_11_gram71_run0_eq : (box30129_11_gram65_right.bind (run row30129Orientation.signs 10 0x4251b1942194425142b8b4852194985491544251)) = box30129_11_gram71_run0 := by decide +kernel

private theorem box30129_11_gram71_run : box30129_11_gram65_right.bind (run row30129Orientation.signs 10 0x4251b1942194425142b8b4852194985491544251) = box30129_11_gram71_run0 :=
  box30129_11_gram71_run0_eq

private def box30129_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram71_run0 0 0 2 8 (-102297059168270) false).map Grid.toRows)
private def box30129_11_gram71_left : Option (Grid 12) := box30129_11_gram71_leftRows.map Grid.ofRows
private theorem box30129_11_gram71_left_eq : splitChild? row30129Orientation.signs box30129_11_gram71_run0 0 0 2 8 (-102297059168270) false = box30129_11_gram71_left := by decide +kernel

private def box30129_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram71_run0 0 0 2 8 (-102297059168270) true).map Grid.toRows)
private def box30129_11_gram71_right : Option (Grid 12) := box30129_11_gram71_rightRows.map Grid.ofRows
private theorem box30129_11_gram71_right_eq : splitChild? row30129Orientation.signs box30129_11_gram71_run0 0 0 2 8 (-102297059168270) true = box30129_11_gram71_right := by decide +kernel

private def box30129_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram71_left.bind (run row30129Orientation.signs 3 0x3120219442b8))).map Grid.toRows)
private def box30129_11_gram72_run0 : Option (Grid 12) := box30129_11_gram72_run0Rows.map Grid.ofRows
private theorem box30129_11_gram72_run0_eq : (box30129_11_gram71_left.bind (run row30129Orientation.signs 3 0x3120219442b8)) = box30129_11_gram72_run0 := by decide +kernel

private theorem box30129_11_gram72_run : box30129_11_gram71_left.bind (run row30129Orientation.signs 3 0x3120219442b8) = box30129_11_gram72_run0 :=
  box30129_11_gram72_run0_eq

private def box30129_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram72_run0 0 0 5 8 (-111845513304618) false).map Grid.toRows)
private def box30129_11_gram72_left : Option (Grid 12) := box30129_11_gram72_leftRows.map Grid.ofRows
private theorem box30129_11_gram72_left_eq : splitChild? row30129Orientation.signs box30129_11_gram72_run0 0 0 5 8 (-111845513304618) false = box30129_11_gram72_left := by decide +kernel

private def box30129_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram72_run0 0 0 5 8 (-111845513304618) true).map Grid.toRows)
private def box30129_11_gram72_right : Option (Grid 12) := box30129_11_gram72_rightRows.map Grid.ofRows
private theorem box30129_11_gram72_right_eq : splitChild? row30129Orientation.signs box30129_11_gram72_run0 0 0 5 8 (-111845513304618) true = box30129_11_gram72_right := by decide +kernel

private def box30129_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram72_left.bind (run row30129Orientation.signs 32 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120612064b572647063b0624062a95260527642654250b1645142517230321054b842b864b5b2a572a57195ba85a28591547063b0626152b05276426542603276a16451b251425150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a57195ba85a28572859154a6b265b26152a052a6426542b251425150213120321085ba54b842b861b87598a9b5a6b564b5a2b581b521b5b2a5ba85a28598b4b294b19465b2a4526142b25185ba64b854b842b8b5a886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_11_gram73_run0 : Option (Grid 12) := box30129_11_gram73_run0Rows.map Grid.ofRows
private theorem box30129_11_gram73_run0_eq : (box30129_11_gram72_left.bind (run row30129Orientation.signs 32 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120612064b572647063b0624062a95260527642654250b1645142517230321054b842b864b5b2a572a57195ba85a28591547063b0626152b05276426542603276a16451b251425150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a57195ba85a28572859154a6b265b26152a052a6426542b251425150213120321085ba54b842b861b87598a9b5a6b564b5a2b581b521b5b2a5ba85a28598b4b294b19465b2a4526142b25185ba64b854b842b8b5a886b5b2a5ba85b485a285b185)) = box30129_11_gram73_run0 := by decide +kernel

private def box30129_11_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram73_run0.bind (run row30129Orientation.signs 32 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120612064b572647063b0624062a95260527642654250b1645142517230321054b842b864b5b2a572a57195ba85a28591547063b0626152b05276426542603276a16451b251425150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a57195ba85a28572859154a6b265b26152a052a6426542b2514251502131203210))).map Grid.toRows)
private def box30129_11_gram73_run32 : Option (Grid 12) := box30129_11_gram73_run32Rows.map Grid.ofRows
private theorem box30129_11_gram73_run32_eq : (box30129_11_gram73_run0.bind (run row30129Orientation.signs 32 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120612064b572647063b0624062a95260527642654250b1645142517230321054b842b864b5b2a572a57195ba85a28591547063b0626152b05276426542603276a16451b251425150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a57195ba85a28572859154a6b265b26152a052a6426542b2514251502131203210)) = box30129_11_gram73_run32 := by decide +kernel

private def box30129_11_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram73_run32.bind (run row30129Orientation.signs 32 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120612064b572647063b0624062a95260527642654250b1645142517230321054b842b864b5b2a572a57195ba85a28591547063b0626152b05276426542603276a1))).map Grid.toRows)
private def box30129_11_gram73_run64 : Option (Grid 12) := box30129_11_gram73_run64Rows.map Grid.ofRows
private theorem box30129_11_gram73_run64_eq : (box30129_11_gram73_run32.bind (run row30129Orientation.signs 32 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120612064b572647063b0624062a95260527642654250b1645142517230321054b842b864b5b2a572a57195ba85a28591547063b0626152b05276426542603276a1)) = box30129_11_gram73_run64 := by decide +kernel

private def box30129_11_gram73_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram73_run64.bind (run row30129Orientation.signs 23 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120))).map Grid.toRows)
private def box30129_11_gram73_run96 : Option (Grid 12) := box30129_11_gram73_run96Rows.map Grid.ofRows
private theorem box30129_11_gram73_run96_eq : (box30129_11_gram73_run64.bind (run row30129Orientation.signs 23 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120)) = box30129_11_gram73_run96 := by decide +kernel

private theorem box30129_11_gram73_run : box30129_11_gram72_left.bind (run row30129Orientation.signs 119 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120612064b572647063b0624062a95260527642654250b1645142517230321054b842b864b5b2a572a57195ba85a28591547063b0626152b05276426542603276a16451b251425150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a57195ba85a28572859154a6b265b26152a052a6426542b251425150213120321085ba54b842b861b87598a9b5a6b564b5a2b581b521b5b2a5ba85a28598b4b294b19465b2a4526142b25185ba64b854b842b8b5a886b5b2a5ba85b485a285b185) = box30129_11_gram73_run96 :=
  run_from_eq row30129Orientation.signs 32 87 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120612064b572647063b0624062a95260527642654250b1645142517230321054b842b864b5b2a572a57195ba85a28591547063b0626152b05276426542603276a16451b251425150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a57195ba85a28572859154a6b265b26152a052a6426542b251425150213120321085ba54b842b861b87598a9b5a6b564b5a2b581b521b5b2a5ba85a28598b4b294b19465b2a4526142b25185ba64b854b842b8b5a886b5b2a5ba85b485a285b185 box30129_11_gram73_run0_eq (run_from_eq row30129Orientation.signs 32 55 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120612064b572647063b0624062a95260527642654250b1645142517230321054b842b864b5b2a572a57195ba85a28591547063b0626152b05276426542603276a16451b251425150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a57195ba85a28572859154a6b265b26152a052a6426542b2514251502131203210 box30129_11_gram73_run32_eq (run_from_eq row30129Orientation.signs 32 23 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120612064b572647063b0624062a95260527642654250b1645142517230321054b842b864b5b2a572a57195ba85a28591547063b0626152b05276426542603276a1 box30129_11_gram73_run64_eq (box30129_11_gram73_run96_eq)))

def box30129_11_gram73 : Tree 12 := .close 119 0x741070b940b990a77195b06560737063905260524052764265425042a0b150b1b7a1a07164517541704172307120612064b572647063b0624062a95260527642654250b1645142517230321054b842b864b5b2a572a57195ba85a28591547063b0626152b05276426542603276a16451b251425150213120321085ba54b842b864b5a2b5a1b561b521b5b2a572a57195ba85a28572859154a6b265b26152a052a6426542b251425150213120321085ba54b842b861b87598a9b5a6b564b5a2b581b521b5b2a5ba85a28598b4b294b19465b2a4526142b25185ba64b854b842b8b5a886b5b2a5ba85b485a285b185
private theorem box30129_11_gram73_checked : box30129_11_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram73_run (by decide +kernel)

private def box30129_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram72_right.bind (run row30129Orientation.signs 4 0x42b8b2a5a285b185))).map Grid.toRows)
private def box30129_11_gram74_run0 : Option (Grid 12) := box30129_11_gram74_run0Rows.map Grid.ofRows
private theorem box30129_11_gram74_run0_eq : (box30129_11_gram72_right.bind (run row30129Orientation.signs 4 0x42b8b2a5a285b185)) = box30129_11_gram74_run0 := by decide +kernel

private theorem box30129_11_gram74_run : box30129_11_gram72_right.bind (run row30129Orientation.signs 4 0x42b8b2a5a285b185) = box30129_11_gram74_run0 :=
  box30129_11_gram74_run0_eq

private def box30129_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram74_run0 0 0 4 5 (95243459325047) false).map Grid.toRows)
private def box30129_11_gram74_left : Option (Grid 12) := box30129_11_gram74_leftRows.map Grid.ofRows
private theorem box30129_11_gram74_left_eq : splitChild? row30129Orientation.signs box30129_11_gram74_run0 0 0 4 5 (95243459325047) false = box30129_11_gram74_left := by decide +kernel

private def box30129_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram74_run0 0 0 4 5 (95243459325047) true).map Grid.toRows)
private def box30129_11_gram74_right : Option (Grid 12) := box30129_11_gram74_rightRows.map Grid.ofRows
private theorem box30129_11_gram74_right_eq : splitChild? row30129Orientation.signs box30129_11_gram74_run0 0 0 4 5 (95243459325047) true = box30129_11_gram74_right := by decide +kernel

private def box30129_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram74_left.bind (run row30129Orientation.signs 8 0x603232103120321091542154a4524251))).map Grid.toRows)
private def box30129_11_gram75_run0 : Option (Grid 12) := box30129_11_gram75_run0Rows.map Grid.ofRows
private theorem box30129_11_gram75_run0_eq : (box30129_11_gram74_left.bind (run row30129Orientation.signs 8 0x603232103120321091542154a4524251)) = box30129_11_gram75_run0 := by decide +kernel

private theorem box30129_11_gram75_run : box30129_11_gram74_left.bind (run row30129Orientation.signs 8 0x603232103120321091542154a4524251) = box30129_11_gram75_run0 :=
  box30129_11_gram75_run0_eq

private def box30129_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram75_run0 0 0 2 8 (-119951068310510) false).map Grid.toRows)
private def box30129_11_gram75_left : Option (Grid 12) := box30129_11_gram75_leftRows.map Grid.ofRows
private theorem box30129_11_gram75_left_eq : splitChild? row30129Orientation.signs box30129_11_gram75_run0 0 0 2 8 (-119951068310510) false = box30129_11_gram75_left := by decide +kernel

private def box30129_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram75_run0 0 0 2 8 (-119951068310510) true).map Grid.toRows)
private def box30129_11_gram75_right : Option (Grid 12) := box30129_11_gram75_rightRows.map Grid.ofRows
private theorem box30129_11_gram75_right_eq : splitChild? row30129Orientation.signs box30129_11_gram75_run0 0 0 2 8 (-119951068310510) true = box30129_11_gram75_right := by decide +kernel

private def box30129_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram75_left.bind (run row30129Orientation.signs 32 0x60737642604264514051704171206120721042b864b572a57195b2657564706350b26582b482b562b06240626052405250b1645164b5b185b265b194b284765486b26582b482b06281526152b05260325021321061ba64b842b8a6b564b5ba85b265b19486b26582b482b5626152a6423120321064b886b564b5b265b2842154a6826582b482a48264b842b8b265b29442b8b49886b5a28565829842))).map Grid.toRows)
private def box30129_11_gram76_run0 : Option (Grid 12) := box30129_11_gram76_run0Rows.map Grid.ofRows
private theorem box30129_11_gram76_run0_eq : (box30129_11_gram75_left.bind (run row30129Orientation.signs 32 0x60737642604264514051704171206120721042b864b572a57195b2657564706350b26582b482b562b06240626052405250b1645164b5b185b265b194b284765486b26582b482b06281526152b05260325021321061ba64b842b8a6b564b5ba85b265b19486b26582b482b5626152a6423120321064b886b564b5b265b2842154a6826582b482a48264b842b8b265b29442b8b49886b5a28565829842)) = box30129_11_gram76_run0 := by decide +kernel

private def box30129_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram76_run0.bind (run row30129Orientation.signs 32 0x60737642604264514051704171206120721042b864b572a57195b2657564706350b26582b482b562b06240626052405250b1645164b5b185b265b194b284765486b26582b482b06281526152b05260325021321061ba64b842b8a6b5))).map Grid.toRows)
private def box30129_11_gram76_run32 : Option (Grid 12) := box30129_11_gram76_run32Rows.map Grid.ofRows
private theorem box30129_11_gram76_run32_eq : (box30129_11_gram76_run0.bind (run row30129Orientation.signs 32 0x60737642604264514051704171206120721042b864b572a57195b2657564706350b26582b482b562b06240626052405250b1645164b5b185b265b194b284765486b26582b482b06281526152b05260325021321061ba64b842b8a6b5)) = box30129_11_gram76_run32 := by decide +kernel

private def box30129_11_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram76_run32.bind (run row30129Orientation.signs 14 0x60737642604264514051704171206120721042b864b572a57195b265))).map Grid.toRows)
private def box30129_11_gram76_run64 : Option (Grid 12) := box30129_11_gram76_run64Rows.map Grid.ofRows
private theorem box30129_11_gram76_run64_eq : (box30129_11_gram76_run32.bind (run row30129Orientation.signs 14 0x60737642604264514051704171206120721042b864b572a57195b265)) = box30129_11_gram76_run64 := by decide +kernel

private theorem box30129_11_gram76_run : box30129_11_gram75_left.bind (run row30129Orientation.signs 78 0x60737642604264514051704171206120721042b864b572a57195b2657564706350b26582b482b562b06240626052405250b1645164b5b185b265b194b284765486b26582b482b06281526152b05260325021321061ba64b842b8a6b564b5ba85b265b19486b26582b482b5626152a6423120321064b886b564b5b265b2842154a6826582b482a48264b842b8b265b29442b8b49886b5a28565829842) = box30129_11_gram76_run64 :=
  run_from_eq row30129Orientation.signs 32 46 0x60737642604264514051704171206120721042b864b572a57195b2657564706350b26582b482b562b06240626052405250b1645164b5b185b265b194b284765486b26582b482b06281526152b05260325021321061ba64b842b8a6b564b5ba85b265b19486b26582b482b5626152a6423120321064b886b564b5b265b2842154a6826582b482a48264b842b8b265b29442b8b49886b5a28565829842 box30129_11_gram76_run0_eq (run_from_eq row30129Orientation.signs 32 14 0x60737642604264514051704171206120721042b864b572a57195b2657564706350b26582b482b562b06240626052405250b1645164b5b185b265b194b284765486b26582b482b06281526152b05260325021321061ba64b842b8a6b5 box30129_11_gram76_run32_eq (box30129_11_gram76_run64_eq))

def box30129_11_gram76 : Tree 12 := .close 78 0x60737642604264514051704171206120721042b864b572a57195b2657564706350b26582b482b562b06240626052405250b1645164b5b185b265b194b284765486b26582b482b06281526152b05260325021321061ba64b842b8a6b564b5ba85b265b19486b26582b482b5626152a6423120321064b886b564b5b265b2842154a6826582b482a48264b842b8b265b29442b8b49886b5a28565829842
private theorem box30129_11_gram76_checked : box30129_11_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram76_run (by decide +kernel)

private def box30129_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram75_right.bind (run row30129Orientation.signs 32 0x217071207210719575a472a4756470636582a4826482605286427642654250b16451502161ba64b842b8a6b5a4b5a2b5ba8572a4b1942194b284a6b286b265b2ba82a682b482a482b562b062615242b8a2b5b2a572a5a285b2846582b482))).map Grid.toRows)
private def box30129_11_gram77_run0 : Option (Grid 12) := box30129_11_gram77_run0Rows.map Grid.ofRows
private theorem box30129_11_gram77_run0_eq : (box30129_11_gram75_right.bind (run row30129Orientation.signs 32 0x217071207210719575a472a4756470636582a4826482605286427642654250b16451502161ba64b842b8a6b5a4b5a2b5ba8572a4b1942194b284a6b286b265b2ba82a682b482a482b562b062615242b8a2b5b2a572a5a285b2846582b482)) = box30129_11_gram77_run0 := by decide +kernel

private def box30129_11_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram77_run0.bind (run row30129Orientation.signs 15 0x217071207210719575a472a4756470636582a48264826052864276426542))).map Grid.toRows)
private def box30129_11_gram77_run32 : Option (Grid 12) := box30129_11_gram77_run32Rows.map Grid.ofRows
private theorem box30129_11_gram77_run32_eq : (box30129_11_gram77_run0.bind (run row30129Orientation.signs 15 0x217071207210719575a472a4756470636582a48264826052864276426542)) = box30129_11_gram77_run32 := by decide +kernel

private theorem box30129_11_gram77_run : box30129_11_gram75_right.bind (run row30129Orientation.signs 47 0x217071207210719575a472a4756470636582a4826482605286427642654250b16451502161ba64b842b8a6b5a4b5a2b5ba8572a4b1942194b284a6b286b265b2ba82a682b482a482b562b062615242b8a2b5b2a572a5a285b2846582b482) = box30129_11_gram77_run32 :=
  run_from_eq row30129Orientation.signs 32 15 0x217071207210719575a472a4756470636582a4826482605286427642654250b16451502161ba64b842b8a6b5a4b5a2b5ba8572a4b1942194b284a6b286b265b2ba82a682b482a482b562b062615242b8a2b5b2a572a5a285b2846582b482 box30129_11_gram77_run0_eq (box30129_11_gram77_run32_eq)

def box30129_11_gram77 : Tree 12 := .close 47 0x217071207210719575a472a4756470636582a4826482605286427642654250b16451502161ba64b842b8a6b5a4b5a2b5ba8572a4b1942194b284a6b286b265b2ba82a682b482a482b562b062615242b8a2b5b2a572a5a285b2846582b482
private theorem box30129_11_gram77_checked : box30129_11_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram77_run (by decide +kernel)

def box30129_11_gram75 : Tree 12 := .split 8 0x603232103120321091542154a4524251 2 8 (-119951068310510) box30129_11_gram76 box30129_11_gram77
private theorem box30129_11_gram75_checked : box30129_11_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram74_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram75_run box30129_11_gram75_left_eq box30129_11_gram75_right_eq box30129_11_gram76_checked box30129_11_gram77_checked

private def box30129_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram74_right.bind (run row30129Orientation.signs 32 0xb16565b4b194b5646582b562b46286b16451612042b864b561b560b5b265b165b2846154b05486b2b06240626152605240526542504250b1645161ba42b8a6b564b581b5ba85b265b0546582b562b0624062b0526052a642614250b140515021b284215486b2b062a4526152504242b864b5b265a6826582b05264b886b260323210b194b284502131203210b485b294219491544251))).map Grid.toRows)
private def box30129_11_gram78_run0 : Option (Grid 12) := box30129_11_gram78_run0Rows.map Grid.ofRows
private theorem box30129_11_gram78_run0_eq : (box30129_11_gram74_right.bind (run row30129Orientation.signs 32 0xb16565b4b194b5646582b562b46286b16451612042b864b561b560b5b265b165b2846154b05486b2b06240626152605240526542504250b1645161ba42b8a6b564b581b5ba85b265b0546582b562b0624062b0526052a642614250b140515021b284215486b2b062a4526152504242b864b5b265a6826582b05264b886b260323210b194b284502131203210b485b294219491544251)) = box30129_11_gram78_run0 := by decide +kernel

private def box30129_11_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram78_run0.bind (run row30129Orientation.signs 32 0xb16565b4b194b5646582b562b46286b16451612042b864b561b560b5b265b165b2846154b05486b2b06240626152605240526542504250b1645161ba42b8a6b564b581b5ba85b265b0546582b562b0624062b0526052))).map Grid.toRows)
private def box30129_11_gram78_run32 : Option (Grid 12) := box30129_11_gram78_run32Rows.map Grid.ofRows
private theorem box30129_11_gram78_run32_eq : (box30129_11_gram78_run0.bind (run row30129Orientation.signs 32 0xb16565b4b194b5646582b562b46286b16451612042b864b561b560b5b265b165b2846154b05486b2b06240626152605240526542504250b1645161ba42b8a6b564b581b5ba85b265b0546582b562b0624062b0526052)) = box30129_11_gram78_run32 := by decide +kernel

private def box30129_11_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram78_run32.bind (run row30129Orientation.signs 11 0xb16565b4b194b5646582b562b46286b16451612042b8))).map Grid.toRows)
private def box30129_11_gram78_run64 : Option (Grid 12) := box30129_11_gram78_run64Rows.map Grid.ofRows
private theorem box30129_11_gram78_run64_eq : (box30129_11_gram78_run32.bind (run row30129Orientation.signs 11 0xb16565b4b194b5646582b562b46286b16451612042b8)) = box30129_11_gram78_run64 := by decide +kernel

private theorem box30129_11_gram78_run : box30129_11_gram74_right.bind (run row30129Orientation.signs 75 0xb16565b4b194b5646582b562b46286b16451612042b864b561b560b5b265b165b2846154b05486b2b06240626152605240526542504250b1645161ba42b8a6b564b581b5ba85b265b0546582b562b0624062b0526052a642614250b140515021b284215486b2b062a4526152504242b864b5b265a6826582b05264b886b260323210b194b284502131203210b485b294219491544251) = box30129_11_gram78_run64 :=
  run_from_eq row30129Orientation.signs 32 43 0xb16565b4b194b5646582b562b46286b16451612042b864b561b560b5b265b165b2846154b05486b2b06240626152605240526542504250b1645161ba42b8a6b564b581b5ba85b265b0546582b562b0624062b0526052a642614250b140515021b284215486b2b062a4526152504242b864b5b265a6826582b05264b886b260323210b194b284502131203210b485b294219491544251 box30129_11_gram78_run0_eq (run_from_eq row30129Orientation.signs 32 11 0xb16565b4b194b5646582b562b46286b16451612042b864b561b560b5b265b165b2846154b05486b2b06240626152605240526542504250b1645161ba42b8a6b564b581b5ba85b265b0546582b562b0624062b0526052 box30129_11_gram78_run32_eq (box30129_11_gram78_run64_eq))

def box30129_11_gram78 : Tree 12 := .close 75 0xb16565b4b194b5646582b562b46286b16451612042b864b561b560b5b265b165b2846154b05486b2b06240626152605240526542504250b1645161ba42b8a6b564b581b5ba85b265b0546582b562b0624062b0526052a642614250b140515021b284215486b2b062a4526152504242b864b5b265a6826582b05264b886b260323210b194b284502131203210b485b294219491544251
private theorem box30129_11_gram78_checked : box30129_11_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram78_run (by decide +kernel)

def box30129_11_gram74 : Tree 12 := .split 4 0x42b8b2a5a285b185 4 5 (95243459325047) box30129_11_gram75 box30129_11_gram78
private theorem box30129_11_gram74_checked : box30129_11_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram74_run box30129_11_gram74_left_eq box30129_11_gram74_right_eq box30129_11_gram75_checked box30129_11_gram78_checked

def box30129_11_gram72 : Tree 12 := .split 3 0x3120219442b8 5 8 (-111845513304618) box30129_11_gram73 box30129_11_gram74
private theorem box30129_11_gram72_checked : box30129_11_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram72_run box30129_11_gram72_left_eq box30129_11_gram72_right_eq box30129_11_gram73_checked box30129_11_gram74_checked

private def box30129_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram71_right.bind (run row30129Orientation.signs 21 0x5241542142b882b5b2652194b284b582658242b882b5b28486b2425142b882b52194b28442b8b2a5a285))).map Grid.toRows)
private def box30129_11_gram79_run0 : Option (Grid 12) := box30129_11_gram79_run0Rows.map Grid.ofRows
private theorem box30129_11_gram79_run0_eq : (box30129_11_gram71_right.bind (run row30129Orientation.signs 21 0x5241542142b882b5b2652194b284b582658242b882b5b28486b2425142b882b52194b28442b8b2a5a285)) = box30129_11_gram79_run0 := by decide +kernel

private theorem box30129_11_gram79_run : box30129_11_gram71_right.bind (run row30129Orientation.signs 21 0x5241542142b882b5b2652194b284b582658242b882b5b28486b2425142b882b52194b28442b8b2a5a285) = box30129_11_gram79_run0 :=
  box30129_11_gram79_run0_eq

def box30129_11_gram79 : Tree 12 := .close 21 0x5241542142b882b5b2652194b284b582658242b882b5b28486b2425142b882b52194b28442b8b2a5a285
private theorem box30129_11_gram79_checked : box30129_11_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram79_run (by decide +kernel)

def box30129_11_gram71 : Tree 12 := .split 10 0x4251b1942194425142b8b4852194985491544251 2 8 (-102297059168270) box30129_11_gram72 box30129_11_gram79
private theorem box30129_11_gram71_checked : box30129_11_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram71_run box30129_11_gram71_left_eq box30129_11_gram71_right_eq box30129_11_gram72_checked box30129_11_gram79_checked

def box30129_11_gram65 : Tree 12 := .split 9 0x42b8b2a5a28585baba8585ba86b5ba85b485 4 5 (73370335857619) box30129_11_gram66 box30129_11_gram71
theorem box30129_11_gram65_checked : box30129_11_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram65_run box30129_11_gram65_left_eq box30129_11_gram65_right_eq box30129_11_gram66_checked box30129_11_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
