module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box09.Bounds

/-! # Gram checks for row 23860 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram0_right.bind (run row23860Orientation.signs 12 0x321021535021213032102153213032102153213032102153))).map Grid.toRows)
private def box23860_9_gram34_run0 : Option (Grid 12) := box23860_9_gram34_run0Rows.map Grid.ofRows
private theorem box23860_9_gram34_run0_eq : (box23860_9_gram0_right.bind (run row23860Orientation.signs 12 0x321021535021213032102153213032102153213032102153)) = box23860_9_gram34_run0 := by decide +kernel

private theorem box23860_9_gram34_run : box23860_9_gram0_right.bind (run row23860Orientation.signs 12 0x321021535021213032102153213032102153213032102153) = box23860_9_gram34_run0 :=
  box23860_9_gram34_run0_eq

private def box23860_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram34_run0 0 0 1 11 (158837298165003) false).map Grid.toRows)
private def box23860_9_gram34_left : Option (Grid 12) := box23860_9_gram34_leftRows.map Grid.ofRows
private theorem box23860_9_gram34_left_eq : splitChild? row23860Orientation.signs box23860_9_gram34_run0 0 0 1 11 (158837298165003) false = box23860_9_gram34_left := by decide +kernel

private def box23860_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram34_run0 0 0 1 11 (158837298165003) true).map Grid.toRows)
private def box23860_9_gram34_right : Option (Grid 12) := box23860_9_gram34_rightRows.map Grid.ofRows
private theorem box23860_9_gram34_right_eq : splitChild? row23860Orientation.signs box23860_9_gram34_run0 0 0 1 11 (158837298165003) true = box23860_9_gram34_right := by decide +kernel

private def box23860_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram34_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_9_gram35_run0 : Option (Grid 12) := box23860_9_gram35_run0Rows.map Grid.ofRows
private theorem box23860_9_gram35_run0_eq : (box23860_9_gram34_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_9_gram35_run0 := by decide +kernel

private theorem box23860_9_gram35_run : box23860_9_gram34_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_9_gram35_run0 :=
  box23860_9_gram35_run0_eq

private def box23860_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram35_run0 0 0 0 5 (164415885715434) false).map Grid.toRows)
private def box23860_9_gram35_left : Option (Grid 12) := box23860_9_gram35_leftRows.map Grid.ofRows
private theorem box23860_9_gram35_left_eq : splitChild? row23860Orientation.signs box23860_9_gram35_run0 0 0 0 5 (164415885715434) false = box23860_9_gram35_left := by decide +kernel

private def box23860_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram35_run0 0 0 0 5 (164415885715434) true).map Grid.toRows)
private def box23860_9_gram35_right : Option (Grid 12) := box23860_9_gram35_rightRows.map Grid.ofRows
private theorem box23860_9_gram35_right_eq : splitChild? row23860Orientation.signs box23860_9_gram35_run0 0 0 0 5 (164415885715434) true = box23860_9_gram35_right := by decide +kernel

private def box23860_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram35_left.bind (run row23860Orientation.signs 32 0x94a797a49753753295609460954065407420531042103210738595626052753240519231502164b0946054604260916021502130321061b5738570536052b051405150215460215065405310))).map Grid.toRows)
private def box23860_9_gram36_run0 : Option (Grid 12) := box23860_9_gram36_run0Rows.map Grid.ofRows
private theorem box23860_9_gram36_run0_eq : (box23860_9_gram35_left.bind (run row23860Orientation.signs 32 0x94a797a49753753295609460954065407420531042103210738595626052753240519231502164b0946054604260916021502130321061b5738570536052b051405150215460215065405310)) = box23860_9_gram36_run0 := by decide +kernel

private def box23860_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram36_run0.bind (run row23860Orientation.signs 6 0x94a797a49753753295609460))).map Grid.toRows)
private def box23860_9_gram36_run32 : Option (Grid 12) := box23860_9_gram36_run32Rows.map Grid.ofRows
private theorem box23860_9_gram36_run32_eq : (box23860_9_gram36_run0.bind (run row23860Orientation.signs 6 0x94a797a49753753295609460)) = box23860_9_gram36_run32 := by decide +kernel

private theorem box23860_9_gram36_run : box23860_9_gram35_left.bind (run row23860Orientation.signs 38 0x94a797a49753753295609460954065407420531042103210738595626052753240519231502164b0946054604260916021502130321061b5738570536052b051405150215460215065405310) = box23860_9_gram36_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x94a797a49753753295609460954065407420531042103210738595626052753240519231502164b0946054604260916021502130321061b5738570536052b051405150215460215065405310 box23860_9_gram36_run0_eq (box23860_9_gram36_run32_eq)

def box23860_9_gram36 : Tree 12 := .close 38 0x94a797a49753753295609460954065407420531042103210738595626052753240519231502164b0946054604260916021502130321061b5738570536052b051405150215460215065405310
private theorem box23860_9_gram36_checked : box23860_9_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram36_run (by decide +kernel)

private theorem box23860_9_gram37_run : box23860_9_gram35_right.bind (run row23860Orientation.signs 0 0x0) = box23860_9_gram35_right :=
  run_from_zero row23860Orientation.signs 0 box23860_9_gram35_right

private def box23860_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram35_right 0 0 1 11 (135438415910916) false).map Grid.toRows)
private def box23860_9_gram37_left : Option (Grid 12) := box23860_9_gram37_leftRows.map Grid.ofRows
private theorem box23860_9_gram37_left_eq : splitChild? row23860Orientation.signs box23860_9_gram35_right 0 0 1 11 (135438415910916) false = box23860_9_gram37_left := by decide +kernel

private def box23860_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram35_right 0 0 1 11 (135438415910916) true).map Grid.toRows)
private def box23860_9_gram37_right : Option (Grid 12) := box23860_9_gram37_rightRows.map Grid.ofRows
private theorem box23860_9_gram37_right_eq : splitChild? row23860Orientation.signs box23860_9_gram35_right 0 0 1 11 (135438415910916) true = box23860_9_gram37_right := by decide +kernel

private def box23860_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram37_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
private def box23860_9_gram38_run0 : Option (Grid 12) := box23860_9_gram38_run0Rows.map Grid.ofRows
private theorem box23860_9_gram38_run0_eq : (box23860_9_gram37_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_9_gram38_run0 := by decide +kernel

private theorem box23860_9_gram38_run : box23860_9_gram37_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_9_gram38_run0 :=
  box23860_9_gram38_run0_eq

private def box23860_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram38_run0 0 0 0 5 (185025474194305) false).map Grid.toRows)
private def box23860_9_gram38_left : Option (Grid 12) := box23860_9_gram38_leftRows.map Grid.ofRows
private theorem box23860_9_gram38_left_eq : splitChild? row23860Orientation.signs box23860_9_gram38_run0 0 0 0 5 (185025474194305) false = box23860_9_gram38_left := by decide +kernel

private def box23860_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram38_run0 0 0 0 5 (185025474194305) true).map Grid.toRows)
private def box23860_9_gram38_right : Option (Grid 12) := box23860_9_gram38_rightRows.map Grid.ofRows
private theorem box23860_9_gram38_right_eq : splitChild? row23860Orientation.signs box23860_9_gram38_run0 0 0 0 5 (185025474194305) true = box23860_9_gram38_right := by decide +kernel

private def box23860_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram38_left.bind (run row23860Orientation.signs 29 0x42602153605265402130321073852153605275326540213071203210738521536052753264b0654021303210738560527532b051405121505310))).map Grid.toRows)
private def box23860_9_gram39_run0 : Option (Grid 12) := box23860_9_gram39_run0Rows.map Grid.ofRows
private theorem box23860_9_gram39_run0_eq : (box23860_9_gram38_left.bind (run row23860Orientation.signs 29 0x42602153605265402130321073852153605275326540213071203210738521536052753264b0654021303210738560527532b051405121505310)) = box23860_9_gram39_run0 := by decide +kernel

private theorem box23860_9_gram39_run : box23860_9_gram38_left.bind (run row23860Orientation.signs 29 0x42602153605265402130321073852153605275326540213071203210738521536052753264b0654021303210738560527532b051405121505310) = box23860_9_gram39_run0 :=
  box23860_9_gram39_run0_eq

private def box23860_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram39_run0 0 0 1 11 (123738974783873) false).map Grid.toRows)
private def box23860_9_gram39_left : Option (Grid 12) := box23860_9_gram39_leftRows.map Grid.ofRows
private theorem box23860_9_gram39_left_eq : splitChild? row23860Orientation.signs box23860_9_gram39_run0 0 0 1 11 (123738974783873) false = box23860_9_gram39_left := by decide +kernel

private def box23860_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram39_run0 0 0 1 11 (123738974783873) true).map Grid.toRows)
private def box23860_9_gram39_right : Option (Grid 12) := box23860_9_gram39_rightRows.map Grid.ofRows
private theorem box23860_9_gram39_right_eq : splitChild? row23860Orientation.signs box23860_9_gram39_run0 0 0 1 11 (123738974783873) true = box23860_9_gram39_right := by decide +kernel

private def box23860_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram39_left.bind (run row23860Orientation.signs 32 0x76424251762164b061b021b0426076407140742074a994a721b597a4975360527532b261b061425164b021b094604260954065407420321095b621b573857053605275327681b261b0614251405194b064b061b0b960654061b573857532713254b1b05121303210))).map Grid.toRows)
private def box23860_9_gram40_run0 : Option (Grid 12) := box23860_9_gram40_run0Rows.map Grid.ofRows
private theorem box23860_9_gram40_run0_eq : (box23860_9_gram39_left.bind (run row23860Orientation.signs 32 0x76424251762164b061b021b0426076407140742074a994a721b597a4975360527532b261b061425164b021b094604260954065407420321095b621b573857053605275327681b261b0614251405194b064b061b0b960654061b573857532713254b1b05121303210)) = box23860_9_gram40_run0 := by decide +kernel

private def box23860_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram40_run0.bind (run row23860Orientation.signs 20 0x76424251762164b061b021b0426076407140742074a994a721b597a4975360527532b261b0614251))).map Grid.toRows)
private def box23860_9_gram40_run32 : Option (Grid 12) := box23860_9_gram40_run32Rows.map Grid.ofRows
private theorem box23860_9_gram40_run32_eq : (box23860_9_gram40_run0.bind (run row23860Orientation.signs 20 0x76424251762164b061b021b0426076407140742074a994a721b597a4975360527532b261b0614251)) = box23860_9_gram40_run32 := by decide +kernel

private theorem box23860_9_gram40_run : box23860_9_gram39_left.bind (run row23860Orientation.signs 52 0x76424251762164b061b021b0426076407140742074a994a721b597a4975360527532b261b061425164b021b094604260954065407420321095b621b573857053605275327681b261b0614251405194b064b061b0b960654061b573857532713254b1b05121303210) = box23860_9_gram40_run32 :=
  run_from_eq row23860Orientation.signs 32 20 0x76424251762164b061b021b0426076407140742074a994a721b597a4975360527532b261b061425164b021b094604260954065407420321095b621b573857053605275327681b261b0614251405194b064b061b0b960654061b573857532713254b1b05121303210 box23860_9_gram40_run0_eq (box23860_9_gram40_run32_eq)

def box23860_9_gram40 : Tree 12 := .close 52 0x76424251762164b061b021b0426076407140742074a994a721b597a4975360527532b261b061425164b021b094604260954065407420321095b621b573857053605275327681b261b0614251405194b064b061b0b960654061b573857532713254b1b05121303210
private theorem box23860_9_gram40_checked : box23860_9_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram40_run (by decide +kernel)

private def box23860_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram39_right.bind (run row23860Orientation.signs 24 0x74a994a797a49753956275327432425153419231432194b092b091b021b0b9609160b210321061b521b554b1b261b051))).map Grid.toRows)
private def box23860_9_gram41_run0 : Option (Grid 12) := box23860_9_gram41_run0Rows.map Grid.ofRows
private theorem box23860_9_gram41_run0_eq : (box23860_9_gram39_right.bind (run row23860Orientation.signs 24 0x74a994a797a49753956275327432425153419231432194b092b091b021b0b9609160b210321061b521b554b1b261b051)) = box23860_9_gram41_run0 := by decide +kernel

private theorem box23860_9_gram41_run : box23860_9_gram39_right.bind (run row23860Orientation.signs 24 0x74a994a797a49753956275327432425153419231432194b092b091b021b0b9609160b210321061b521b554b1b261b051) = box23860_9_gram41_run0 :=
  box23860_9_gram41_run0_eq

def box23860_9_gram41 : Tree 12 := .close 24 0x74a994a797a49753956275327432425153419231432194b092b091b021b0b9609160b210321061b521b554b1b261b051
private theorem box23860_9_gram41_checked : box23860_9_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box23860_9_gram41_run (by decide +kernel)

def box23860_9_gram39 : Tree 12 := .split 29 0x42602153605265402130321073852153605275326540213071203210738521536052753264b0654021303210738560527532b051405121505310 1 11 (123738974783873) box23860_9_gram40 box23860_9_gram41
private theorem box23860_9_gram39_checked : box23860_9_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box23860_9_gram39_run box23860_9_gram39_left_eq box23860_9_gram39_right_eq box23860_9_gram40_checked box23860_9_gram41_checked

private def box23860_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram38_right.bind (run row23860Orientation.signs 5 0x32107385215321505310))).map Grid.toRows)
private def box23860_9_gram42_run0 : Option (Grid 12) := box23860_9_gram42_run0Rows.map Grid.ofRows
private theorem box23860_9_gram42_run0_eq : (box23860_9_gram38_right.bind (run row23860Orientation.signs 5 0x32107385215321505310)) = box23860_9_gram42_run0 := by decide +kernel

private theorem box23860_9_gram42_run : box23860_9_gram38_right.bind (run row23860Orientation.signs 5 0x32107385215321505310) = box23860_9_gram42_run0 :=
  box23860_9_gram42_run0_eq

private def box23860_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram42_run0 0 0 1 11 (123738974783873) false).map Grid.toRows)
private def box23860_9_gram42_left : Option (Grid 12) := box23860_9_gram42_leftRows.map Grid.ofRows
private theorem box23860_9_gram42_left_eq : splitChild? row23860Orientation.signs box23860_9_gram42_run0 0 0 1 11 (123738974783873) false = box23860_9_gram42_left := by decide +kernel

private def box23860_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram42_run0 0 0 1 11 (123738974783873) true).map Grid.toRows)
private def box23860_9_gram42_right : Option (Grid 12) := box23860_9_gram42_rightRows.map Grid.ofRows
private theorem box23860_9_gram42_right_eq : splitChild? row23860Orientation.signs box23860_9_gram42_run0 0 0 1 11 (123738974783873) true = box23860_9_gram42_right := by decide +kernel

private def box23860_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram42_left.bind (run row23860Orientation.signs 13 0xa243a394ba6494b064b0425343514051a54161b0b96054b1b051))).map Grid.toRows)
private def box23860_9_gram43_run0 : Option (Grid 12) := box23860_9_gram43_run0Rows.map Grid.ofRows
private theorem box23860_9_gram43_run0_eq : (box23860_9_gram42_left.bind (run row23860Orientation.signs 13 0xa243a394ba6494b064b0425343514051a54161b0b96054b1b051)) = box23860_9_gram43_run0 := by decide +kernel

private theorem box23860_9_gram43_run : box23860_9_gram42_left.bind (run row23860Orientation.signs 13 0xa243a394ba6494b064b0425343514051a54161b0b96054b1b051) = box23860_9_gram43_run0 :=
  box23860_9_gram43_run0_eq

private def box23860_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram43_run0 0 0 0 5 (195330268433741) false).map Grid.toRows)
private def box23860_9_gram43_left : Option (Grid 12) := box23860_9_gram43_leftRows.map Grid.ofRows
private theorem box23860_9_gram43_left_eq : splitChild? row23860Orientation.signs box23860_9_gram43_run0 0 0 0 5 (195330268433741) false = box23860_9_gram43_left := by decide +kernel

private def box23860_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram43_run0 0 0 0 5 (195330268433741) true).map Grid.toRows)
private def box23860_9_gram43_right : Option (Grid 12) := box23860_9_gram43_rightRows.map Grid.ofRows
private theorem box23860_9_gram43_right_eq : splitChild? row23860Orientation.signs box23860_9_gram43_run0 0 0 0 5 (195330268433741) true = box23860_9_gram43_right := by decide +kernel

private def box23860_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram43_left.bind (run row23860Orientation.signs 22 0xa573a543a532a3b9b960ba4032107385a394a054a543a072605275327032b3514351b0514051325021505310))).map Grid.toRows)
private def box23860_9_gram44_run0 : Option (Grid 12) := box23860_9_gram44_run0Rows.map Grid.ofRows
private theorem box23860_9_gram44_run0_eq : (box23860_9_gram43_left.bind (run row23860Orientation.signs 22 0xa573a543a532a3b9b960ba4032107385a394a054a543a072605275327032b3514351b0514051325021505310)) = box23860_9_gram44_run0 := by decide +kernel

private theorem box23860_9_gram44_run : box23860_9_gram43_left.bind (run row23860Orientation.signs 22 0xa573a543a532a3b9b960ba4032107385a394a054a543a072605275327032b3514351b0514051325021505310) = box23860_9_gram44_run0 :=
  box23860_9_gram44_run0_eq

def box23860_9_gram44 : Tree 12 := .close 22 0xa573a543a532a3b9b960ba4032107385a394a054a543a072605275327032b3514351b0514051325021505310
private theorem box23860_9_gram44_checked : box23860_9_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram44_run (by decide +kernel)

private def box23860_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram43_right.bind (run row23860Orientation.signs 32 0xa39898a5a875a37573a498b3a8537453a5439562a532753292b03210a3b97385a375a3942153a543a243753294b0b960ba403210a394a054b2532153a543a0727032b261b3514351b0513250215095305310))).map Grid.toRows)
private def box23860_9_gram45_run0 : Option (Grid 12) := box23860_9_gram45_run0Rows.map Grid.ofRows
private theorem box23860_9_gram45_run0_eq : (box23860_9_gram43_right.bind (run row23860Orientation.signs 32 0xa39898a5a875a37573a498b3a8537453a5439562a532753292b03210a3b97385a375a3942153a543a243753294b0b960ba403210a394a054b2532153a543a0727032b261b3514351b0513250215095305310)) = box23860_9_gram45_run0 := by decide +kernel

private def box23860_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram45_run0.bind (run row23860Orientation.signs 9 0xa39898a5a875a37573a498b3a8537453a543))).map Grid.toRows)
private def box23860_9_gram45_run32 : Option (Grid 12) := box23860_9_gram45_run32Rows.map Grid.ofRows
private theorem box23860_9_gram45_run32_eq : (box23860_9_gram45_run0.bind (run row23860Orientation.signs 9 0xa39898a5a875a37573a498b3a8537453a543)) = box23860_9_gram45_run32 := by decide +kernel

private theorem box23860_9_gram45_run : box23860_9_gram43_right.bind (run row23860Orientation.signs 41 0xa39898a5a875a37573a498b3a8537453a5439562a532753292b03210a3b97385a375a3942153a543a243753294b0b960ba403210a394a054b2532153a543a0727032b261b3514351b0513250215095305310) = box23860_9_gram45_run32 :=
  run_from_eq row23860Orientation.signs 32 9 0xa39898a5a875a37573a498b3a8537453a5439562a532753292b03210a3b97385a375a3942153a543a243753294b0b960ba403210a394a054b2532153a543a0727032b261b3514351b0513250215095305310 box23860_9_gram45_run0_eq (box23860_9_gram45_run32_eq)

def box23860_9_gram45 : Tree 12 := .close 41 0xa39898a5a875a37573a498b3a8537453a5439562a532753292b03210a3b97385a375a3942153a543a243753294b0b960ba403210a394a054b2532153a543a0727032b261b3514351b0513250215095305310
private theorem box23860_9_gram45_checked : box23860_9_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box23860_9_gram45_run (by decide +kernel)

def box23860_9_gram43 : Tree 12 := .split 13 0xa243a394ba6494b064b0425343514051a54161b0b96054b1b051 0 5 (195330268433741) box23860_9_gram44 box23860_9_gram45
private theorem box23860_9_gram43_checked : box23860_9_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box23860_9_gram43_run box23860_9_gram43_left_eq box23860_9_gram43_right_eq box23860_9_gram44_checked box23860_9_gram45_checked

private def box23860_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram42_right.bind (run row23860Orientation.signs 32 0x43a943a5a375a543a5323210a3b9a2b921b5b26192b0ba402153a0727032a543a2434260321021b5a39442532153b261a04194b043514051b960321061b521b5a1b4b25354b1b261b351b251b051))).map Grid.toRows)
private def box23860_9_gram46_run0 : Option (Grid 12) := box23860_9_gram46_run0Rows.map Grid.ofRows
private theorem box23860_9_gram46_run0_eq : (box23860_9_gram42_right.bind (run row23860Orientation.signs 32 0x43a943a5a375a543a5323210a3b9a2b921b5b26192b0ba402153a0727032a543a2434260321021b5a39442532153b261a04194b043514051b960321061b521b5a1b4b25354b1b261b351b251b051)) = box23860_9_gram46_run0 := by decide +kernel

private def box23860_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram46_run0.bind (run row23860Orientation.signs 7 0x43a943a5a375a543a5323210a3b9))).map Grid.toRows)
private def box23860_9_gram46_run32 : Option (Grid 12) := box23860_9_gram46_run32Rows.map Grid.ofRows
private theorem box23860_9_gram46_run32_eq : (box23860_9_gram46_run0.bind (run row23860Orientation.signs 7 0x43a943a5a375a543a5323210a3b9)) = box23860_9_gram46_run32 := by decide +kernel

private theorem box23860_9_gram46_run : box23860_9_gram42_right.bind (run row23860Orientation.signs 39 0x43a943a5a375a543a5323210a3b9a2b921b5b26192b0ba402153a0727032a543a2434260321021b5a39442532153b261a04194b043514051b960321061b521b5a1b4b25354b1b261b351b251b051) = box23860_9_gram46_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x43a943a5a375a543a5323210a3b9a2b921b5b26192b0ba402153a0727032a543a2434260321021b5a39442532153b261a04194b043514051b960321061b521b5a1b4b25354b1b261b351b251b051 box23860_9_gram46_run0_eq (box23860_9_gram46_run32_eq)

def box23860_9_gram46 : Tree 12 := .close 39 0x43a943a5a375a543a5323210a3b9a2b921b5b26192b0ba402153a0727032a543a2434260321021b5a39442532153b261a04194b043514051b960321061b521b5a1b4b25354b1b261b351b251b051
private theorem box23860_9_gram46_checked : box23860_9_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box23860_9_gram46_run (by decide +kernel)

def box23860_9_gram42 : Tree 12 := .split 5 0x32107385215321505310 1 11 (123738974783873) box23860_9_gram43 box23860_9_gram46
private theorem box23860_9_gram42_checked : box23860_9_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram42_run box23860_9_gram42_left_eq box23860_9_gram42_right_eq box23860_9_gram43_checked box23860_9_gram46_checked

def box23860_9_gram38 : Tree 12 := .split 3 0x61b5654054b1 0 5 (185025474194305) box23860_9_gram39 box23860_9_gram42
private theorem box23860_9_gram38_checked : box23860_9_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box23860_9_gram38_run box23860_9_gram38_left_eq box23860_9_gram38_right_eq box23860_9_gram39_checked box23860_9_gram42_checked

private def box23860_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram37_right.bind (run row23860Orientation.signs 13 0x61b5654021b5b26143514251405161b5a1b465b254b143b1b251))).map Grid.toRows)
private def box23860_9_gram47_run0 : Option (Grid 12) := box23860_9_gram47_run0Rows.map Grid.ofRows
private theorem box23860_9_gram47_run0_eq : (box23860_9_gram37_right.bind (run row23860Orientation.signs 13 0x61b5654021b5b26143514251405161b5a1b465b254b143b1b251)) = box23860_9_gram47_run0 := by decide +kernel

private theorem box23860_9_gram47_run : box23860_9_gram37_right.bind (run row23860Orientation.signs 13 0x61b5654021b5b26143514251405161b5a1b465b254b143b1b251) = box23860_9_gram47_run0 :=
  box23860_9_gram47_run0_eq

private def box23860_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram47_run0 0 0 0 5 (185025474194305) false).map Grid.toRows)
private def box23860_9_gram47_left : Option (Grid 12) := box23860_9_gram47_leftRows.map Grid.ofRows
private theorem box23860_9_gram47_left_eq : splitChild? row23860Orientation.signs box23860_9_gram47_run0 0 0 0 5 (185025474194305) false = box23860_9_gram47_left := by decide +kernel

private def box23860_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram47_run0 0 0 0 5 (185025474194305) true).map Grid.toRows)
private def box23860_9_gram47_right : Option (Grid 12) := box23860_9_gram47_rightRows.map Grid.ofRows
private theorem box23860_9_gram47_right_eq : splitChild? row23860Orientation.signs box23860_9_gram47_run0 0 0 0 5 (185025474194305) true = box23860_9_gram47_right := by decide +kernel

private def box23860_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram47_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310))).map Grid.toRows)
private def box23860_9_gram48_run0 : Option (Grid 12) := box23860_9_gram48_run0Rows.map Grid.ofRows
private theorem box23860_9_gram48_run0_eq : (box23860_9_gram47_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310)) = box23860_9_gram48_run0 := by decide +kernel

private theorem box23860_9_gram48_run : box23860_9_gram47_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310) = box23860_9_gram48_run0 :=
  box23860_9_gram48_run0_eq

def box23860_9_gram48 : Tree 12 := .close 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310
private theorem box23860_9_gram48_checked : box23860_9_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram48_run (by decide +kernel)

private def box23860_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram47_right.bind (run row23860Orientation.signs 32 0x2153a243a3726052423143214260321021b5b253215365b2b3526052b261321021b52153b261321061b521b5215365b2b261a04132107385b2532153b351405153103210))).map Grid.toRows)
private def box23860_9_gram49_run0 : Option (Grid 12) := box23860_9_gram49_run0Rows.map Grid.ofRows
private theorem box23860_9_gram49_run0_eq : (box23860_9_gram47_right.bind (run row23860Orientation.signs 32 0x2153a243a3726052423143214260321021b5b253215365b2b3526052b261321021b52153b261321061b521b5215365b2b261a04132107385b2532153b351405153103210)) = box23860_9_gram49_run0 := by decide +kernel

private def box23860_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram49_run0.bind (run row23860Orientation.signs 2 0x2153a243))).map Grid.toRows)
private def box23860_9_gram49_run32 : Option (Grid 12) := box23860_9_gram49_run32Rows.map Grid.ofRows
private theorem box23860_9_gram49_run32_eq : (box23860_9_gram49_run0.bind (run row23860Orientation.signs 2 0x2153a243)) = box23860_9_gram49_run32 := by decide +kernel

private theorem box23860_9_gram49_run : box23860_9_gram47_right.bind (run row23860Orientation.signs 34 0x2153a243a3726052423143214260321021b5b253215365b2b3526052b261321021b52153b261321061b521b5215365b2b261a04132107385b2532153b351405153103210) = box23860_9_gram49_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x2153a243a3726052423143214260321021b5b253215365b2b3526052b261321021b52153b261321061b521b5215365b2b261a04132107385b2532153b351405153103210 box23860_9_gram49_run0_eq (box23860_9_gram49_run32_eq)

private def box23860_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram49_run32 0 0 1 11 (147137857037959) false).map Grid.toRows)
private def box23860_9_gram49_left : Option (Grid 12) := box23860_9_gram49_leftRows.map Grid.ofRows
private theorem box23860_9_gram49_left_eq : splitChild? row23860Orientation.signs box23860_9_gram49_run32 0 0 1 11 (147137857037959) false = box23860_9_gram49_left := by decide +kernel

private def box23860_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram49_run32 0 0 1 11 (147137857037959) true).map Grid.toRows)
private def box23860_9_gram49_right : Option (Grid 12) := box23860_9_gram49_rightRows.map Grid.ofRows
private theorem box23860_9_gram49_right_eq : splitChild? row23860Orientation.signs box23860_9_gram49_run32 0 0 1 11 (147137857037959) true = box23860_9_gram49_right := by decide +kernel

private def box23860_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram49_left.bind (run row23860Orientation.signs 32 0x94a0943043a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b021b04260ba40321021b571b4ba64b2532153a072b3526052b7327132b2614351405164b0b960b720321061b521b571b474532153a24365b2a372703254b142b1b261b351b051432142603210))).map Grid.toRows)
private def box23860_9_gram50_run0 : Option (Grid 12) := box23860_9_gram50_run0Rows.map Grid.ofRows
private theorem box23860_9_gram50_run0_eq : (box23860_9_gram49_left.bind (run row23860Orientation.signs 32 0x94a0943043a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b021b04260ba40321021b571b4ba64b2532153a072b3526052b7327132b2614351405164b0b960b720321061b521b571b474532153a24365b2a372703254b142b1b261b351b051432142603210)) = box23860_9_gram50_run0 := by decide +kernel

private def box23860_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram50_run0.bind (run row23860Orientation.signs 24 0x94a0943043a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b021b04260ba40321021b571b4))).map Grid.toRows)
private def box23860_9_gram50_run32 : Option (Grid 12) := box23860_9_gram50_run32Rows.map Grid.ofRows
private theorem box23860_9_gram50_run32_eq : (box23860_9_gram50_run0.bind (run row23860Orientation.signs 24 0x94a0943043a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b021b04260ba40321021b571b4)) = box23860_9_gram50_run32 := by decide +kernel

private theorem box23860_9_gram50_run : box23860_9_gram49_left.bind (run row23860Orientation.signs 56 0x94a0943043a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b021b04260ba40321021b571b4ba64b2532153a072b3526052b7327132b2614351405164b0b960b720321061b521b571b474532153a24365b2a372703254b142b1b261b351b051432142603210) = box23860_9_gram50_run32 :=
  run_from_eq row23860Orientation.signs 32 24 0x94a0943043a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b021b04260ba40321021b571b4ba64b2532153a072b3526052b7327132b2614351405164b0b960b720321061b521b571b474532153a24365b2a372703254b142b1b261b351b051432142603210 box23860_9_gram50_run0_eq (box23860_9_gram50_run32_eq)

def box23860_9_gram50 : Tree 12 := .close 56 0x94a0943043a990a490b3a072b352a34270427432a2b1b261706142317621b321432194b021b04260ba40321021b571b4ba64b2532153a072b3526052b7327132b2614351405164b0b960b720321061b521b571b474532153a24365b2a372703254b142b1b261b351b051432142603210
private theorem box23860_9_gram50_checked : box23860_9_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram50_run (by decide +kernel)

private def box23860_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram49_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051))).map Grid.toRows)
private def box23860_9_gram51_run0 : Option (Grid 12) := box23860_9_gram51_run0Rows.map Grid.ofRows
private theorem box23860_9_gram51_run0_eq : (box23860_9_gram49_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051)) = box23860_9_gram51_run0 := by decide +kernel

private theorem box23860_9_gram51_run : box23860_9_gram49_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051) = box23860_9_gram51_run0 :=
  box23860_9_gram51_run0_eq

def box23860_9_gram51 : Tree 12 := .close 11 0xb532b2613251b32121b0612021b5b253b261b351b051
private theorem box23860_9_gram51_checked : box23860_9_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box23860_9_gram51_run (by decide +kernel)

def box23860_9_gram49 : Tree 12 := .split 34 0x2153a243a3726052423143214260321021b5b253215365b2b3526052b261321021b52153b261321061b521b5215365b2b261a04132107385b2532153b351405153103210 1 11 (147137857037959) box23860_9_gram50 box23860_9_gram51
private theorem box23860_9_gram49_checked : box23860_9_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram47_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram49_run box23860_9_gram49_left_eq box23860_9_gram49_right_eq box23860_9_gram50_checked box23860_9_gram51_checked

def box23860_9_gram47 : Tree 12 := .split 13 0x61b5654021b5b26143514251405161b5a1b465b254b143b1b251 0 5 (185025474194305) box23860_9_gram48 box23860_9_gram49
private theorem box23860_9_gram47_checked : box23860_9_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram37_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram47_run box23860_9_gram47_left_eq box23860_9_gram47_right_eq box23860_9_gram48_checked box23860_9_gram49_checked

def box23860_9_gram37 : Tree 12 := .split 0 0x0 1 11 (135438415910916) box23860_9_gram38 box23860_9_gram47
private theorem box23860_9_gram37_checked : box23860_9_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram37_run box23860_9_gram37_left_eq box23860_9_gram37_right_eq box23860_9_gram38_checked box23860_9_gram47_checked

def box23860_9_gram35 : Tree 12 := .split 1 0x54b1 0 5 (164415885715434) box23860_9_gram36 box23860_9_gram37
private theorem box23860_9_gram35_checked : box23860_9_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box23860_9_gram35_run box23860_9_gram35_left_eq box23860_9_gram35_right_eq box23860_9_gram36_checked box23860_9_gram37_checked

private def box23860_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram34_right.bind (run row23860Orientation.signs 32 0xb261b25161b021b0b120612021b5b265b25365b2b0626052b321502121b0b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_9_gram52_run0 : Option (Grid 12) := box23860_9_gram52_run0Rows.map Grid.ofRows
private theorem box23860_9_gram52_run0_eq : (box23860_9_gram34_right.bind (run row23860Orientation.signs 32 0xb261b25161b021b0b120612021b5b265b25365b2b0626052b321502121b0b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051)) = box23860_9_gram52_run0 := by decide +kernel

private def box23860_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram52_run0.bind (run row23860Orientation.signs 1 0xb261))).map Grid.toRows)
private def box23860_9_gram52_run32 : Option (Grid 12) := box23860_9_gram52_run32Rows.map Grid.ofRows
private theorem box23860_9_gram52_run32_eq : (box23860_9_gram52_run0.bind (run row23860Orientation.signs 1 0xb261)) = box23860_9_gram52_run32 := by decide +kernel

private theorem box23860_9_gram52_run : box23860_9_gram34_right.bind (run row23860Orientation.signs 33 0xb261b25161b021b0b120612021b5b265b25365b2b0626052b321502121b0b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051) = box23860_9_gram52_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0xb261b25161b021b0b120612021b5b265b25365b2b0626052b321502121b0b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051 box23860_9_gram52_run0_eq (box23860_9_gram52_run32_eq)

def box23860_9_gram52 : Tree 12 := .close 33 0xb261b25161b021b0b120612021b5b265b25365b2b0626052b321502121b0b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051
private theorem box23860_9_gram52_checked : box23860_9_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box23860_9_gram52_run (by decide +kernel)

def box23860_9_gram34 : Tree 12 := .split 12 0x321021535021213032102153213032102153213032102153 1 11 (158837298165003) box23860_9_gram35 box23860_9_gram52
theorem box23860_9_gram34_checked : box23860_9_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram34_run box23860_9_gram34_left_eq box23860_9_gram34_right_eq box23860_9_gram35_checked box23860_9_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
