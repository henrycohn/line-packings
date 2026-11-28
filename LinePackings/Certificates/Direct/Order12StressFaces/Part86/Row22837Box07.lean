module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22837 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22837_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22837Pattern row22837Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box22837_7_start : Option (Grid 12) := box22837_7_startRows.map Grid.ofRows
private theorem box22837_7_start_eq : (some (angleStart row22837Pattern row22837Cuts (208590549928640, 208959985835573))) = box22837_7_start := by decide +kernel

private def box22837_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_7_start.bind (run row22837Orientation.signs 25 0x21303210503121303210215353712130321071a4a184215353714351502121303210b3a95487a18771842153853121303210))).map Grid.toRows)
private def box22837_7_gram0_run0 : Option (Grid 12) := box22837_7_gram0_run0Rows.map Grid.ofRows
private theorem box22837_7_gram0_run0_eq : (box22837_7_start.bind (run row22837Orientation.signs 25 0x21303210503121303210215353712130321071a4a184215353714351502121303210b3a95487a18771842153853121303210)) = box22837_7_gram0_run0 := by decide +kernel

private theorem box22837_7_gram0_run : box22837_7_start.bind (run row22837Orientation.signs 25 0x21303210503121303210215353712130321071a4a184215353714351502121303210b3a95487a18771842153853121303210) = box22837_7_gram0_run0 :=
  box22837_7_gram0_run0_eq

private def box22837_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_7_gram0_run0 0 0 3 4 (118204535374184) false).map Grid.toRows)
private def box22837_7_gram0_left : Option (Grid 12) := box22837_7_gram0_leftRows.map Grid.ofRows
private theorem box22837_7_gram0_left_eq : splitChild? row22837Orientation.signs box22837_7_gram0_run0 0 0 3 4 (118204535374184) false = box22837_7_gram0_left := by decide +kernel

private def box22837_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_7_gram0_run0 0 0 3 4 (118204535374184) true).map Grid.toRows)
private def box22837_7_gram0_right : Option (Grid 12) := box22837_7_gram0_rightRows.map Grid.ofRows
private theorem box22837_7_gram0_right_eq : splitChild? row22837Orientation.signs box22837_7_gram0_run0 0 0 3 4 (118204535374184) true = box22837_7_gram0_right := by decide +kernel

private def box22837_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_7_gram0_left.bind (run row22837Orientation.signs 32 0xa652a5415460a64065baa5b6a6b565a2a56260526490a64065baa6b565a26052a5326490a640321065baa6b5215365a26052a5326490a640321065baa6b5215365a260526490a64065baa6b565a26052a5326490a640321065baa6b521536052a5322130321065baa6b5215365a2a532a6402130321065baa6b5215365a2a5326490a64021303210a0842153a0518051a3415031403121303210857421534351534164902130321054872153a54185415431403121303210))).map Grid.toRows)
private def box22837_7_gram1_run0 : Option (Grid 12) := box22837_7_gram1_run0Rows.map Grid.ofRows
private theorem box22837_7_gram1_run0_eq : (box22837_7_gram0_left.bind (run row22837Orientation.signs 32 0xa652a5415460a64065baa5b6a6b565a2a56260526490a64065baa6b565a26052a5326490a640321065baa6b5215365a26052a5326490a640321065baa6b5215365a260526490a64065baa6b565a26052a5326490a640321065baa6b521536052a5322130321065baa6b5215365a2a532a6402130321065baa6b5215365a2a5326490a64021303210a0842153a0518051a3415031403121303210857421534351534164902130321054872153a54185415431403121303210)) = box22837_7_gram1_run0 := by decide +kernel

private def box22837_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_7_gram1_run0.bind (run row22837Orientation.signs 32 0xa652a5415460a64065baa5b6a6b565a2a56260526490a64065baa6b565a26052a5326490a640321065baa6b5215365a26052a5326490a640321065baa6b5215365a260526490a64065baa6b565a26052a5326490a640321065baa6b521536052a5322130321065baa6b5215365a2a532a6402130321065ba))).map Grid.toRows)
private def box22837_7_gram1_run32 : Option (Grid 12) := box22837_7_gram1_run32Rows.map Grid.ofRows
private theorem box22837_7_gram1_run32_eq : (box22837_7_gram1_run0.bind (run row22837Orientation.signs 32 0xa652a5415460a64065baa5b6a6b565a2a56260526490a64065baa6b565a26052a5326490a640321065baa6b5215365a26052a5326490a640321065baa6b5215365a260526490a64065baa6b565a26052a5326490a640321065baa6b521536052a5322130321065baa6b5215365a2a532a6402130321065ba)) = box22837_7_gram1_run32 := by decide +kernel

private def box22837_7_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_7_gram1_run32.bind (run row22837Orientation.signs 28 0xa652a5415460a64065baa5b6a6b565a2a56260526490a64065baa6b565a26052a5326490a640321065baa6b5215365a26052a5326490a640))).map Grid.toRows)
private def box22837_7_gram1_run64 : Option (Grid 12) := box22837_7_gram1_run64Rows.map Grid.ofRows
private theorem box22837_7_gram1_run64_eq : (box22837_7_gram1_run32.bind (run row22837Orientation.signs 28 0xa652a5415460a64065baa5b6a6b565a2a56260526490a64065baa6b565a26052a5326490a640321065baa6b5215365a26052a5326490a640)) = box22837_7_gram1_run64 := by decide +kernel

private theorem box22837_7_gram1_run : box22837_7_gram0_left.bind (run row22837Orientation.signs 92 0xa652a5415460a64065baa5b6a6b565a2a56260526490a64065baa6b565a26052a5326490a640321065baa6b5215365a26052a5326490a640321065baa6b5215365a260526490a64065baa6b565a26052a5326490a640321065baa6b521536052a5322130321065baa6b5215365a2a532a6402130321065baa6b5215365a2a5326490a64021303210a0842153a0518051a3415031403121303210857421534351534164902130321054872153a54185415431403121303210) = box22837_7_gram1_run64 :=
  run_from_eq row22837Orientation.signs 32 60 0xa652a5415460a64065baa5b6a6b565a2a56260526490a64065baa6b565a26052a5326490a640321065baa6b5215365a26052a5326490a640321065baa6b5215365a260526490a64065baa6b565a26052a5326490a640321065baa6b521536052a5322130321065baa6b5215365a2a532a6402130321065baa6b5215365a2a5326490a64021303210a0842153a0518051a3415031403121303210857421534351534164902130321054872153a54185415431403121303210 box22837_7_gram1_run0_eq (run_from_eq row22837Orientation.signs 32 28 0xa652a5415460a64065baa5b6a6b565a2a56260526490a64065baa6b565a26052a5326490a640321065baa6b5215365a26052a5326490a640321065baa6b5215365a260526490a64065baa6b565a26052a5326490a640321065baa6b521536052a5322130321065baa6b5215365a2a532a6402130321065ba box22837_7_gram1_run32_eq (box22837_7_gram1_run64_eq))

def box22837_7_gram1 : Tree 12 := .close 92 0xa652a5415460a64065baa5b6a6b565a2a56260526490a64065baa6b565a26052a5326490a640321065baa6b5215365a26052a5326490a640321065baa6b5215365a260526490a64065baa6b565a26052a5326490a640321065baa6b521536052a5322130321065baa6b5215365a2a532a6402130321065baa6b5215365a2a5326490a64021303210a0842153a0518051a3415031403121303210857421534351534164902130321054872153a54185415431403121303210
private theorem box22837_7_gram1_checked : box22837_7_gram1.checkToFrom row22837Orientation.signs (fun _ => false) box22837_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box22837_7_gram1_run (by decide +kernel)

private def box22837_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_7_gram0_right.bind (run row22837Orientation.signs 15 0x3210213032102153213032102153b051a05121303210b1752153a532a341))).map Grid.toRows)
private def box22837_7_gram2_run0 : Option (Grid 12) := box22837_7_gram2_run0Rows.map Grid.ofRows
private theorem box22837_7_gram2_run0_eq : (box22837_7_gram0_right.bind (run row22837Orientation.signs 15 0x3210213032102153213032102153b051a05121303210b1752153a532a341)) = box22837_7_gram2_run0 := by decide +kernel

private theorem box22837_7_gram2_run : box22837_7_gram0_right.bind (run row22837Orientation.signs 15 0x3210213032102153213032102153b051a05121303210b1752153a532a341) = box22837_7_gram2_run0 :=
  box22837_7_gram2_run0_eq

private def box22837_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_7_gram2_run0 0 0 3 4 (141915656334738) false).map Grid.toRows)
private def box22837_7_gram2_left : Option (Grid 12) := box22837_7_gram2_leftRows.map Grid.ofRows
private theorem box22837_7_gram2_left_eq : splitChild? row22837Orientation.signs box22837_7_gram2_run0 0 0 3 4 (141915656334738) false = box22837_7_gram2_left := by decide +kernel

private def box22837_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_7_gram2_run0 0 0 3 4 (141915656334738) true).map Grid.toRows)
private def box22837_7_gram2_right : Option (Grid 12) := box22837_7_gram2_rightRows.map Grid.ofRows
private theorem box22837_7_gram2_right_eq : splitChild? row22837Orientation.signs box22837_7_gram2_run0 0 0 3 4 (141915656334738) true = box22837_7_gram2_right := by decide +kernel

private def box22837_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_7_gram2_left.bind (run row22837Orientation.signs 32 0xb0a6b096b076a6b570a47684b9a3b0a3a573a0626052753265716490a64086ba65ba61bab3a973a8a9b6a5b6a3b6b9a6a6b57684b9a36193605265716490a640634086ba65ba63ba61bab3a9a3b6b9a6a6b5768461936352605276b165716490a64076846193605286ba65ba63ba61bab3a9b9a6b871a64065406340b375b175a674a573a53275326490a9407384a084914390438043a34154314031))).map Grid.toRows)
private def box22837_7_gram3_run0 : Option (Grid 12) := box22837_7_gram3_run0Rows.map Grid.ofRows
private theorem box22837_7_gram3_run0_eq : (box22837_7_gram2_left.bind (run row22837Orientation.signs 32 0xb0a6b096b076a6b570a47684b9a3b0a3a573a0626052753265716490a64086ba65ba61bab3a973a8a9b6a5b6a3b6b9a6a6b57684b9a36193605265716490a640634086ba65ba63ba61bab3a9a3b6b9a6a6b5768461936352605276b165716490a64076846193605286ba65ba63ba61bab3a9b9a6b871a64065406340b375b175a674a573a53275326490a9407384a084914390438043a34154314031)) = box22837_7_gram3_run0 := by decide +kernel

private def box22837_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_7_gram3_run0.bind (run row22837Orientation.signs 32 0xb0a6b096b076a6b570a47684b9a3b0a3a573a0626052753265716490a64086ba65ba61bab3a973a8a9b6a5b6a3b6b9a6a6b57684b9a36193605265716490a640634086ba65ba63ba61bab3a9a3b6b9a6a6b5768461936352605276b1))).map Grid.toRows)
private def box22837_7_gram3_run32 : Option (Grid 12) := box22837_7_gram3_run32Rows.map Grid.ofRows
private theorem box22837_7_gram3_run32_eq : (box22837_7_gram3_run0.bind (run row22837Orientation.signs 32 0xb0a6b096b076a6b570a47684b9a3b0a3a573a0626052753265716490a64086ba65ba61bab3a973a8a9b6a5b6a3b6b9a6a6b57684b9a36193605265716490a640634086ba65ba63ba61bab3a9a3b6b9a6a6b5768461936352605276b1)) = box22837_7_gram3_run32 := by decide +kernel

private def box22837_7_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_7_gram3_run32.bind (run row22837Orientation.signs 14 0xb0a6b096b076a6b570a47684b9a3b0a3a573a0626052753265716490))).map Grid.toRows)
private def box22837_7_gram3_run64 : Option (Grid 12) := box22837_7_gram3_run64Rows.map Grid.ofRows
private theorem box22837_7_gram3_run64_eq : (box22837_7_gram3_run32.bind (run row22837Orientation.signs 14 0xb0a6b096b076a6b570a47684b9a3b0a3a573a0626052753265716490)) = box22837_7_gram3_run64 := by decide +kernel

private theorem box22837_7_gram3_run : box22837_7_gram2_left.bind (run row22837Orientation.signs 78 0xb0a6b096b076a6b570a47684b9a3b0a3a573a0626052753265716490a64086ba65ba61bab3a973a8a9b6a5b6a3b6b9a6a6b57684b9a36193605265716490a640634086ba65ba63ba61bab3a9a3b6b9a6a6b5768461936352605276b165716490a64076846193605286ba65ba63ba61bab3a9b9a6b871a64065406340b375b175a674a573a53275326490a9407384a084914390438043a34154314031) = box22837_7_gram3_run64 :=
  run_from_eq row22837Orientation.signs 32 46 0xb0a6b096b076a6b570a47684b9a3b0a3a573a0626052753265716490a64086ba65ba61bab3a973a8a9b6a5b6a3b6b9a6a6b57684b9a36193605265716490a640634086ba65ba63ba61bab3a9a3b6b9a6a6b5768461936352605276b165716490a64076846193605286ba65ba63ba61bab3a9b9a6b871a64065406340b375b175a674a573a53275326490a9407384a084914390438043a34154314031 box22837_7_gram3_run0_eq (run_from_eq row22837Orientation.signs 32 14 0xb0a6b096b076a6b570a47684b9a3b0a3a573a0626052753265716490a64086ba65ba61bab3a973a8a9b6a5b6a3b6b9a6a6b57684b9a36193605265716490a640634086ba65ba63ba61bab3a9a3b6b9a6a6b5768461936352605276b1 box22837_7_gram3_run32_eq (box22837_7_gram3_run64_eq))

def box22837_7_gram3 : Tree 12 := .close 78 0xb0a6b096b076a6b570a47684b9a3b0a3a573a0626052753265716490a64086ba65ba61bab3a973a8a9b6a5b6a3b6b9a6a6b57684b9a36193605265716490a640634086ba65ba63ba61bab3a9a3b6b9a6a6b5768461936352605276b165716490a64076846193605286ba65ba63ba61bab3a9b9a6b871a64065406340b375b175a674a573a53275326490a9407384a084914390438043a34154314031
private theorem box22837_7_gram3_checked : box22837_7_gram3.checkToFrom row22837Orientation.signs (fun _ => false) box22837_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box22837_7_gram3_run (by decide +kernel)

private def box22837_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_7_gram2_right.bind (run row22837Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22837_7_gram4_run0 : Option (Grid 12) := box22837_7_gram4_run0Rows.map Grid.ofRows
private theorem box22837_7_gram4_run0_eq : (box22837_7_gram2_right.bind (run row22837Orientation.signs 1 0x8043)) = box22837_7_gram4_run0 := by decide +kernel

private theorem box22837_7_gram4_run : box22837_7_gram2_right.bind (run row22837Orientation.signs 1 0x8043) = box22837_7_gram4_run0 :=
  box22837_7_gram4_run0_eq

def box22837_7_gram4 : Tree 12 := .close 1 0x8043
private theorem box22837_7_gram4_checked : box22837_7_gram4.checkToFrom row22837Orientation.signs (fun _ => false) box22837_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box22837_7_gram4_run (by decide +kernel)

def box22837_7_gram2 : Tree 12 := .split 15 0x3210213032102153213032102153b051a05121303210b1752153a532a341 3 4 (141915656334738) box22837_7_gram3 box22837_7_gram4
private theorem box22837_7_gram2_checked : box22837_7_gram2.checkToFrom row22837Orientation.signs (fun _ => false) box22837_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box22837_7_gram2_run box22837_7_gram2_left_eq box22837_7_gram2_right_eq box22837_7_gram3_checked box22837_7_gram4_checked

def box22837_7_gram0 : Tree 12 := .split 25 0x21303210503121303210215353712130321071a4a184215353714351502121303210b3a95487a18771842153853121303210 3 4 (118204535374184) box22837_7_gram1 box22837_7_gram2
private theorem box22837_7_gram0_checked : box22837_7_gram0.checkToFrom row22837Orientation.signs (fun _ => false) box22837_7_start = true :=
  Tree.checkToFrom_split_eq box22837_7_gram0_run box22837_7_gram0_left_eq box22837_7_gram0_right_eq box22837_7_gram1_checked box22837_7_gram2_checked

def box22837_7 : CoherenceTree 12 := .box box22837_7_gram0

theorem box22837_7_checked : box22837_7.withAngles row22837Pattern row22837Orientation.signs row22837Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22837Pattern) (s := row22837Orientation.signs) (cuts := row22837Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box22837_7_gram0)
    box22837_7_start_eq box22837_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
