module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22837 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22837_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22837Pattern row22837Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box22837_6_start : Option (Grid 12) := box22837_6_startRows.map Grid.ofRows
private theorem box22837_6_start_eq : (some (angleStart row22837Pattern row22837Cuts (208221114021707, 208590549928640))) = box22837_6_start := by decide +kernel

private def box22837_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_6_start.bind (run row22837Orientation.signs 15 0x5031b4a1537171a4a18443515021213032105487a187b175215385313210))).map Grid.toRows)
private def box22837_6_gram0_run0 : Option (Grid 12) := box22837_6_gram0_run0Rows.map Grid.ofRows
private theorem box22837_6_gram0_run0_eq : (box22837_6_start.bind (run row22837Orientation.signs 15 0x5031b4a1537171a4a18443515021213032105487a187b175215385313210)) = box22837_6_gram0_run0 := by decide +kernel

private theorem box22837_6_gram0_run : box22837_6_start.bind (run row22837Orientation.signs 15 0x5031b4a1537171a4a18443515021213032105487a187b175215385313210) = box22837_6_gram0_run0 :=
  box22837_6_gram0_run0_eq

private def box22837_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_6_gram0_run0 0 0 3 4 (117751248856929) false).map Grid.toRows)
private def box22837_6_gram0_left : Option (Grid 12) := box22837_6_gram0_leftRows.map Grid.ofRows
private theorem box22837_6_gram0_left_eq : splitChild? row22837Orientation.signs box22837_6_gram0_run0 0 0 3 4 (117751248856929) false = box22837_6_gram0_left := by decide +kernel

private def box22837_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_6_gram0_run0 0 0 3 4 (117751248856929) true).map Grid.toRows)
private def box22837_6_gram0_right : Option (Grid 12) := box22837_6_gram0_rightRows.map Grid.ofRows
private theorem box22837_6_gram0_right_eq : splitChild? row22837Orientation.signs box22837_6_gram0_run0 0 0 3 4 (117751248856929) true = box22837_6_gram0_right := by decide +kernel

private def box22837_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_6_gram0_left.bind (run row22837Orientation.signs 32 0xa541546065baa5b6a6b565a2a56260526490a64065baa6b565a26052a64065baa6b565a2a5326490a6403210a0842153503140312130321021534351a05180515341649021303210548785742153a5418541a3415431403121303210))).map Grid.toRows)
private def box22837_6_gram1_run0 : Option (Grid 12) := box22837_6_gram1_run0Rows.map Grid.ofRows
private theorem box22837_6_gram1_run0_eq : (box22837_6_gram0_left.bind (run row22837Orientation.signs 32 0xa541546065baa5b6a6b565a2a56260526490a64065baa6b565a26052a64065baa6b565a2a5326490a6403210a0842153503140312130321021534351a05180515341649021303210548785742153a5418541a3415431403121303210)) = box22837_6_gram1_run0 := by decide +kernel

private def box22837_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_6_gram1_run0.bind (run row22837Orientation.signs 14 0xa541546065baa5b6a6b565a2a56260526490a64065baa6b565a26052))).map Grid.toRows)
private def box22837_6_gram1_run32 : Option (Grid 12) := box22837_6_gram1_run32Rows.map Grid.ofRows
private theorem box22837_6_gram1_run32_eq : (box22837_6_gram1_run0.bind (run row22837Orientation.signs 14 0xa541546065baa5b6a6b565a2a56260526490a64065baa6b565a26052)) = box22837_6_gram1_run32 := by decide +kernel

private theorem box22837_6_gram1_run : box22837_6_gram0_left.bind (run row22837Orientation.signs 46 0xa541546065baa5b6a6b565a2a56260526490a64065baa6b565a26052a64065baa6b565a2a5326490a6403210a0842153503140312130321021534351a05180515341649021303210548785742153a5418541a3415431403121303210) = box22837_6_gram1_run32 :=
  run_from_eq row22837Orientation.signs 32 14 0xa541546065baa5b6a6b565a2a56260526490a64065baa6b565a26052a64065baa6b565a2a5326490a6403210a0842153503140312130321021534351a05180515341649021303210548785742153a5418541a3415431403121303210 box22837_6_gram1_run0_eq (box22837_6_gram1_run32_eq)

def box22837_6_gram1 : Tree 12 := .close 46 0xa541546065baa5b6a6b565a2a56260526490a64065baa6b565a26052a64065baa6b565a2a5326490a6403210a0842153503140312130321021534351a05180515341649021303210548785742153a5418541a3415431403121303210
private theorem box22837_6_gram1_checked : box22837_6_gram1.checkToFrom row22837Orientation.signs (fun _ => false) box22837_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box22837_6_gram1_run (by decide +kernel)

private def box22837_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_6_gram0_right.bind (run row22837Orientation.signs 25 0xb871b0516490321021303210b1752153753240312130321043a773842153a0512130321043a773842153a532a34121303210))).map Grid.toRows)
private def box22837_6_gram2_run0 : Option (Grid 12) := box22837_6_gram2_run0Rows.map Grid.ofRows
private theorem box22837_6_gram2_run0_eq : (box22837_6_gram0_right.bind (run row22837Orientation.signs 25 0xb871b0516490321021303210b1752153753240312130321043a773842153a0512130321043a773842153a532a34121303210)) = box22837_6_gram2_run0 := by decide +kernel

private theorem box22837_6_gram2_run : box22837_6_gram0_right.bind (run row22837Orientation.signs 25 0xb871b0516490321021303210b1752153753240312130321043a773842153a0512130321043a773842153a532a34121303210) = box22837_6_gram2_run0 :=
  box22837_6_gram2_run0_eq

private def box22837_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_6_gram2_run0 0 0 3 4 (142948400496783) false).map Grid.toRows)
private def box22837_6_gram2_left : Option (Grid 12) := box22837_6_gram2_leftRows.map Grid.ofRows
private theorem box22837_6_gram2_left_eq : splitChild? row22837Orientation.signs box22837_6_gram2_run0 0 0 3 4 (142948400496783) false = box22837_6_gram2_left := by decide +kernel

private def box22837_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_6_gram2_run0 0 0 3 4 (142948400496783) true).map Grid.toRows)
private def box22837_6_gram2_right : Option (Grid 12) := box22837_6_gram2_rightRows.map Grid.ofRows
private theorem box22837_6_gram2_right_eq : splitChild? row22837Orientation.signs box22837_6_gram2_run0 0 0 3 4 (142948400496783) true = box22837_6_gram2_right := by decide +kernel

private def box22837_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_6_gram2_left.bind (run row22837Orientation.signs 32 0xa0b6b096a6b5b0a4b054b9a3b0a3a04360526571b460a640b3a965b761b7a9b6a3b6b9a6a6b57684b084b9a361936352605265716490a64086ba65ba63ba61bab3a9b4a8b9a6768461936052b871a6406540634086ba65ba63bab3a9b9a6b375b175a674a573a53275326490a940a6407384a084914390438043b341a34154314031))).map Grid.toRows)
private def box22837_6_gram3_run0 : Option (Grid 12) := box22837_6_gram3_run0Rows.map Grid.ofRows
private theorem box22837_6_gram3_run0_eq : (box22837_6_gram2_left.bind (run row22837Orientation.signs 32 0xa0b6b096a6b5b0a4b054b9a3b0a3a04360526571b460a640b3a965b761b7a9b6a3b6b9a6a6b57684b084b9a361936352605265716490a64086ba65ba63ba61bab3a9b4a8b9a6768461936052b871a6406540634086ba65ba63bab3a9b9a6b375b175a674a573a53275326490a940a6407384a084914390438043b341a34154314031)) = box22837_6_gram3_run0 := by decide +kernel

private def box22837_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_6_gram3_run0.bind (run row22837Orientation.signs 32 0xa0b6b096a6b5b0a4b054b9a3b0a3a04360526571b460a640b3a965b761b7a9b6a3b6b9a6a6b57684b084b9a361936352605265716490a64086ba65ba63ba61bab3a9))).map Grid.toRows)
private def box22837_6_gram3_run32 : Option (Grid 12) := box22837_6_gram3_run32Rows.map Grid.ofRows
private theorem box22837_6_gram3_run32_eq : (box22837_6_gram3_run0.bind (run row22837Orientation.signs 32 0xa0b6b096a6b5b0a4b054b9a3b0a3a04360526571b460a640b3a965b761b7a9b6a3b6b9a6a6b57684b084b9a361936352605265716490a64086ba65ba63ba61bab3a9)) = box22837_6_gram3_run32 := by decide +kernel

private def box22837_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_6_gram3_run32.bind (run row22837Orientation.signs 1 0xa0b6))).map Grid.toRows)
private def box22837_6_gram3_run64 : Option (Grid 12) := box22837_6_gram3_run64Rows.map Grid.ofRows
private theorem box22837_6_gram3_run64_eq : (box22837_6_gram3_run32.bind (run row22837Orientation.signs 1 0xa0b6)) = box22837_6_gram3_run64 := by decide +kernel

private theorem box22837_6_gram3_run : box22837_6_gram2_left.bind (run row22837Orientation.signs 65 0xa0b6b096a6b5b0a4b054b9a3b0a3a04360526571b460a640b3a965b761b7a9b6a3b6b9a6a6b57684b084b9a361936352605265716490a64086ba65ba63ba61bab3a9b4a8b9a6768461936052b871a6406540634086ba65ba63bab3a9b9a6b375b175a674a573a53275326490a940a6407384a084914390438043b341a34154314031) = box22837_6_gram3_run64 :=
  run_from_eq row22837Orientation.signs 32 33 0xa0b6b096a6b5b0a4b054b9a3b0a3a04360526571b460a640b3a965b761b7a9b6a3b6b9a6a6b57684b084b9a361936352605265716490a64086ba65ba63ba61bab3a9b4a8b9a6768461936052b871a6406540634086ba65ba63bab3a9b9a6b375b175a674a573a53275326490a940a6407384a084914390438043b341a34154314031 box22837_6_gram3_run0_eq (run_from_eq row22837Orientation.signs 32 1 0xa0b6b096a6b5b0a4b054b9a3b0a3a04360526571b460a640b3a965b761b7a9b6a3b6b9a6a6b57684b084b9a361936352605265716490a64086ba65ba63ba61bab3a9 box22837_6_gram3_run32_eq (box22837_6_gram3_run64_eq))

def box22837_6_gram3 : Tree 12 := .close 65 0xa0b6b096a6b5b0a4b054b9a3b0a3a04360526571b460a640b3a965b761b7a9b6a3b6b9a6a6b57684b084b9a361936352605265716490a64086ba65ba63ba61bab3a9b4a8b9a6768461936052b871a6406540634086ba65ba63bab3a9b9a6b375b175a674a573a53275326490a940a6407384a084914390438043b341a34154314031
private theorem box22837_6_gram3_checked : box22837_6_gram3.checkToFrom row22837Orientation.signs (fun _ => false) box22837_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box22837_6_gram3_run (by decide +kernel)

private def box22837_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_6_gram2_right.bind (run row22837Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22837_6_gram4_run0 : Option (Grid 12) := box22837_6_gram4_run0Rows.map Grid.ofRows
private theorem box22837_6_gram4_run0_eq : (box22837_6_gram2_right.bind (run row22837Orientation.signs 1 0x8043)) = box22837_6_gram4_run0 := by decide +kernel

private theorem box22837_6_gram4_run : box22837_6_gram2_right.bind (run row22837Orientation.signs 1 0x8043) = box22837_6_gram4_run0 :=
  box22837_6_gram4_run0_eq

def box22837_6_gram4 : Tree 12 := .close 1 0x8043
private theorem box22837_6_gram4_checked : box22837_6_gram4.checkToFrom row22837Orientation.signs (fun _ => false) box22837_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box22837_6_gram4_run (by decide +kernel)

def box22837_6_gram2 : Tree 12 := .split 25 0xb871b0516490321021303210b1752153753240312130321043a773842153a0512130321043a773842153a532a34121303210 3 4 (142948400496783) box22837_6_gram3 box22837_6_gram4
private theorem box22837_6_gram2_checked : box22837_6_gram2.checkToFrom row22837Orientation.signs (fun _ => false) box22837_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box22837_6_gram2_run box22837_6_gram2_left_eq box22837_6_gram2_right_eq box22837_6_gram3_checked box22837_6_gram4_checked

def box22837_6_gram0 : Tree 12 := .split 15 0x5031b4a1537171a4a18443515021213032105487a187b175215385313210 3 4 (117751248856929) box22837_6_gram1 box22837_6_gram2
private theorem box22837_6_gram0_checked : box22837_6_gram0.checkToFrom row22837Orientation.signs (fun _ => false) box22837_6_start = true :=
  Tree.checkToFrom_split_eq box22837_6_gram0_run box22837_6_gram0_left_eq box22837_6_gram0_right_eq box22837_6_gram1_checked box22837_6_gram2_checked

def box22837_6 : CoherenceTree 12 := .box box22837_6_gram0

theorem box22837_6_checked : box22837_6.withAngles row22837Pattern row22837Orientation.signs row22837Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22837Pattern) (s := row22837Orientation.signs) (cuts := row22837Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box22837_6_gram0)
    box22837_6_start_eq box22837_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
