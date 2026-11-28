module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box10678_5_start : Option (Grid 12) := box10678_5_startRows.map Grid.ofRows
private theorem box10678_5_start_eq : (some (angleStart row10678Pattern row10678Cuts (206004498580110, 206373934487043))) = box10678_5_start := by decide +kernel

private def box10678_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_5_start.bind (run row10678Orientation.signs 7 0x9031213074ba4391904197314031))).map Grid.toRows)
private def box10678_5_gram0_run0 : Option (Grid 12) := box10678_5_gram0_run0Rows.map Grid.ofRows
private theorem box10678_5_gram0_run0_eq : (box10678_5_start.bind (run row10678Orientation.signs 7 0x9031213074ba4391904197314031)) = box10678_5_gram0_run0 := by decide +kernel

private theorem box10678_5_gram0_run : box10678_5_start.bind (run row10678Orientation.signs 7 0x9031213074ba4391904197314031) = box10678_5_gram0_run0 :=
  box10678_5_gram0_run0_eq

private def box10678_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_5_gram0_run0 0 0 4 7 (-97564173193809) false).map Grid.toRows)
private def box10678_5_gram0_left : Option (Grid 12) := box10678_5_gram0_leftRows.map Grid.ofRows
private theorem box10678_5_gram0_left_eq : splitChild? row10678Orientation.signs box10678_5_gram0_run0 0 0 4 7 (-97564173193809) false = box10678_5_gram0_left := by decide +kernel

private def box10678_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_5_gram0_run0 0 0 4 7 (-97564173193809) true).map Grid.toRows)
private def box10678_5_gram0_right : Option (Grid 12) := box10678_5_gram0_rightRows.map Grid.ofRows
private theorem box10678_5_gram0_right_eq : splitChild? row10678Orientation.signs box10678_5_gram0_run0 0 0 4 7 (-97564173193809) true = box10678_5_gram0_right := by decide +kernel

private def box10678_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_5_gram0_left.bind (run row10678Orientation.signs 32 0x9062605292312130321021b9b985b87575b465b460b450b4b9a4a9749574b174b0748754b25470834251b041403174ba43b7b4a775b451b4b1a487949784b174a1745174a193421074bab4a7a97474bab4a7))).map Grid.toRows)
private def box10678_5_gram1_run0 : Option (Grid 12) := box10678_5_gram1_run0Rows.map Grid.ofRows
private theorem box10678_5_gram1_run0_eq : (box10678_5_gram0_left.bind (run row10678Orientation.signs 32 0x9062605292312130321021b9b985b87575b465b460b450b4b9a4a9749574b174b0748754b25470834251b041403174ba43b7b4a775b451b4b1a487949784b174a1745174a193421074bab4a7a97474bab4a7)) = box10678_5_gram1_run0 := by decide +kernel

private def box10678_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_5_gram1_run0.bind (run row10678Orientation.signs 9 0x9062605292312130321021b9b985b87575b4))).map Grid.toRows)
private def box10678_5_gram1_run32 : Option (Grid 12) := box10678_5_gram1_run32Rows.map Grid.ofRows
private theorem box10678_5_gram1_run32_eq : (box10678_5_gram1_run0.bind (run row10678Orientation.signs 9 0x9062605292312130321021b9b985b87575b4)) = box10678_5_gram1_run32 := by decide +kernel

private theorem box10678_5_gram1_run : box10678_5_gram0_left.bind (run row10678Orientation.signs 41 0x9062605292312130321021b9b985b87575b465b460b450b4b9a4a9749574b174b0748754b25470834251b041403174ba43b7b4a775b451b4b1a487949784b174a1745174a193421074bab4a7a97474bab4a7) = box10678_5_gram1_run32 :=
  run_from_eq row10678Orientation.signs 32 9 0x9062605292312130321021b9b985b87575b465b460b450b4b9a4a9749574b174b0748754b25470834251b041403174ba43b7b4a775b451b4b1a487949784b174a1745174a193421074bab4a7a97474bab4a7 box10678_5_gram1_run0_eq (box10678_5_gram1_run32_eq)

def box10678_5_gram1 : Tree 12 := .close 41 0x9062605292312130321021b9b985b87575b465b460b450b4b9a4a9749574b174b0748754b25470834251b041403174ba43b7b4a775b451b4b1a487949784b174a1745174a193421074bab4a7a97474bab4a7
private theorem box10678_5_gram1_checked : box10678_5_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_5_gram1_run (by decide +kernel)

private def box10678_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_5_gram0_right.bind (run row10678Orientation.signs 8 0x43104031431040314310403143104031))).map Grid.toRows)
private def box10678_5_gram2_run0 : Option (Grid 12) := box10678_5_gram2_run0Rows.map Grid.ofRows
private theorem box10678_5_gram2_run0_eq : (box10678_5_gram0_right.bind (run row10678Orientation.signs 8 0x43104031431040314310403143104031)) = box10678_5_gram2_run0 := by decide +kernel

private theorem box10678_5_gram2_run : box10678_5_gram0_right.bind (run row10678Orientation.signs 8 0x43104031431040314310403143104031) = box10678_5_gram2_run0 :=
  box10678_5_gram2_run0_eq

private def box10678_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_5_gram2_run0 0 0 3 4 (91821592618256) false).map Grid.toRows)
private def box10678_5_gram2_left : Option (Grid 12) := box10678_5_gram2_leftRows.map Grid.ofRows
private theorem box10678_5_gram2_left_eq : splitChild? row10678Orientation.signs box10678_5_gram2_run0 0 0 3 4 (91821592618256) false = box10678_5_gram2_left := by decide +kernel

private def box10678_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_5_gram2_run0 0 0 3 4 (91821592618256) true).map Grid.toRows)
private def box10678_5_gram2_right : Option (Grid 12) := box10678_5_gram2_rightRows.map Grid.ofRows
private theorem box10678_5_gram2_right_eq : splitChild? row10678Orientation.signs box10678_5_gram2_run0 0 0 3 4 (91821592618256) true = box10678_5_gram2_right := by decide +kernel

private def box10678_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_5_gram2_left.bind (run row10678Orientation.signs 8 0x7093518350439084a543814340315384))).map Grid.toRows)
private def box10678_5_gram3_run0 : Option (Grid 12) := box10678_5_gram3_run0Rows.map Grid.ofRows
private theorem box10678_5_gram3_run0_eq : (box10678_5_gram2_left.bind (run row10678Orientation.signs 8 0x7093518350439084a543814340315384)) = box10678_5_gram3_run0 := by decide +kernel

private theorem box10678_5_gram3_run : box10678_5_gram2_left.bind (run row10678Orientation.signs 8 0x7093518350439084a543814340315384) = box10678_5_gram3_run0 :=
  box10678_5_gram3_run0_eq

private def box10678_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_5_gram3_run0 0 0 4 7 (-58814140639894) false).map Grid.toRows)
private def box10678_5_gram3_left : Option (Grid 12) := box10678_5_gram3_leftRows.map Grid.ofRows
private theorem box10678_5_gram3_left_eq : splitChild? row10678Orientation.signs box10678_5_gram3_run0 0 0 4 7 (-58814140639894) false = box10678_5_gram3_left := by decide +kernel

private def box10678_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_5_gram3_run0 0 0 4 7 (-58814140639894) true).map Grid.toRows)
private def box10678_5_gram3_right : Option (Grid 12) := box10678_5_gram3_rightRows.map Grid.ofRows
private theorem box10678_5_gram3_right_eq : splitChild? row10678Orientation.signs box10678_5_gram3_run0 0 0 4 7 (-58814140639894) true = box10678_5_gram3_right := by decide +kernel

private def box10678_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_5_gram3_left.bind (run row10678Orientation.signs 22 0x907670b497a49084b074b054a94350629751403143b760b45174b074b3547054b073b37575b465b475bab4a7))).map Grid.toRows)
private def box10678_5_gram4_run0 : Option (Grid 12) := box10678_5_gram4_run0Rows.map Grid.ofRows
private theorem box10678_5_gram4_run0_eq : (box10678_5_gram3_left.bind (run row10678Orientation.signs 22 0x907670b497a49084b074b054a94350629751403143b760b45174b074b3547054b073b37575b465b475bab4a7)) = box10678_5_gram4_run0 := by decide +kernel

private theorem box10678_5_gram4_run : box10678_5_gram3_left.bind (run row10678Orientation.signs 22 0x907670b497a49084b074b054a94350629751403143b760b45174b074b3547054b073b37575b465b475bab4a7) = box10678_5_gram4_run0 :=
  box10678_5_gram4_run0_eq

def box10678_5_gram4 : Tree 12 := .close 22 0x907670b497a49084b074b054a94350629751403143b760b45174b074b3547054b073b37575b465b475bab4a7
private theorem box10678_5_gram4_checked : box10678_5_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box10678_5_gram4_run (by decide +kernel)

private def box10678_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_5_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043))).map Grid.toRows)
private def box10678_5_gram5_run0 : Option (Grid 12) := box10678_5_gram5_run0Rows.map Grid.ofRows
private theorem box10678_5_gram5_run0_eq : (box10678_5_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043)) = box10678_5_gram5_run0 := by decide +kernel

private theorem box10678_5_gram5_run : box10678_5_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043) = box10678_5_gram5_run0 :=
  box10678_5_gram5_run0_eq

def box10678_5_gram5 : Tree 12 := .close 3 0x907397437043
private theorem box10678_5_gram5_checked : box10678_5_gram5.checkToFrom row10678Orientation.signs (fun _ => false) box10678_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box10678_5_gram5_run (by decide +kernel)

def box10678_5_gram3 : Tree 12 := .split 8 0x7093518350439084a543814340315384 4 7 (-58814140639894) box10678_5_gram4 box10678_5_gram5
private theorem box10678_5_gram3_checked : box10678_5_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box10678_5_gram3_run box10678_5_gram3_left_eq box10678_5_gram3_right_eq box10678_5_gram4_checked box10678_5_gram5_checked

private def box10678_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_5_gram2_right.bind (run row10678Orientation.signs 32 0x3190907670546093975175ba5198a5b79384918490845084814380434031a540431075baa5b797a450845174a04380434031a5405140431075baa5985084a9439543a0438043a041403153404310938453845084a1838143403143104031))).map Grid.toRows)
private def box10678_5_gram6_run0 : Option (Grid 12) := box10678_5_gram6_run0Rows.map Grid.ofRows
private theorem box10678_5_gram6_run0_eq : (box10678_5_gram2_right.bind (run row10678Orientation.signs 32 0x3190907670546093975175ba5198a5b79384918490845084814380434031a540431075baa5b797a450845174a04380434031a5405140431075baa5985084a9439543a0438043a041403153404310938453845084a1838143403143104031)) = box10678_5_gram6_run0 := by decide +kernel

private def box10678_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_5_gram6_run0.bind (run row10678Orientation.signs 15 0x3190907670546093975175ba5198a5b79384918490845084814380434031))).map Grid.toRows)
private def box10678_5_gram6_run32 : Option (Grid 12) := box10678_5_gram6_run32Rows.map Grid.ofRows
private theorem box10678_5_gram6_run32_eq : (box10678_5_gram6_run0.bind (run row10678Orientation.signs 15 0x3190907670546093975175ba5198a5b79384918490845084814380434031)) = box10678_5_gram6_run32 := by decide +kernel

private theorem box10678_5_gram6_run : box10678_5_gram2_right.bind (run row10678Orientation.signs 47 0x3190907670546093975175ba5198a5b79384918490845084814380434031a540431075baa5b797a450845174a04380434031a5405140431075baa5985084a9439543a0438043a041403153404310938453845084a1838143403143104031) = box10678_5_gram6_run32 :=
  run_from_eq row10678Orientation.signs 32 15 0x3190907670546093975175ba5198a5b79384918490845084814380434031a540431075baa5b797a450845174a04380434031a5405140431075baa5985084a9439543a0438043a041403153404310938453845084a1838143403143104031 box10678_5_gram6_run0_eq (box10678_5_gram6_run32_eq)

def box10678_5_gram6 : Tree 12 := .close 47 0x3190907670546093975175ba5198a5b79384918490845084814380434031a540431075baa5b797a450845174a04380434031a5405140431075baa5985084a9439543a0438043a041403153404310938453845084a1838143403143104031
private theorem box10678_5_gram6_checked : box10678_5_gram6.checkToFrom row10678Orientation.signs (fun _ => false) box10678_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box10678_5_gram6_run (by decide +kernel)

def box10678_5_gram2 : Tree 12 := .split 8 0x43104031431040314310403143104031 3 4 (91821592618256) box10678_5_gram3 box10678_5_gram6
private theorem box10678_5_gram2_checked : box10678_5_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_5_gram2_run box10678_5_gram2_left_eq box10678_5_gram2_right_eq box10678_5_gram3_checked box10678_5_gram6_checked

def box10678_5_gram0 : Tree 12 := .split 7 0x9031213074ba4391904197314031 4 7 (-97564173193809) box10678_5_gram1 box10678_5_gram2
private theorem box10678_5_gram0_checked : box10678_5_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_5_start = true :=
  Tree.checkToFrom_split_eq box10678_5_gram0_run box10678_5_gram0_left_eq box10678_5_gram0_right_eq box10678_5_gram1_checked box10678_5_gram2_checked

def box10678_5 : CoherenceTree 12 := .box box10678_5_gram0

theorem box10678_5_checked : box10678_5.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box10678_5_gram0)
    box10678_5_start_eq box10678_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
