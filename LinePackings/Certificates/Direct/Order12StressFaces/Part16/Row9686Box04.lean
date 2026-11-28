module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9686_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9686Pattern row9686Cuts (208221114021707, 208959985835573)))).map Grid.toRows)
private def box9686_4_start : Option (Grid 12) := box9686_4_startRows.map Grid.ofRows
private theorem box9686_4_start_eq : (some (angleStart row9686Pattern row9686Cuts (208221114021707, 208959985835573))) = box9686_4_start := by decide +kernel

private def box9686_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_4_start.bind (run row9686Orientation.signs 22 0x40314380431040314380431040314380431040314380431040314380431040314380431074a6726140212140))).map Grid.toRows)
private def box9686_4_gram0_run0 : Option (Grid 12) := box9686_4_gram0_run0Rows.map Grid.ofRows
private theorem box9686_4_gram0_run0_eq : (box9686_4_start.bind (run row9686Orientation.signs 22 0x40314380431040314380431040314380431040314380431040314380431040314380431074a6726140212140)) = box9686_4_gram0_run0 := by decide +kernel

private theorem box9686_4_gram0_run : box9686_4_start.bind (run row9686Orientation.signs 22 0x40314380431040314380431040314380431040314380431040314380431040314380431074a6726140212140) = box9686_4_gram0_run0 :=
  box9686_4_gram0_run0_eq

private def box9686_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_4_gram0_run0 0 0 3 4 (101686178564808) false).map Grid.toRows)
private def box9686_4_gram0_left : Option (Grid 12) := box9686_4_gram0_leftRows.map Grid.ofRows
private theorem box9686_4_gram0_left_eq : splitChild? row9686Orientation.signs box9686_4_gram0_run0 0 0 3 4 (101686178564808) false = box9686_4_gram0_left := by decide +kernel

private def box9686_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_4_gram0_run0 0 0 3 4 (101686178564808) true).map Grid.toRows)
private def box9686_4_gram0_right : Option (Grid 12) := box9686_4_gram0_rightRows.map Grid.ofRows
private theorem box9686_4_gram0_right_eq : splitChild? row9686Orientation.signs box9686_4_gram0_run0 0 0 3 4 (101686178564808) true = box9686_4_gram0_right := by decide +kernel

private def box9686_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_4_gram0_left.bind (run row9686Orientation.signs 25 0xb964824382403240b4769674823140314380213074a9a497814340314380324074a9a4974031438074a9a497824140313210))).map Grid.toRows)
private def box9686_4_gram1_run0 : Option (Grid 12) := box9686_4_gram1_run0Rows.map Grid.ofRows
private theorem box9686_4_gram1_run0_eq : (box9686_4_gram0_left.bind (run row9686Orientation.signs 25 0xb964824382403240b4769674823140314380213074a9a497814340314380324074a9a4974031438074a9a497824140313210)) = box9686_4_gram1_run0 := by decide +kernel

private theorem box9686_4_gram1_run : box9686_4_gram0_left.bind (run row9686Orientation.signs 25 0xb964824382403240b4769674823140314380213074a9a497814340314380324074a9a4974031438074a9a497824140313210) = box9686_4_gram1_run0 :=
  box9686_4_gram1_run0_eq

private def box9686_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_4_gram1_run0 0 0 4 7 (-94412370936358) false).map Grid.toRows)
private def box9686_4_gram1_left : Option (Grid 12) := box9686_4_gram1_leftRows.map Grid.ofRows
private theorem box9686_4_gram1_left_eq : splitChild? row9686Orientation.signs box9686_4_gram1_run0 0 0 4 7 (-94412370936358) false = box9686_4_gram1_left := by decide +kernel

private def box9686_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_4_gram1_run0 0 0 4 7 (-94412370936358) true).map Grid.toRows)
private def box9686_4_gram1_right : Option (Grid 12) := box9686_4_gram1_rightRows.map Grid.ofRows
private theorem box9686_4_gram1_right_eq : splitChild? row9686Orientation.signs box9686_4_gram1_run0 0 0 4 7 (-94412370936358) true = box9686_4_gram1_right := by decide +kernel

private def box9686_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_4_gram1_left.bind (run row9686Orientation.signs 32 0x40b8b4a2b062403143a7a2b5ba7560a4b284ba64a043b4a2a342a042a49782b6a2b5b284ba6475ba74a9b298b9a7a697a49782b6b4769276ba7596748674b274b96475ba74a9a497b47672a496747264864274a9a497))).map Grid.toRows)
private def box9686_4_gram2_run0 : Option (Grid 12) := box9686_4_gram2_run0Rows.map Grid.ofRows
private theorem box9686_4_gram2_run0_eq : (box9686_4_gram1_left.bind (run row9686Orientation.signs 32 0x40b8b4a2b062403143a7a2b5ba7560a4b284ba64a043b4a2a342a042a49782b6a2b5b284ba6475ba74a9b298b9a7a697a49782b6b4769276ba7596748674b274b96475ba74a9a497b47672a496747264864274a9a497)) = box9686_4_gram2_run0 := by decide +kernel

private def box9686_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_4_gram2_run0.bind (run row9686Orientation.signs 11 0x40b8b4a2b062403143a7a2b5ba7560a4b284ba64a043))).map Grid.toRows)
private def box9686_4_gram2_run32 : Option (Grid 12) := box9686_4_gram2_run32Rows.map Grid.ofRows
private theorem box9686_4_gram2_run32_eq : (box9686_4_gram2_run0.bind (run row9686Orientation.signs 11 0x40b8b4a2b062403143a7a2b5ba7560a4b284ba64a043)) = box9686_4_gram2_run32 := by decide +kernel

private theorem box9686_4_gram2_run : box9686_4_gram1_left.bind (run row9686Orientation.signs 43 0x40b8b4a2b062403143a7a2b5ba7560a4b284ba64a043b4a2a342a042a49782b6a2b5b284ba6475ba74a9b298b9a7a697a49782b6b4769276ba7596748674b274b96475ba74a9a497b47672a496747264864274a9a497) = box9686_4_gram2_run32 :=
  run_from_eq row9686Orientation.signs 32 11 0x40b8b4a2b062403143a7a2b5ba7560a4b284ba64a043b4a2a342a042a49782b6a2b5b284ba6475ba74a9b298b9a7a697a49782b6b4769276ba7596748674b274b96475ba74a9a497b47672a496747264864274a9a497 box9686_4_gram2_run0_eq (box9686_4_gram2_run32_eq)

def box9686_4_gram2 : Tree 12 := .close 43 0x40b8b4a2b062403143a7a2b5ba7560a4b284ba64a043b4a2a342a042a49782b6a2b5b284ba6475ba74a9b298b9a7a697a49782b6b4769276ba7596748674b274b96475ba74a9a497b47672a496747264864274a9a497
private theorem box9686_4_gram2_checked : box9686_4_gram2.checkToFrom row9686Orientation.signs (fun _ => false) box9686_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box9686_4_gram2_run (by decide +kernel)

private def box9686_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_4_gram1_right.bind (run row9686Orientation.signs 32 0x40b88043b062403143a760a4a074a073a342a0427042a03270324031324043a7a49774a672a6a2b5b284ba64a342a69782b6a2b5b28496748674ba648642a49782b674a68642b298a69782b6b976b476927696748674b27472648642))).map Grid.toRows)
private def box9686_4_gram3_run0 : Option (Grid 12) := box9686_4_gram3_run0Rows.map Grid.ofRows
private theorem box9686_4_gram3_run0_eq : (box9686_4_gram1_right.bind (run row9686Orientation.signs 32 0x40b88043b062403143a760a4a074a073a342a0427042a03270324031324043a7a49774a672a6a2b5b284ba64a342a69782b6a2b5b28496748674ba648642a49782b674a68642b298a69782b6b976b476927696748674b27472648642)) = box9686_4_gram3_run0 := by decide +kernel

private def box9686_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_4_gram3_run0.bind (run row9686Orientation.signs 14 0x40b88043b062403143a760a4a074a073a342a0427042a03270324031))).map Grid.toRows)
private def box9686_4_gram3_run32 : Option (Grid 12) := box9686_4_gram3_run32Rows.map Grid.ofRows
private theorem box9686_4_gram3_run32_eq : (box9686_4_gram3_run0.bind (run row9686Orientation.signs 14 0x40b88043b062403143a760a4a074a073a342a0427042a03270324031)) = box9686_4_gram3_run32 := by decide +kernel

private theorem box9686_4_gram3_run : box9686_4_gram1_right.bind (run row9686Orientation.signs 46 0x40b88043b062403143a760a4a074a073a342a0427042a03270324031324043a7a49774a672a6a2b5b284ba64a342a69782b6a2b5b28496748674ba648642a49782b674a68642b298a69782b6b976b476927696748674b27472648642) = box9686_4_gram3_run32 :=
  run_from_eq row9686Orientation.signs 32 14 0x40b88043b062403143a760a4a074a073a342a0427042a03270324031324043a7a49774a672a6a2b5b284ba64a342a69782b6a2b5b28496748674ba648642a49782b674a68642b298a69782b6b976b476927696748674b27472648642 box9686_4_gram3_run0_eq (box9686_4_gram3_run32_eq)

def box9686_4_gram3 : Tree 12 := .close 46 0x40b88043b062403143a760a4a074a073a342a0427042a03270324031324043a7a49774a672a6a2b5b284ba64a342a69782b6a2b5b28496748674ba648642a49782b674a68642b298a69782b6b976b476927696748674b27472648642
private theorem box9686_4_gram3_checked : box9686_4_gram3.checkToFrom row9686Orientation.signs (fun _ => false) box9686_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box9686_4_gram3_run (by decide +kernel)

def box9686_4_gram1 : Tree 12 := .split 25 0xb964824382403240b4769674823140314380213074a9a497814340314380324074a9a4974031438074a9a497824140313210 4 7 (-94412370936358) box9686_4_gram2 box9686_4_gram3
private theorem box9686_4_gram1_checked : box9686_4_gram1.checkToFrom row9686Orientation.signs (fun _ => false) box9686_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box9686_4_gram1_run box9686_4_gram1_left_eq box9686_4_gram1_right_eq box9686_4_gram2_checked box9686_4_gram3_checked

private def box9686_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_4_gram0_right.bind (run row9686Orientation.signs 32 0x432042b882b6b483b46386438243b36286426342b27172617231423140318240324021304310b384b18482939263b1638143214380436342824140313240431032109276b4639643403121404310))).map Grid.toRows)
private def box9686_4_gram4_run0 : Option (Grid 12) := box9686_4_gram4_run0Rows.map Grid.ofRows
private theorem box9686_4_gram4_run0_eq : (box9686_4_gram0_right.bind (run row9686Orientation.signs 32 0x432042b882b6b483b46386438243b36286426342b27172617231423140318240324021304310b384b18482939263b1638143214380436342824140313240431032109276b4639643403121404310)) = box9686_4_gram4_run0 := by decide +kernel

private def box9686_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_4_gram4_run0.bind (run row9686Orientation.signs 7 0x432042b882b6b483b46386438243))).map Grid.toRows)
private def box9686_4_gram4_run32 : Option (Grid 12) := box9686_4_gram4_run32Rows.map Grid.ofRows
private theorem box9686_4_gram4_run32_eq : (box9686_4_gram4_run0.bind (run row9686Orientation.signs 7 0x432042b882b6b483b46386438243)) = box9686_4_gram4_run32 := by decide +kernel

private theorem box9686_4_gram4_run : box9686_4_gram0_right.bind (run row9686Orientation.signs 39 0x432042b882b6b483b46386438243b36286426342b27172617231423140318240324021304310b384b18482939263b1638143214380436342824140313240431032109276b4639643403121404310) = box9686_4_gram4_run32 :=
  run_from_eq row9686Orientation.signs 32 7 0x432042b882b6b483b46386438243b36286426342b27172617231423140318240324021304310b384b18482939263b1638143214380436342824140313240431032109276b4639643403121404310 box9686_4_gram4_run0_eq (box9686_4_gram4_run32_eq)

def box9686_4_gram4 : Tree 12 := .close 39 0x432042b882b6b483b46386438243b36286426342b27172617231423140318240324021304310b384b18482939263b1638143214380436342824140313240431032109276b4639643403121404310
private theorem box9686_4_gram4_checked : box9686_4_gram4.checkToFrom row9686Orientation.signs (fun _ => false) box9686_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box9686_4_gram4_run (by decide +kernel)

def box9686_4_gram0 : Tree 12 := .split 22 0x40314380431040314380431040314380431040314380431040314380431040314380431074a6726140212140 3 4 (101686178564808) box9686_4_gram1 box9686_4_gram4
private theorem box9686_4_gram0_checked : box9686_4_gram0.checkToFrom row9686Orientation.signs (fun _ => false) box9686_4_start = true :=
  Tree.checkToFrom_split_eq box9686_4_gram0_run box9686_4_gram0_left_eq box9686_4_gram0_right_eq box9686_4_gram1_checked box9686_4_gram4_checked

def box9686_4 : CoherenceTree 12 := .box box9686_4_gram0

theorem box9686_4_checked : box9686_4.withAngles row9686Pattern row9686Orientation.signs row9686Cuts
    (fun _ _ => false) (208221114021707, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9686Pattern) (s := row9686Orientation.signs) (cuts := row9686Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208959985835573)) (t := box9686_4_gram0)
    box9686_4_start_eq box9686_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
