module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (208959985835573, 209698857649439)))).map Grid.toRows)
private def box8410_14_start : Option (Grid 12) := box8410_14_startRows.map Grid.ofRows
private theorem box8410_14_start_eq : (some (angleStart row8410Pattern row8410Cuts (208959985835573, 209698857649439))) = box8410_14_start := by decide +kernel

private def box8410_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_14_start.bind (run row8410Orientation.signs 32 0x95ba75ba728564b9b5a6b685a28576b972a8b5a682a6b685a2858041403187bab5a865a8b5a682a664a5b685a685a285a865a265826565a8b5a685a682a672a5b685a685a285a865a265714343713210a4b965a8b5a685a682a6b685a685a285a865b17371436582))).map Grid.toRows)
private def box8410_14_gram0_run0 : Option (Grid 12) := box8410_14_gram0_run0Rows.map Grid.ofRows
private theorem box8410_14_gram0_run0_eq : (box8410_14_start.bind (run row8410Orientation.signs 32 0x95ba75ba728564b9b5a6b685a28576b972a8b5a682a6b685a2858041403187bab5a865a8b5a682a664a5b685a685a285a865a265826565a8b5a685a682a672a5b685a685a285a865a265714343713210a4b965a8b5a685a682a6b685a685a285a865b17371436582)) = box8410_14_gram0_run0 := by decide +kernel

private def box8410_14_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_14_gram0_run0.bind (run row8410Orientation.signs 20 0x95ba75ba728564b9b5a6b685a28576b972a8b5a682a6b685a2858041403187bab5a865a8b5a682a6))).map Grid.toRows)
private def box8410_14_gram0_run32 : Option (Grid 12) := box8410_14_gram0_run32Rows.map Grid.ofRows
private theorem box8410_14_gram0_run32_eq : (box8410_14_gram0_run0.bind (run row8410Orientation.signs 20 0x95ba75ba728564b9b5a6b685a28576b972a8b5a682a6b685a2858041403187bab5a865a8b5a682a6)) = box8410_14_gram0_run32 := by decide +kernel

private theorem box8410_14_gram0_run : box8410_14_start.bind (run row8410Orientation.signs 52 0x95ba75ba728564b9b5a6b685a28576b972a8b5a682a6b685a2858041403187bab5a865a8b5a682a664a5b685a685a285a865a265826565a8b5a685a682a672a5b685a685a285a865a265714343713210a4b965a8b5a685a682a6b685a685a285a865b17371436582) = box8410_14_gram0_run32 :=
  run_from_eq row8410Orientation.signs 32 20 0x95ba75ba728564b9b5a6b685a28576b972a8b5a682a6b685a2858041403187bab5a865a8b5a682a664a5b685a685a285a865a265826565a8b5a685a682a672a5b685a685a285a865a265714343713210a4b965a8b5a685a682a6b685a685a285a865b17371436582 box8410_14_gram0_run0_eq (box8410_14_gram0_run32_eq)

private def box8410_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_14_gram0_run32 0 0 1 11 (94674775524400) false).map Grid.toRows)
private def box8410_14_gram0_left : Option (Grid 12) := box8410_14_gram0_leftRows.map Grid.ofRows
private theorem box8410_14_gram0_left_eq : splitChild? row8410Orientation.signs box8410_14_gram0_run32 0 0 1 11 (94674775524400) false = box8410_14_gram0_left := by decide +kernel

private def box8410_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_14_gram0_run32 0 0 1 11 (94674775524400) true).map Grid.toRows)
private def box8410_14_gram0_right : Option (Grid 12) := box8410_14_gram0_rightRows.map Grid.ofRows
private theorem box8410_14_gram0_right_eq : splitChild? row8410Orientation.signs box8410_14_gram0_run32 0 0 1 11 (94674775524400) true = box8410_14_gram0_right := by decide +kernel

private def box8410_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_14_gram0_left.bind (run row8410Orientation.signs 32 0x327072607650724032407620432070a860a850a8a08780a6607540756074507480a2a0528052a03170314031a0875074a073714343717031a1b9a1b7b174a154715451b974a9a46542658074))).map Grid.toRows)
private def box8410_14_gram1_run0 : Option (Grid 12) := box8410_14_gram1_run0Rows.map Grid.ofRows
private theorem box8410_14_gram1_run0_eq : (box8410_14_gram0_left.bind (run row8410Orientation.signs 32 0x327072607650724032407620432070a860a850a8a08780a6607540756074507480a2a0528052a03170314031a0875074a073714343717031a1b9a1b7b174a154715451b974a9a46542658074)) = box8410_14_gram1_run0 := by decide +kernel

private def box8410_14_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_14_gram1_run0.bind (run row8410Orientation.signs 6 0x327072607650724032407620))).map Grid.toRows)
private def box8410_14_gram1_run32 : Option (Grid 12) := box8410_14_gram1_run32Rows.map Grid.ofRows
private theorem box8410_14_gram1_run32_eq : (box8410_14_gram1_run0.bind (run row8410Orientation.signs 6 0x327072607650724032407620)) = box8410_14_gram1_run32 := by decide +kernel

private theorem box8410_14_gram1_run : box8410_14_gram0_left.bind (run row8410Orientation.signs 38 0x327072607650724032407620432070a860a850a8a08780a6607540756074507480a2a0528052a03170314031a0875074a073714343717031a1b9a1b7b174a154715451b974a9a46542658074) = box8410_14_gram1_run32 :=
  run_from_eq row8410Orientation.signs 32 6 0x327072607650724032407620432070a860a850a8a08780a6607540756074507480a2a0528052a03170314031a0875074a073714343717031a1b9a1b7b174a154715451b974a9a46542658074 box8410_14_gram1_run0_eq (box8410_14_gram1_run32_eq)

def box8410_14_gram1 : Tree 12 := .close 38 0x327072607650724032407620432070a860a850a8a08780a6607540756074507480a2a0528052a03170314031a0875074a073714343717031a1b9a1b7b174a154715451b974a9a46542658074
private theorem box8410_14_gram1_checked : box8410_14_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box8410_14_gram1_run (by decide +kernel)

private def box8410_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_14_gram0_right.bind (run row8410Orientation.signs 4 0x2130b475a4654265))).map Grid.toRows)
private def box8410_14_gram2_run0 : Option (Grid 12) := box8410_14_gram2_run0Rows.map Grid.ofRows
private theorem box8410_14_gram2_run0_eq : (box8410_14_gram0_right.bind (run row8410Orientation.signs 4 0x2130b475a4654265)) = box8410_14_gram2_run0 := by decide +kernel

private theorem box8410_14_gram2_run : box8410_14_gram0_right.bind (run row8410Orientation.signs 4 0x2130b475a4654265) = box8410_14_gram2_run0 :=
  box8410_14_gram2_run0_eq

private def box8410_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_14_gram2_run0 0 0 1 11 (152186816586919) false).map Grid.toRows)
private def box8410_14_gram2_left : Option (Grid 12) := box8410_14_gram2_leftRows.map Grid.ofRows
private theorem box8410_14_gram2_left_eq : splitChild? row8410Orientation.signs box8410_14_gram2_run0 0 0 1 11 (152186816586919) false = box8410_14_gram2_left := by decide +kernel

private def box8410_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_14_gram2_run0 0 0 1 11 (152186816586919) true).map Grid.toRows)
private def box8410_14_gram2_right : Option (Grid 12) := box8410_14_gram2_rightRows.map Grid.ofRows
private theorem box8410_14_gram2_right_eq : splitChild? row8410Orientation.signs box8410_14_gram2_run0 0 0 1 11 (152186816586919) true = box8410_14_gram2_right := by decide +kernel

private def box8410_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_14_gram2_left.bind (run row8410Orientation.signs 27 0x742074a94075507440a2a052a241a03121a0a130a08780a28041a03170314031a087a0737143a0528052437150747031a1b971b9a1b7))).map Grid.toRows)
private def box8410_14_gram3_run0 : Option (Grid 12) := box8410_14_gram3_run0Rows.map Grid.ofRows
private theorem box8410_14_gram3_run0_eq : (box8410_14_gram2_left.bind (run row8410Orientation.signs 27 0x742074a94075507440a2a052a241a03121a0a130a08780a28041a03170314031a087a0737143a0528052437150747031a1b971b9a1b7)) = box8410_14_gram3_run0 := by decide +kernel

private theorem box8410_14_gram3_run : box8410_14_gram2_left.bind (run row8410Orientation.signs 27 0x742074a94075507440a2a052a241a03121a0a130a08780a28041a03170314031a087a0737143a0528052437150747031a1b971b9a1b7) = box8410_14_gram3_run0 :=
  box8410_14_gram3_run0_eq

def box8410_14_gram3 : Tree 12 := .close 27 0x742074a94075507440a2a052a241a03121a0a130a08780a28041a03170314031a087a0737143a0528052437150747031a1b971b9a1b7
private theorem box8410_14_gram3_checked : box8410_14_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box8410_14_gram3_run (by decide +kernel)

private def box8410_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_14_gram2_right.bind (run row8410Orientation.signs 10 0xb954b43143a993b7b341b43143a993b793bab341))).map Grid.toRows)
private def box8410_14_gram4_run0 : Option (Grid 12) := box8410_14_gram4_run0Rows.map Grid.ofRows
private theorem box8410_14_gram4_run0_eq : (box8410_14_gram2_right.bind (run row8410Orientation.signs 10 0xb954b43143a993b7b341b43143a993b793bab341)) = box8410_14_gram4_run0 := by decide +kernel

private theorem box8410_14_gram4_run : box8410_14_gram2_right.bind (run row8410Orientation.signs 10 0xb954b43143a993b7b341b43143a993b793bab341) = box8410_14_gram4_run0 :=
  box8410_14_gram4_run0_eq

def box8410_14_gram4 : Tree 12 := .close 10 0xb954b43143a993b7b341b43143a993b793bab341
private theorem box8410_14_gram4_checked : box8410_14_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box8410_14_gram4_run (by decide +kernel)

def box8410_14_gram2 : Tree 12 := .split 4 0x2130b475a4654265 1 11 (152186816586919) box8410_14_gram3 box8410_14_gram4
private theorem box8410_14_gram2_checked : box8410_14_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_14_gram2_run box8410_14_gram2_left_eq box8410_14_gram2_right_eq box8410_14_gram3_checked box8410_14_gram4_checked

def box8410_14_gram0 : Tree 12 := .split 52 0x95ba75ba728564b9b5a6b685a28576b972a8b5a682a6b685a2858041403187bab5a865a8b5a682a664a5b685a685a285a865a265826565a8b5a685a682a672a5b685a685a285a865a265714343713210a4b965a8b5a685a682a6b685a685a285a865b17371436582 1 11 (94674775524400) box8410_14_gram1 box8410_14_gram2
private theorem box8410_14_gram0_checked : box8410_14_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_14_start = true :=
  Tree.checkToFrom_split_eq box8410_14_gram0_run box8410_14_gram0_left_eq box8410_14_gram0_right_eq box8410_14_gram1_checked box8410_14_gram2_checked

def box8410_14 : CoherenceTree 12 := .box box8410_14_gram0

theorem box8410_14_checked : box8410_14.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (208959985835573, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209698857649439)) (t := box8410_14_gram0)
    box8410_14_start_eq box8410_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
