module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27061_10_start : Option (Grid 12) := box27061_10_startRows.map Grid.ofRows
private theorem box27061_10_start_eq : (some (angleStart row27061Pattern row27061Cuts (207482242207841, 207851678114774))) = box27061_10_start := by decide +kernel

private def box27061_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_10_start.bind (run row27061Orientation.signs 7 0xb061a041a964a653a04390416031))).map Grid.toRows)
private def box27061_10_gram0_run0 : Option (Grid 12) := box27061_10_gram0_run0Rows.map Grid.ofRows
private theorem box27061_10_gram0_run0_eq : (box27061_10_start.bind (run row27061Orientation.signs 7 0xb061a041a964a653a04390416031)) = box27061_10_gram0_run0 := by decide +kernel

private theorem box27061_10_gram0_run : box27061_10_start.bind (run row27061Orientation.signs 7 0xb061a041a964a653a04390416031) = box27061_10_gram0_run0 :=
  box27061_10_gram0_run0_eq

private def box27061_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_10_gram0_run0 0 0 4 11 (-109353636534866) false).map Grid.toRows)
private def box27061_10_gram0_left : Option (Grid 12) := box27061_10_gram0_leftRows.map Grid.ofRows
private theorem box27061_10_gram0_left_eq : splitChild? row27061Orientation.signs box27061_10_gram0_run0 0 0 4 11 (-109353636534866) false = box27061_10_gram0_left := by decide +kernel

private def box27061_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_10_gram0_run0 0 0 4 11 (-109353636534866) true).map Grid.toRows)
private def box27061_10_gram0_right : Option (Grid 12) := box27061_10_gram0_rightRows.map Grid.ofRows
private theorem box27061_10_gram0_right_eq : splitChild? row27061Orientation.signs box27061_10_gram0_run0 0 0 4 11 (-109353636534866) true = box27061_10_gram0_right := by decide +kernel

private def box27061_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_10_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64))).map Grid.toRows)
private def box27061_10_gram1_run0 : Option (Grid 12) := box27061_10_gram1_run0Rows.map Grid.ofRows
private theorem box27061_10_gram1_run0_eq : (box27061_10_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64)) = box27061_10_gram1_run0 := by decide +kernel

private theorem box27061_10_gram1_run : box27061_10_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64) = box27061_10_gram1_run0 :=
  box27061_10_gram1_run0_eq

def box27061_10_gram1 : Tree 12 := .close 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64
private theorem box27061_10_gram1_checked : box27061_10_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_10_gram1_run (by decide +kernel)

private theorem box27061_10_gram2_run : box27061_10_gram0_right.bind (run row27061Orientation.signs 0 0x0) = box27061_10_gram0_right :=
  run_from_zero row27061Orientation.signs 0 box27061_10_gram0_right

private def box27061_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_10_gram0_right 0 0 1 11 (77562242664562) false).map Grid.toRows)
private def box27061_10_gram2_left : Option (Grid 12) := box27061_10_gram2_leftRows.map Grid.ofRows
private theorem box27061_10_gram2_left_eq : splitChild? row27061Orientation.signs box27061_10_gram0_right 0 0 1 11 (77562242664562) false = box27061_10_gram2_left := by decide +kernel

private def box27061_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_10_gram0_right 0 0 1 11 (77562242664562) true).map Grid.toRows)
private def box27061_10_gram2_right : Option (Grid 12) := box27061_10_gram2_rightRows.map Grid.ofRows
private theorem box27061_10_gram2_right_eq : splitChild? row27061Orientation.signs box27061_10_gram0_right 0 0 1 11 (77562242664562) true = box27061_10_gram2_right := by decide +kernel

private def box27061_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_10_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1))).map Grid.toRows)
private def box27061_10_gram3_run0 : Option (Grid 12) := box27061_10_gram3_run0Rows.map Grid.ofRows
private theorem box27061_10_gram3_run0_eq : (box27061_10_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1)) = box27061_10_gram3_run0 := by decide +kernel

private theorem box27061_10_gram3_run : box27061_10_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1) = box27061_10_gram3_run0 :=
  box27061_10_gram3_run0_eq

def box27061_10_gram3 : Tree 12 := .close 2 0xb96496b1
private theorem box27061_10_gram3_checked : box27061_10_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_10_gram3_run (by decide +kernel)

private def box27061_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_10_gram2_right.bind (run row27061Orientation.signs 1 0xb261))).map Grid.toRows)
private def box27061_10_gram4_run0 : Option (Grid 12) := box27061_10_gram4_run0Rows.map Grid.ofRows
private theorem box27061_10_gram4_run0_eq : (box27061_10_gram2_right.bind (run row27061Orientation.signs 1 0xb261)) = box27061_10_gram4_run0 := by decide +kernel

private theorem box27061_10_gram4_run : box27061_10_gram2_right.bind (run row27061Orientation.signs 1 0xb261) = box27061_10_gram4_run0 :=
  box27061_10_gram4_run0_eq

private def box27061_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_10_gram4_run0 0 0 4 11 (-66879677699558) false).map Grid.toRows)
private def box27061_10_gram4_left : Option (Grid 12) := box27061_10_gram4_leftRows.map Grid.ofRows
private theorem box27061_10_gram4_left_eq : splitChild? row27061Orientation.signs box27061_10_gram4_run0 0 0 4 11 (-66879677699558) false = box27061_10_gram4_left := by decide +kernel

private def box27061_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_10_gram4_run0 0 0 4 11 (-66879677699558) true).map Grid.toRows)
private def box27061_10_gram4_right : Option (Grid 12) := box27061_10_gram4_rightRows.map Grid.ofRows
private theorem box27061_10_gram4_right_eq : splitChild? row27061Orientation.signs box27061_10_gram4_run0 0 0 4 11 (-66879677699558) true = box27061_10_gram4_right := by decide +kernel

private def box27061_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_10_gram4_left.bind (run row27061Orientation.signs 1 0xb3a4))).map Grid.toRows)
private def box27061_10_gram5_run0 : Option (Grid 12) := box27061_10_gram5_run0Rows.map Grid.ofRows
private theorem box27061_10_gram5_run0_eq : (box27061_10_gram4_left.bind (run row27061Orientation.signs 1 0xb3a4)) = box27061_10_gram5_run0 := by decide +kernel

private theorem box27061_10_gram5_run : box27061_10_gram4_left.bind (run row27061Orientation.signs 1 0xb3a4) = box27061_10_gram5_run0 :=
  box27061_10_gram5_run0_eq

private def box27061_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_10_gram5_run0 0 0 1 11 (104140504564718) false).map Grid.toRows)
private def box27061_10_gram5_left : Option (Grid 12) := box27061_10_gram5_leftRows.map Grid.ofRows
private theorem box27061_10_gram5_left_eq : splitChild? row27061Orientation.signs box27061_10_gram5_run0 0 0 1 11 (104140504564718) false = box27061_10_gram5_left := by decide +kernel

private def box27061_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_10_gram5_run0 0 0 1 11 (104140504564718) true).map Grid.toRows)
private def box27061_10_gram5_right : Option (Grid 12) := box27061_10_gram5_rightRows.map Grid.ofRows
private theorem box27061_10_gram5_right_eq : splitChild? row27061Orientation.signs box27061_10_gram5_run0 0 0 1 11 (104140504564718) true = box27061_10_gram5_right := by decide +kernel

private def box27061_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_10_gram5_left.bind (run row27061Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box27061_10_gram6_run0 : Option (Grid 12) := box27061_10_gram6_run0Rows.map Grid.ofRows
private theorem box27061_10_gram6_run0_eq : (box27061_10_gram5_left.bind (run row27061Orientation.signs 1 0x61a4)) = box27061_10_gram6_run0 := by decide +kernel

private theorem box27061_10_gram6_run : box27061_10_gram5_left.bind (run row27061Orientation.signs 1 0x61a4) = box27061_10_gram6_run0 :=
  box27061_10_gram6_run0_eq

private def box27061_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_10_gram6_run0 0 0 4 11 (-88116657117212) false).map Grid.toRows)
private def box27061_10_gram6_left : Option (Grid 12) := box27061_10_gram6_leftRows.map Grid.ofRows
private theorem box27061_10_gram6_left_eq : splitChild? row27061Orientation.signs box27061_10_gram6_run0 0 0 4 11 (-88116657117212) false = box27061_10_gram6_left := by decide +kernel

private def box27061_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_10_gram6_run0 0 0 4 11 (-88116657117212) true).map Grid.toRows)
private def box27061_10_gram6_right : Option (Grid 12) := box27061_10_gram6_rightRows.map Grid.ofRows
private theorem box27061_10_gram6_right_eq : splitChild? row27061Orientation.signs box27061_10_gram6_run0 0 0 4 11 (-88116657117212) true = box27061_10_gram6_right := by decide +kernel

private def box27061_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_10_gram6_left.bind (run row27061Orientation.signs 31 0xa287a8b3ba91b89182919261a230213091bab8a9a89792b6a0b4a964a1b3ba533261b0312130321097a8a89732b6a6b496b4a3b4b3a4b394639496b12160))).map Grid.toRows)
private def box27061_10_gram7_run0 : Option (Grid 12) := box27061_10_gram7_run0Rows.map Grid.ofRows
private theorem box27061_10_gram7_run0_eq : (box27061_10_gram6_left.bind (run row27061Orientation.signs 31 0xa287a8b3ba91b89182919261a230213091bab8a9a89792b6a0b4a964a1b3ba533261b0312130321097a8a89732b6a6b496b4a3b4b3a4b394639496b12160)) = box27061_10_gram7_run0 := by decide +kernel

private theorem box27061_10_gram7_run : box27061_10_gram6_left.bind (run row27061Orientation.signs 31 0xa287a8b3ba91b89182919261a230213091bab8a9a89792b6a0b4a964a1b3ba533261b0312130321097a8a89732b6a6b496b4a3b4b3a4b394639496b12160) = box27061_10_gram7_run0 :=
  box27061_10_gram7_run0_eq

def box27061_10_gram7 : Tree 12 := .close 31 0xa287a8b3ba91b89182919261a230213091bab8a9a89792b6a0b4a964a1b3ba533261b0312130321097a8a89732b6a6b496b4a3b4b3a4b394639496b12160
private theorem box27061_10_gram7_checked : box27061_10_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27061_10_gram7_run (by decide +kernel)

private def box27061_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_10_gram6_right.bind (run row27061Orientation.signs 3 0x43b1b341b394))).map Grid.toRows)
private def box27061_10_gram8_run0 : Option (Grid 12) := box27061_10_gram8_run0Rows.map Grid.ofRows
private theorem box27061_10_gram8_run0_eq : (box27061_10_gram6_right.bind (run row27061Orientation.signs 3 0x43b1b341b394)) = box27061_10_gram8_run0 := by decide +kernel

private theorem box27061_10_gram8_run : box27061_10_gram6_right.bind (run row27061Orientation.signs 3 0x43b1b341b394) = box27061_10_gram8_run0 :=
  box27061_10_gram8_run0_eq

def box27061_10_gram8 : Tree 12 := .close 3 0x43b1b341b394
private theorem box27061_10_gram8_checked : box27061_10_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27061_10_gram8_run (by decide +kernel)

def box27061_10_gram6 : Tree 12 := .split 1 0x61a4 4 11 (-88116657117212) box27061_10_gram7 box27061_10_gram8
private theorem box27061_10_gram6_checked : box27061_10_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box27061_10_gram6_run box27061_10_gram6_left_eq box27061_10_gram6_right_eq box27061_10_gram7_checked box27061_10_gram8_checked

private def box27061_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_10_gram5_right.bind (run row27061Orientation.signs 19 0x90a4a964a653536165b1b16565b1b16565b1b16565b13210b1652160a0416031a1b561b5b261))).map Grid.toRows)
private def box27061_10_gram9_run0 : Option (Grid 12) := box27061_10_gram9_run0Rows.map Grid.ofRows
private theorem box27061_10_gram9_run0_eq : (box27061_10_gram5_right.bind (run row27061Orientation.signs 19 0x90a4a964a653536165b1b16565b1b16565b1b16565b13210b1652160a0416031a1b561b5b261)) = box27061_10_gram9_run0 := by decide +kernel

private theorem box27061_10_gram9_run : box27061_10_gram5_right.bind (run row27061Orientation.signs 19 0x90a4a964a653536165b1b16565b1b16565b1b16565b13210b1652160a0416031a1b561b5b261) = box27061_10_gram9_run0 :=
  box27061_10_gram9_run0_eq

private def box27061_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_10_gram9_run0 0 0 4 11 (-88116657117212) false).map Grid.toRows)
private def box27061_10_gram9_left : Option (Grid 12) := box27061_10_gram9_leftRows.map Grid.ofRows
private theorem box27061_10_gram9_left_eq : splitChild? row27061Orientation.signs box27061_10_gram9_run0 0 0 4 11 (-88116657117212) false = box27061_10_gram9_left := by decide +kernel

private def box27061_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_10_gram9_run0 0 0 4 11 (-88116657117212) true).map Grid.toRows)
private def box27061_10_gram9_right : Option (Grid 12) := box27061_10_gram9_rightRows.map Grid.ofRows
private theorem box27061_10_gram9_right_eq : splitChild? row27061Orientation.signs box27061_10_gram9_run0 0 0 4 11 (-88116657117212) true = box27061_10_gram9_right := by decide +kernel

private def box27061_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_10_gram9_left.bind (run row27061Orientation.signs 26 0x32103298219882a7a287a89182919261a2909240914021404230213092b642b632b696b493b4a1b4a0b490b4b3a4b0a4b394b041))).map Grid.toRows)
private def box27061_10_gram10_run0 : Option (Grid 12) := box27061_10_gram10_run0Rows.map Grid.ofRows
private theorem box27061_10_gram10_run0_eq : (box27061_10_gram9_left.bind (run row27061Orientation.signs 26 0x32103298219882a7a287a89182919261a2909240914021404230213092b642b632b696b493b4a1b4a0b490b4b3a4b0a4b394b041)) = box27061_10_gram10_run0 := by decide +kernel

private theorem box27061_10_gram10_run : box27061_10_gram9_left.bind (run row27061Orientation.signs 26 0x32103298219882a7a287a89182919261a2909240914021404230213092b642b632b696b493b4a1b4a0b490b4b3a4b0a4b394b041) = box27061_10_gram10_run0 :=
  box27061_10_gram10_run0_eq

def box27061_10_gram10 : Tree 12 := .close 26 0x32103298219882a7a287a89182919261a2909240914021404230213092b642b632b696b493b4a1b4a0b490b4b3a4b0a4b394b041
private theorem box27061_10_gram10_checked : box27061_10_gram10.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box27061_10_gram10_run (by decide +kernel)

private def box27061_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_10_gram9_right.bind (run row27061Orientation.signs 26 0x321021a9a287a8638691928192618261326186212130321082a7a8913261a290219090a4a194a094a9648163869192b6a6b496b4))).map Grid.toRows)
private def box27061_10_gram11_run0 : Option (Grid 12) := box27061_10_gram11_run0Rows.map Grid.ofRows
private theorem box27061_10_gram11_run0_eq : (box27061_10_gram9_right.bind (run row27061Orientation.signs 26 0x321021a9a287a8638691928192618261326186212130321082a7a8913261a290219090a4a194a094a9648163869192b6a6b496b4)) = box27061_10_gram11_run0 := by decide +kernel

private theorem box27061_10_gram11_run : box27061_10_gram9_right.bind (run row27061Orientation.signs 26 0x321021a9a287a8638691928192618261326186212130321082a7a8913261a290219090a4a194a094a9648163869192b6a6b496b4) = box27061_10_gram11_run0 :=
  box27061_10_gram11_run0_eq

def box27061_10_gram11 : Tree 12 := .close 26 0x321021a9a287a8638691928192618261326186212130321082a7a8913261a290219090a4a194a094a9648163869192b6a6b496b4
private theorem box27061_10_gram11_checked : box27061_10_gram11.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box27061_10_gram11_run (by decide +kernel)

def box27061_10_gram9 : Tree 12 := .split 19 0x90a4a964a653536165b1b16565b1b16565b1b16565b13210b1652160a0416031a1b561b5b261 4 11 (-88116657117212) box27061_10_gram10 box27061_10_gram11
private theorem box27061_10_gram9_checked : box27061_10_gram9.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27061_10_gram9_run box27061_10_gram9_left_eq box27061_10_gram9_right_eq box27061_10_gram10_checked box27061_10_gram11_checked

def box27061_10_gram5 : Tree 12 := .split 1 0xb3a4 1 11 (104140504564718) box27061_10_gram6 box27061_10_gram9
private theorem box27061_10_gram5_checked : box27061_10_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_10_gram5_run box27061_10_gram5_left_eq box27061_10_gram5_right_eq box27061_10_gram6_checked box27061_10_gram9_checked

private def box27061_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_10_gram4_right.bind (run row27061Orientation.signs 2 0x94b696b4))).map Grid.toRows)
private def box27061_10_gram12_run0 : Option (Grid 12) := box27061_10_gram12_run0Rows.map Grid.ofRows
private theorem box27061_10_gram12_run0_eq : (box27061_10_gram4_right.bind (run row27061Orientation.signs 2 0x94b696b4)) = box27061_10_gram12_run0 := by decide +kernel

private theorem box27061_10_gram12_run : box27061_10_gram4_right.bind (run row27061Orientation.signs 2 0x94b696b4) = box27061_10_gram12_run0 :=
  box27061_10_gram12_run0_eq

def box27061_10_gram12 : Tree 12 := .close 2 0x94b696b4
private theorem box27061_10_gram12_checked : box27061_10_gram12.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_10_gram12_run (by decide +kernel)

def box27061_10_gram4 : Tree 12 := .split 1 0xb261 4 11 (-66879677699558) box27061_10_gram5 box27061_10_gram12
private theorem box27061_10_gram4_checked : box27061_10_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_10_gram4_run box27061_10_gram4_left_eq box27061_10_gram4_right_eq box27061_10_gram5_checked box27061_10_gram12_checked

def box27061_10_gram2 : Tree 12 := .split 0 0x0 1 11 (77562242664562) box27061_10_gram3 box27061_10_gram4
private theorem box27061_10_gram2_checked : box27061_10_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_10_gram2_run box27061_10_gram2_left_eq box27061_10_gram2_right_eq box27061_10_gram3_checked box27061_10_gram4_checked

def box27061_10_gram0 : Tree 12 := .split 7 0xb061a041a964a653a04390416031 4 11 (-109353636534866) box27061_10_gram1 box27061_10_gram2
private theorem box27061_10_gram0_checked : box27061_10_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_10_start = true :=
  Tree.checkToFrom_split_eq box27061_10_gram0_run box27061_10_gram0_left_eq box27061_10_gram0_right_eq box27061_10_gram1_checked box27061_10_gram2_checked

def box27061_10 : CoherenceTree 12 := .box box27061_10_gram0

theorem box27061_10_checked : box27061_10.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27061_10_gram0)
    box27061_10_start_eq box27061_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
