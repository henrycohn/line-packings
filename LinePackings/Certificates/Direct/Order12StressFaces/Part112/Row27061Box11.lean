module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27061_11_start : Option (Grid 12) := box27061_11_startRows.map Grid.ofRows
private theorem box27061_11_start_eq : (some (angleStart row27061Pattern row27061Cuts (207851678114774, 208221114021707))) = box27061_11_start := by decide +kernel

private def box27061_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_start.bind (run row27061Orientation.signs 8 0xb061a041a964a653a043904390416031))).map Grid.toRows)
private def box27061_11_gram0_run0 : Option (Grid 12) := box27061_11_gram0_run0Rows.map Grid.ofRows
private theorem box27061_11_gram0_run0_eq : (box27061_11_start.bind (run row27061Orientation.signs 8 0xb061a041a964a653a043904390416031)) = box27061_11_gram0_run0 := by decide +kernel

private theorem box27061_11_gram0_run : box27061_11_start.bind (run row27061Orientation.signs 8 0xb061a041a964a653a043904390416031) = box27061_11_gram0_run0 :=
  box27061_11_gram0_run0_eq

private def box27061_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_11_gram0_run0 0 0 4 11 (-108827653019788) false).map Grid.toRows)
private def box27061_11_gram0_left : Option (Grid 12) := box27061_11_gram0_leftRows.map Grid.ofRows
private theorem box27061_11_gram0_left_eq : splitChild? row27061Orientation.signs box27061_11_gram0_run0 0 0 4 11 (-108827653019788) false = box27061_11_gram0_left := by decide +kernel

private def box27061_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_11_gram0_run0 0 0 4 11 (-108827653019788) true).map Grid.toRows)
private def box27061_11_gram0_right : Option (Grid 12) := box27061_11_gram0_rightRows.map Grid.ofRows
private theorem box27061_11_gram0_right_eq : splitChild? row27061Orientation.signs box27061_11_gram0_run0 0 0 4 11 (-108827653019788) true = box27061_11_gram0_right := by decide +kernel

private def box27061_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64))).map Grid.toRows)
private def box27061_11_gram1_run0 : Option (Grid 12) := box27061_11_gram1_run0Rows.map Grid.ofRows
private theorem box27061_11_gram1_run0_eq : (box27061_11_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64)) = box27061_11_gram1_run0 := by decide +kernel

private theorem box27061_11_gram1_run : box27061_11_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64) = box27061_11_gram1_run0 :=
  box27061_11_gram1_run0_eq

def box27061_11_gram1 : Tree 12 := .close 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64
private theorem box27061_11_gram1_checked : box27061_11_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_11_gram1_run (by decide +kernel)

private theorem box27061_11_gram2_run : box27061_11_gram0_right.bind (run row27061Orientation.signs 0 0x0) = box27061_11_gram0_right :=
  run_from_zero row27061Orientation.signs 0 box27061_11_gram0_right

private def box27061_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_11_gram0_right 0 0 1 11 (77860922979978) false).map Grid.toRows)
private def box27061_11_gram2_left : Option (Grid 12) := box27061_11_gram2_leftRows.map Grid.ofRows
private theorem box27061_11_gram2_left_eq : splitChild? row27061Orientation.signs box27061_11_gram0_right 0 0 1 11 (77860922979978) false = box27061_11_gram2_left := by decide +kernel

private def box27061_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_11_gram0_right 0 0 1 11 (77860922979978) true).map Grid.toRows)
private def box27061_11_gram2_right : Option (Grid 12) := box27061_11_gram2_rightRows.map Grid.ofRows
private theorem box27061_11_gram2_right_eq : splitChild? row27061Orientation.signs box27061_11_gram0_right 0 0 1 11 (77860922979978) true = box27061_11_gram2_right := by decide +kernel

private def box27061_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1))).map Grid.toRows)
private def box27061_11_gram3_run0 : Option (Grid 12) := box27061_11_gram3_run0Rows.map Grid.ofRows
private theorem box27061_11_gram3_run0_eq : (box27061_11_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1)) = box27061_11_gram3_run0 := by decide +kernel

private theorem box27061_11_gram3_run : box27061_11_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1) = box27061_11_gram3_run0 :=
  box27061_11_gram3_run0_eq

def box27061_11_gram3 : Tree 12 := .close 2 0xb96496b1
private theorem box27061_11_gram3_checked : box27061_11_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_11_gram3_run (by decide +kernel)

private def box27061_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_gram2_right.bind (run row27061Orientation.signs 1 0xb261))).map Grid.toRows)
private def box27061_11_gram4_run0 : Option (Grid 12) := box27061_11_gram4_run0Rows.map Grid.ofRows
private theorem box27061_11_gram4_run0_eq : (box27061_11_gram2_right.bind (run row27061Orientation.signs 1 0xb261)) = box27061_11_gram4_run0 := by decide +kernel

private theorem box27061_11_gram4_run : box27061_11_gram2_right.bind (run row27061Orientation.signs 1 0xb261) = box27061_11_gram4_run0 :=
  box27061_11_gram4_run0_eq

private def box27061_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_11_gram4_run0 0 0 4 11 (-67161811712443) false).map Grid.toRows)
private def box27061_11_gram4_left : Option (Grid 12) := box27061_11_gram4_leftRows.map Grid.ofRows
private theorem box27061_11_gram4_left_eq : splitChild? row27061Orientation.signs box27061_11_gram4_run0 0 0 4 11 (-67161811712443) false = box27061_11_gram4_left := by decide +kernel

private def box27061_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_11_gram4_run0 0 0 4 11 (-67161811712443) true).map Grid.toRows)
private def box27061_11_gram4_right : Option (Grid 12) := box27061_11_gram4_rightRows.map Grid.ofRows
private theorem box27061_11_gram4_right_eq : splitChild? row27061Orientation.signs box27061_11_gram4_run0 0 0 4 11 (-67161811712443) true = box27061_11_gram4_right := by decide +kernel

private def box27061_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_gram4_left.bind (run row27061Orientation.signs 2 0xb3a4b394))).map Grid.toRows)
private def box27061_11_gram5_run0 : Option (Grid 12) := box27061_11_gram5_run0Rows.map Grid.ofRows
private theorem box27061_11_gram5_run0_eq : (box27061_11_gram4_left.bind (run row27061Orientation.signs 2 0xb3a4b394)) = box27061_11_gram5_run0 := by decide +kernel

private theorem box27061_11_gram5_run : box27061_11_gram4_left.bind (run row27061Orientation.signs 2 0xb3a4b394) = box27061_11_gram5_run0 :=
  box27061_11_gram5_run0_eq

private def box27061_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_11_gram5_run0 0 0 1 11 (104043399267418) false).map Grid.toRows)
private def box27061_11_gram5_left : Option (Grid 12) := box27061_11_gram5_leftRows.map Grid.ofRows
private theorem box27061_11_gram5_left_eq : splitChild? row27061Orientation.signs box27061_11_gram5_run0 0 0 1 11 (104043399267418) false = box27061_11_gram5_left := by decide +kernel

private def box27061_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_11_gram5_run0 0 0 1 11 (104043399267418) true).map Grid.toRows)
private def box27061_11_gram5_right : Option (Grid 12) := box27061_11_gram5_rightRows.map Grid.ofRows
private theorem box27061_11_gram5_right_eq : splitChild? row27061Orientation.signs box27061_11_gram5_run0 0 0 1 11 (104043399267418) true = box27061_11_gram5_right := by decide +kernel

private def box27061_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_gram5_left.bind (run row27061Orientation.signs 8 0x61a490a4a964a6536031639496b161a4))).map Grid.toRows)
private def box27061_11_gram6_run0 : Option (Grid 12) := box27061_11_gram6_run0Rows.map Grid.ofRows
private theorem box27061_11_gram6_run0_eq : (box27061_11_gram5_left.bind (run row27061Orientation.signs 8 0x61a490a4a964a6536031639496b161a4)) = box27061_11_gram6_run0 := by decide +kernel

private theorem box27061_11_gram6_run : box27061_11_gram5_left.bind (run row27061Orientation.signs 8 0x61a490a4a964a6536031639496b161a4) = box27061_11_gram6_run0 :=
  box27061_11_gram6_run0_eq

private def box27061_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_11_gram6_run0 0 0 4 11 (-87994732366116) false).map Grid.toRows)
private def box27061_11_gram6_left : Option (Grid 12) := box27061_11_gram6_leftRows.map Grid.ofRows
private theorem box27061_11_gram6_left_eq : splitChild? row27061Orientation.signs box27061_11_gram6_run0 0 0 4 11 (-87994732366116) false = box27061_11_gram6_left := by decide +kernel

private def box27061_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_11_gram6_run0 0 0 4 11 (-87994732366116) true).map Grid.toRows)
private def box27061_11_gram6_right : Option (Grid 12) := box27061_11_gram6_rightRows.map Grid.ofRows
private theorem box27061_11_gram6_right_eq : splitChild? row27061Orientation.signs box27061_11_gram6_run0 0 0 4 11 (-87994732366116) true = box27061_11_gram6_right := by decide +kernel

private def box27061_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_gram6_left.bind (run row27061Orientation.signs 32 0x3210219882a7a28792b632b691a46394a863b2638163a9b196b186918291b26192618621a290924042302130b210321091ba82a7a0b461a4a6946394b094a964a1b3a863ba538691829192613261a29091402130321092b632b6a6b496b4a3b4a0b490b4b3a4b0a4b3946394b094a96496b12160))).map Grid.toRows)
private def box27061_11_gram7_run0 : Option (Grid 12) := box27061_11_gram7_run0Rows.map Grid.ofRows
private theorem box27061_11_gram7_run0_eq : (box27061_11_gram6_left.bind (run row27061Orientation.signs 32 0x3210219882a7a28792b632b691a46394a863b2638163a9b196b186918291b26192618621a290924042302130b210321091ba82a7a0b461a4a6946394b094a964a1b3a863ba538691829192613261a29091402130321092b632b6a6b496b4a3b4a0b490b4b3a4b0a4b3946394b094a96496b12160)) = box27061_11_gram7_run0 := by decide +kernel

private def box27061_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_gram7_run0.bind (run row27061Orientation.signs 26 0x3210219882a7a28792b632b691a46394a863b2638163a9b196b186918291b26192618621a290924042302130b210321091ba82a7))).map Grid.toRows)
private def box27061_11_gram7_run32 : Option (Grid 12) := box27061_11_gram7_run32Rows.map Grid.ofRows
private theorem box27061_11_gram7_run32_eq : (box27061_11_gram7_run0.bind (run row27061Orientation.signs 26 0x3210219882a7a28792b632b691a46394a863b2638163a9b196b186918291b26192618621a290924042302130b210321091ba82a7)) = box27061_11_gram7_run32 := by decide +kernel

private theorem box27061_11_gram7_run : box27061_11_gram6_left.bind (run row27061Orientation.signs 58 0x3210219882a7a28792b632b691a46394a863b2638163a9b196b186918291b26192618621a290924042302130b210321091ba82a7a0b461a4a6946394b094a964a1b3a863ba538691829192613261a29091402130321092b632b6a6b496b4a3b4a0b490b4b3a4b0a4b3946394b094a96496b12160) = box27061_11_gram7_run32 :=
  run_from_eq row27061Orientation.signs 32 26 0x3210219882a7a28792b632b691a46394a863b2638163a9b196b186918291b26192618621a290924042302130b210321091ba82a7a0b461a4a6946394b094a964a1b3a863ba538691829192613261a29091402130321092b632b6a6b496b4a3b4a0b490b4b3a4b0a4b3946394b094a96496b12160 box27061_11_gram7_run0_eq (box27061_11_gram7_run32_eq)

def box27061_11_gram7 : Tree 12 := .close 58 0x3210219882a7a28792b632b691a46394a863b2638163a9b196b186918291b26192618621a290924042302130b210321091ba82a7a0b461a4a6946394b094a964a1b3a863ba538691829192613261a29091402130321092b632b6a6b496b4a3b4a0b490b4b3a4b0a4b3946394b094a96496b12160
private theorem box27061_11_gram7_checked : box27061_11_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27061_11_gram7_run (by decide +kernel)

private def box27061_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_gram6_right.bind (run row27061Orientation.signs 10 0xb09490b1b041b431914090b4b394b143b043b341))).map Grid.toRows)
private def box27061_11_gram8_run0 : Option (Grid 12) := box27061_11_gram8_run0Rows.map Grid.ofRows
private theorem box27061_11_gram8_run0_eq : (box27061_11_gram6_right.bind (run row27061Orientation.signs 10 0xb09490b1b041b431914090b4b394b143b043b341)) = box27061_11_gram8_run0 := by decide +kernel

private theorem box27061_11_gram8_run : box27061_11_gram6_right.bind (run row27061Orientation.signs 10 0xb09490b1b041b431914090b4b394b143b043b341) = box27061_11_gram8_run0 :=
  box27061_11_gram8_run0_eq

def box27061_11_gram8 : Tree 12 := .close 10 0xb09490b1b041b431914090b4b394b143b043b341
private theorem box27061_11_gram8_checked : box27061_11_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27061_11_gram8_run (by decide +kernel)

def box27061_11_gram6 : Tree 12 := .split 8 0x61a490a4a964a6536031639496b161a4 4 11 (-87994732366116) box27061_11_gram7 box27061_11_gram8
private theorem box27061_11_gram6_checked : box27061_11_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box27061_11_gram6_run box27061_11_gram6_left_eq box27061_11_gram6_right_eq box27061_11_gram7_checked box27061_11_gram8_checked

private def box27061_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_gram5_right.bind (run row27061Orientation.signs 20 0x90a4a964a653536165b1b16565b1b16565b13210b16565b12160b165a041603132b6a1b561b5b261))).map Grid.toRows)
private def box27061_11_gram9_run0 : Option (Grid 12) := box27061_11_gram9_run0Rows.map Grid.ofRows
private theorem box27061_11_gram9_run0_eq : (box27061_11_gram5_right.bind (run row27061Orientation.signs 20 0x90a4a964a653536165b1b16565b1b16565b13210b16565b12160b165a041603132b6a1b561b5b261)) = box27061_11_gram9_run0 := by decide +kernel

private theorem box27061_11_gram9_run : box27061_11_gram5_right.bind (run row27061Orientation.signs 20 0x90a4a964a653536165b1b16565b1b16565b13210b16565b12160b165a041603132b6a1b561b5b261) = box27061_11_gram9_run0 :=
  box27061_11_gram9_run0_eq

private def box27061_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_11_gram9_run0 0 0 4 11 (-87994732366116) false).map Grid.toRows)
private def box27061_11_gram9_left : Option (Grid 12) := box27061_11_gram9_leftRows.map Grid.ofRows
private theorem box27061_11_gram9_left_eq : splitChild? row27061Orientation.signs box27061_11_gram9_run0 0 0 4 11 (-87994732366116) false = box27061_11_gram9_left := by decide +kernel

private def box27061_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_11_gram9_run0 0 0 4 11 (-87994732366116) true).map Grid.toRows)
private def box27061_11_gram9_right : Option (Grid 12) := box27061_11_gram9_rightRows.map Grid.ofRows
private theorem box27061_11_gram9_right_eq : splitChild? row27061Orientation.signs box27061_11_gram9_run0 0 0 4 11 (-87994732366116) true = box27061_11_gram9_right := by decide +kernel

private def box27061_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_gram9_left.bind (run row27061Orientation.signs 30 0x982192a0a290924021404230321082a7a287a0b4b094a964a89182919261a2409140a2304230213092b642b632b696b4a1b4a0b490b4b3a4b0a4b041))).map Grid.toRows)
private def box27061_11_gram10_run0 : Option (Grid 12) := box27061_11_gram10_run0Rows.map Grid.ofRows
private theorem box27061_11_gram10_run0_eq : (box27061_11_gram9_left.bind (run row27061Orientation.signs 30 0x982192a0a290924021404230321082a7a287a0b4b094a964a89182919261a2409140a2304230213092b642b632b696b4a1b4a0b490b4b3a4b0a4b041)) = box27061_11_gram10_run0 := by decide +kernel

private theorem box27061_11_gram10_run : box27061_11_gram9_left.bind (run row27061Orientation.signs 30 0x982192a0a290924021404230321082a7a287a0b4b094a964a89182919261a2409140a2304230213092b642b632b696b4a1b4a0b490b4b3a4b0a4b041) = box27061_11_gram10_run0 :=
  box27061_11_gram10_run0_eq

def box27061_11_gram10 : Tree 12 := .close 30 0x982192a0a290924021404230321082a7a287a0b4b094a964a89182919261a2409140a2304230213092b642b632b696b4a1b4a0b490b4b3a4b0a4b041
private theorem box27061_11_gram10_checked : box27061_11_gram10.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box27061_11_gram10_run (by decide +kernel)

private def box27061_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_gram9_right.bind (run row27061Orientation.signs 30 0x20a9a287a863a0928691a29192819261826186212130321082a7a287a89182613261a290213090a4a194a094a964816386913261219092b6a6b496b4))).map Grid.toRows)
private def box27061_11_gram11_run0 : Option (Grid 12) := box27061_11_gram11_run0Rows.map Grid.ofRows
private theorem box27061_11_gram11_run0_eq : (box27061_11_gram9_right.bind (run row27061Orientation.signs 30 0x20a9a287a863a0928691a29192819261826186212130321082a7a287a89182613261a290213090a4a194a094a964816386913261219092b6a6b496b4)) = box27061_11_gram11_run0 := by decide +kernel

private theorem box27061_11_gram11_run : box27061_11_gram9_right.bind (run row27061Orientation.signs 30 0x20a9a287a863a0928691a29192819261826186212130321082a7a287a89182613261a290213090a4a194a094a964816386913261219092b6a6b496b4) = box27061_11_gram11_run0 :=
  box27061_11_gram11_run0_eq

def box27061_11_gram11 : Tree 12 := .close 30 0x20a9a287a863a0928691a29192819261826186212130321082a7a287a89182613261a290213090a4a194a094a964816386913261219092b6a6b496b4
private theorem box27061_11_gram11_checked : box27061_11_gram11.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box27061_11_gram11_run (by decide +kernel)

def box27061_11_gram9 : Tree 12 := .split 20 0x90a4a964a653536165b1b16565b1b16565b13210b16565b12160b165a041603132b6a1b561b5b261 4 11 (-87994732366116) box27061_11_gram10 box27061_11_gram11
private theorem box27061_11_gram9_checked : box27061_11_gram9.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27061_11_gram9_run box27061_11_gram9_left_eq box27061_11_gram9_right_eq box27061_11_gram10_checked box27061_11_gram11_checked

def box27061_11_gram5 : Tree 12 := .split 2 0xb3a4b394 1 11 (104043399267418) box27061_11_gram6 box27061_11_gram9
private theorem box27061_11_gram5_checked : box27061_11_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_11_gram5_run box27061_11_gram5_left_eq box27061_11_gram5_right_eq box27061_11_gram6_checked box27061_11_gram9_checked

private def box27061_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_11_gram4_right.bind (run row27061Orientation.signs 2 0x94b696b4))).map Grid.toRows)
private def box27061_11_gram12_run0 : Option (Grid 12) := box27061_11_gram12_run0Rows.map Grid.ofRows
private theorem box27061_11_gram12_run0_eq : (box27061_11_gram4_right.bind (run row27061Orientation.signs 2 0x94b696b4)) = box27061_11_gram12_run0 := by decide +kernel

private theorem box27061_11_gram12_run : box27061_11_gram4_right.bind (run row27061Orientation.signs 2 0x94b696b4) = box27061_11_gram12_run0 :=
  box27061_11_gram12_run0_eq

def box27061_11_gram12 : Tree 12 := .close 2 0x94b696b4
private theorem box27061_11_gram12_checked : box27061_11_gram12.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_11_gram12_run (by decide +kernel)

def box27061_11_gram4 : Tree 12 := .split 1 0xb261 4 11 (-67161811712443) box27061_11_gram5 box27061_11_gram12
private theorem box27061_11_gram4_checked : box27061_11_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_11_gram4_run box27061_11_gram4_left_eq box27061_11_gram4_right_eq box27061_11_gram5_checked box27061_11_gram12_checked

def box27061_11_gram2 : Tree 12 := .split 0 0x0 1 11 (77860922979978) box27061_11_gram3 box27061_11_gram4
private theorem box27061_11_gram2_checked : box27061_11_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_11_gram2_run box27061_11_gram2_left_eq box27061_11_gram2_right_eq box27061_11_gram3_checked box27061_11_gram4_checked

def box27061_11_gram0 : Tree 12 := .split 8 0xb061a041a964a653a043904390416031 4 11 (-108827653019788) box27061_11_gram1 box27061_11_gram2
private theorem box27061_11_gram0_checked : box27061_11_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_11_start = true :=
  Tree.checkToFrom_split_eq box27061_11_gram0_run box27061_11_gram0_left_eq box27061_11_gram0_right_eq box27061_11_gram1_checked box27061_11_gram2_checked

def box27061_11 : CoherenceTree 12 := .box box27061_11_gram0

theorem box27061_11_checked : box27061_11.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27061_11_gram0)
    box27061_11_start_eq box27061_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
