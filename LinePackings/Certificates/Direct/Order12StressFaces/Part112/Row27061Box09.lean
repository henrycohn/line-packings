module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27061_9_start : Option (Grid 12) := box27061_9_startRows.map Grid.ofRows
private theorem box27061_9_start_eq : (some (angleStart row27061Pattern row27061Cuts (207112806300908, 207482242207841))) = box27061_9_start := by decide +kernel

private def box27061_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_start.bind (run row27061Orientation.signs 10 0xb061a0416031924061a4a964a653a04390439041))).map Grid.toRows)
private def box27061_9_gram0_run0 : Option (Grid 12) := box27061_9_gram0_run0Rows.map Grid.ofRows
private theorem box27061_9_gram0_run0_eq : (box27061_9_start.bind (run row27061Orientation.signs 10 0xb061a0416031924061a4a964a653a04390439041)) = box27061_9_gram0_run0 := by decide +kernel

private theorem box27061_9_gram0_run : box27061_9_start.bind (run row27061Orientation.signs 10 0xb061a0416031924061a4a964a653a04390439041) = box27061_9_gram0_run0 :=
  box27061_9_gram0_run0_eq

private def box27061_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_9_gram0_run0 0 0 4 11 (-109888285113159) false).map Grid.toRows)
private def box27061_9_gram0_left : Option (Grid 12) := box27061_9_gram0_leftRows.map Grid.ofRows
private theorem box27061_9_gram0_left_eq : splitChild? row27061Orientation.signs box27061_9_gram0_run0 0 0 4 11 (-109888285113159) false = box27061_9_gram0_left := by decide +kernel

private def box27061_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_9_gram0_run0 0 0 4 11 (-109888285113159) true).map Grid.toRows)
private def box27061_9_gram0_right : Option (Grid 12) := box27061_9_gram0_rightRows.map Grid.ofRows
private theorem box27061_9_gram0_right_eq : splitChild? row27061Orientation.signs box27061_9_gram0_run0 0 0 4 11 (-109888285113159) true = box27061_9_gram0_right := by decide +kernel

private def box27061_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64))).map Grid.toRows)
private def box27061_9_gram1_run0 : Option (Grid 12) := box27061_9_gram1_run0Rows.map Grid.ofRows
private theorem box27061_9_gram1_run0_eq : (box27061_9_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64)) = box27061_9_gram1_run0 := by decide +kernel

private theorem box27061_9_gram1_run : box27061_9_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64) = box27061_9_gram1_run0 :=
  box27061_9_gram1_run0_eq

def box27061_9_gram1 : Tree 12 := .close 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64
private theorem box27061_9_gram1_checked : box27061_9_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_9_gram1_run (by decide +kernel)

private theorem box27061_9_gram2_run : box27061_9_gram0_right.bind (run row27061Orientation.signs 0 0x0) = box27061_9_gram0_right :=
  run_from_zero row27061Orientation.signs 0 box27061_9_gram0_right

private def box27061_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_9_gram0_right 0 0 1 11 (77257363472760) false).map Grid.toRows)
private def box27061_9_gram2_left : Option (Grid 12) := box27061_9_gram2_leftRows.map Grid.ofRows
private theorem box27061_9_gram2_left_eq : splitChild? row27061Orientation.signs box27061_9_gram0_right 0 0 1 11 (77257363472760) false = box27061_9_gram2_left := by decide +kernel

private def box27061_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_9_gram0_right 0 0 1 11 (77257363472760) true).map Grid.toRows)
private def box27061_9_gram2_right : Option (Grid 12) := box27061_9_gram2_rightRows.map Grid.ofRows
private theorem box27061_9_gram2_right_eq : splitChild? row27061Orientation.signs box27061_9_gram0_right 0 0 1 11 (77257363472760) true = box27061_9_gram2_right := by decide +kernel

private def box27061_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1))).map Grid.toRows)
private def box27061_9_gram3_run0 : Option (Grid 12) := box27061_9_gram3_run0Rows.map Grid.ofRows
private theorem box27061_9_gram3_run0_eq : (box27061_9_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1)) = box27061_9_gram3_run0 := by decide +kernel

private theorem box27061_9_gram3_run : box27061_9_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1) = box27061_9_gram3_run0 :=
  box27061_9_gram3_run0_eq

def box27061_9_gram3 : Tree 12 := .close 2 0xb96496b1
private theorem box27061_9_gram3_checked : box27061_9_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_9_gram3_run (by decide +kernel)

private def box27061_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram2_right.bind (run row27061Orientation.signs 1 0xb261))).map Grid.toRows)
private def box27061_9_gram4_run0 : Option (Grid 12) := box27061_9_gram4_run0Rows.map Grid.ofRows
private theorem box27061_9_gram4_run0_eq : (box27061_9_gram2_right.bind (run row27061Orientation.signs 1 0xb261)) = box27061_9_gram4_run0 := by decide +kernel

private theorem box27061_9_gram4_run : box27061_9_gram2_right.bind (run row27061Orientation.signs 1 0xb261) = box27061_9_gram4_run0 :=
  box27061_9_gram4_run0_eq

private def box27061_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_9_gram4_run0 0 0 4 11 (-66602845987537) false).map Grid.toRows)
private def box27061_9_gram4_left : Option (Grid 12) := box27061_9_gram4_leftRows.map Grid.ofRows
private theorem box27061_9_gram4_left_eq : splitChild? row27061Orientation.signs box27061_9_gram4_run0 0 0 4 11 (-66602845987537) false = box27061_9_gram4_left := by decide +kernel

private def box27061_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_9_gram4_run0 0 0 4 11 (-66602845987537) true).map Grid.toRows)
private def box27061_9_gram4_right : Option (Grid 12) := box27061_9_gram4_rightRows.map Grid.ofRows
private theorem box27061_9_gram4_right_eq : splitChild? row27061Orientation.signs box27061_9_gram4_run0 0 0 4 11 (-66602845987537) true = box27061_9_gram4_right := by decide +kernel

private def box27061_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram4_left.bind (run row27061Orientation.signs 2 0x96b4b3a4))).map Grid.toRows)
private def box27061_9_gram5_run0 : Option (Grid 12) := box27061_9_gram5_run0Rows.map Grid.ofRows
private theorem box27061_9_gram5_run0_eq : (box27061_9_gram4_left.bind (run row27061Orientation.signs 2 0x96b4b3a4)) = box27061_9_gram5_run0 := by decide +kernel

private theorem box27061_9_gram5_run : box27061_9_gram4_left.bind (run row27061Orientation.signs 2 0x96b4b3a4) = box27061_9_gram5_run0 :=
  box27061_9_gram5_run0_eq

private def box27061_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_9_gram5_run0 0 0 1 11 (104095794048338) false).map Grid.toRows)
private def box27061_9_gram5_left : Option (Grid 12) := box27061_9_gram5_leftRows.map Grid.ofRows
private theorem box27061_9_gram5_left_eq : splitChild? row27061Orientation.signs box27061_9_gram5_run0 0 0 1 11 (104095794048338) false = box27061_9_gram5_left := by decide +kernel

private def box27061_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_9_gram5_run0 0 0 1 11 (104095794048338) true).map Grid.toRows)
private def box27061_9_gram5_right : Option (Grid 12) := box27061_9_gram5_rightRows.map Grid.ofRows
private theorem box27061_9_gram5_right_eq : splitChild? row27061Orientation.signs box27061_9_gram5_run0 0 0 1 11 (104095794048338) true = box27061_9_gram5_right := by decide +kernel

private def box27061_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram5_left.bind (run row27061Orientation.signs 32 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a8918691928192618261a290219082a7928192618261a290219082a761a490a4a194a094a964a653a891928192618261a290219082a792b690a46394a194a094a96496b1a89186919281a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89192816031a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89182916031a290216061a490a4a194a094a964a65392b6639496b1))).map Grid.toRows)
private def box27061_9_gram6_run0 : Option (Grid 12) := box27061_9_gram6_run0Rows.map Grid.ofRows
private theorem box27061_9_gram6_run0_eq : (box27061_9_gram5_left.bind (run row27061Orientation.signs 32 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a8918691928192618261a290219082a7928192618261a290219082a761a490a4a194a094a964a653a891928192618261a290219082a792b690a46394a194a094a96496b1a89186919281a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89192816031a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89182916031a290216061a490a4a194a094a964a65392b6639496b1)) = box27061_9_gram6_run0 := by decide +kernel

private def box27061_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram6_run0.bind (run row27061Orientation.signs 32 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a8918691928192618261a290219082a7928192618261a290219082a761a490a4a194a094a964a653a891928192618261a290219082a792b690a46394a194a094a96496b1a89186919281a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89192816031a290216082a761a490a4))).map Grid.toRows)
private def box27061_9_gram6_run32 : Option (Grid 12) := box27061_9_gram6_run32Rows.map Grid.ofRows
private theorem box27061_9_gram6_run32_eq : (box27061_9_gram6_run0.bind (run row27061Orientation.signs 32 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a8918691928192618261a290219082a7928192618261a290219082a761a490a4a194a094a964a653a891928192618261a290219082a792b690a46394a194a094a96496b1a89186919281a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89192816031a290216082a761a490a4)) = box27061_9_gram6_run32 := by decide +kernel

private def box27061_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram6_run32.bind (run row27061Orientation.signs 32 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a8918691928192618261a290219082a7928192618261a290219082a761a490a4a194a094a964a653a891928192618261a290219082a792b690a46394a194a094a96496b1a8918691))).map Grid.toRows)
private def box27061_9_gram6_run64 : Option (Grid 12) := box27061_9_gram6_run64Rows.map Grid.ofRows
private theorem box27061_9_gram6_run64_eq : (box27061_9_gram6_run32.bind (run row27061Orientation.signs 32 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a8918691928192618261a290219082a7928192618261a290219082a761a490a4a194a094a964a653a891928192618261a290219082a792b690a46394a194a094a96496b1a8918691)) = box27061_9_gram6_run64 := by decide +kernel

private def box27061_9_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram6_run64.bind (run row27061Orientation.signs 28 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a891869192819261))).map Grid.toRows)
private def box27061_9_gram6_run96 : Option (Grid 12) := box27061_9_gram6_run96Rows.map Grid.ofRows
private theorem box27061_9_gram6_run96_eq : (box27061_9_gram6_run64.bind (run row27061Orientation.signs 28 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a891869192819261)) = box27061_9_gram6_run96 := by decide +kernel

private theorem box27061_9_gram6_run : box27061_9_gram5_left.bind (run row27061Orientation.signs 124 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a8918691928192618261a290219082a7928192618261a290219082a761a490a4a194a094a964a653a891928192618261a290219082a792b690a46394a194a094a96496b1a89186919281a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89192816031a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89182916031a290216061a490a4a194a094a964a65392b6639496b1) = box27061_9_gram6_run96 :=
  run_from_eq row27061Orientation.signs 32 92 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a8918691928192618261a290219082a7928192618261a290219082a761a490a4a194a094a964a653a891928192618261a290219082a792b690a46394a194a094a96496b1a89186919281a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89192816031a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89182916031a290216061a490a4a194a094a964a65392b6639496b1 box27061_9_gram6_run0_eq (run_from_eq row27061Orientation.signs 32 60 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a8918691928192618261a290219082a7928192618261a290219082a761a490a4a194a094a964a653a891928192618261a290219082a792b690a46394a194a094a96496b1a89186919281a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89192816031a290216082a761a490a4 box27061_9_gram6_run32_eq (run_from_eq row27061Orientation.signs 32 28 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a8918691928192618261a290219082a7928192618261a290219082a761a490a4a194a094a964a653a891928192618261a290219082a792b690a46394a194a094a96496b1a8918691 box27061_9_gram6_run64_eq (box27061_9_gram6_run96_eq)))

private def box27061_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_9_gram6_run96 0 0 4 11 (-88245565550348) false).map Grid.toRows)
private def box27061_9_gram6_left : Option (Grid 12) := box27061_9_gram6_leftRows.map Grid.ofRows
private theorem box27061_9_gram6_left_eq : splitChild? row27061Orientation.signs box27061_9_gram6_run96 0 0 4 11 (-88245565550348) false = box27061_9_gram6_left := by decide +kernel

private def box27061_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_9_gram6_run96 0 0 4 11 (-88245565550348) true).map Grid.toRows)
private def box27061_9_gram6_right : Option (Grid 12) := box27061_9_gram6_rightRows.map Grid.ofRows
private theorem box27061_9_gram6_right_eq : splitChild? row27061Orientation.signs box27061_9_gram6_run96 0 0 4 11 (-88245565550348) true = box27061_9_gram6_right := by decide +kernel

private def box27061_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram6_left.bind (run row27061Orientation.signs 32 0xa983a87282919261a29091402130321082a7a28792b632b696b4a3b493b4a0b490b4b3a4b0a4b394b094a86381638691b2919281b261926182618621a2902190))).map Grid.toRows)
private def box27061_9_gram7_run0 : Option (Grid 12) := box27061_9_gram7_run0Rows.map Grid.ofRows
private theorem box27061_9_gram7_run0_eq : (box27061_9_gram6_left.bind (run row27061Orientation.signs 32 0xa983a87282919261a29091402130321082a7a28792b632b696b4a3b493b4a0b490b4b3a4b0a4b394b094a86381638691b2919281b261926182618621a2902190)) = box27061_9_gram7_run0 := by decide +kernel

private theorem box27061_9_gram7_run : box27061_9_gram6_left.bind (run row27061Orientation.signs 32 0xa983a87282919261a29091402130321082a7a28792b632b696b4a3b493b4a0b490b4b3a4b0a4b394b094a86381638691b2919281b261926182618621a2902190) = box27061_9_gram7_run0 :=
  box27061_9_gram7_run0_eq

def box27061_9_gram7 : Tree 12 := .close 32 0xa983a87282919261a29091402130321082a7a28792b632b696b4a3b493b4a0b490b4b3a4b0a4b394b094a86381638691b2919281b261926182618621a2902190
private theorem box27061_9_gram7_checked : box27061_9_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27061_9_gram7_run (by decide +kernel)

private def box27061_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram6_right.bind (run row27061Orientation.signs 5 0x43b993b696b4b364b341))).map Grid.toRows)
private def box27061_9_gram8_run0 : Option (Grid 12) := box27061_9_gram8_run0Rows.map Grid.ofRows
private theorem box27061_9_gram8_run0_eq : (box27061_9_gram6_right.bind (run row27061Orientation.signs 5 0x43b993b696b4b364b341)) = box27061_9_gram8_run0 := by decide +kernel

private theorem box27061_9_gram8_run : box27061_9_gram6_right.bind (run row27061Orientation.signs 5 0x43b993b696b4b364b341) = box27061_9_gram8_run0 :=
  box27061_9_gram8_run0_eq

def box27061_9_gram8 : Tree 12 := .close 5 0x43b993b696b4b364b341
private theorem box27061_9_gram8_checked : box27061_9_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27061_9_gram8_run (by decide +kernel)

def box27061_9_gram6 : Tree 12 := .split 124 0x82a78163a653a89186919281926182618621a290219082a790a46394a194a094a96496b1928192618261a290219082a7a8918691928192618261a290219082a7928192618261a290219082a761a490a4a194a094a964a653a891928192618261a290219082a792b690a46394a194a094a96496b1a89186919281a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89192816031a290216082a761a490a4a194a094a964a653a891829192816031a290216082a792b690a46394a194a094a96496b1a89182916031a290216061a490a4a194a094a964a65392b6639496b1 4 11 (-88245565550348) box27061_9_gram7 box27061_9_gram8
private theorem box27061_9_gram6_checked : box27061_9_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box27061_9_gram6_run box27061_9_gram6_left_eq box27061_9_gram6_right_eq box27061_9_gram7_checked box27061_9_gram8_checked

private def box27061_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram5_right.bind (run row27061Orientation.signs 6 0x32102160a041a1b561b5b261))).map Grid.toRows)
private def box27061_9_gram9_run0 : Option (Grid 12) := box27061_9_gram9_run0Rows.map Grid.ofRows
private theorem box27061_9_gram9_run0_eq : (box27061_9_gram5_right.bind (run row27061Orientation.signs 6 0x32102160a041a1b561b5b261)) = box27061_9_gram9_run0 := by decide +kernel

private theorem box27061_9_gram9_run : box27061_9_gram5_right.bind (run row27061Orientation.signs 6 0x32102160a041a1b561b5b261) = box27061_9_gram9_run0 :=
  box27061_9_gram9_run0_eq

private def box27061_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_9_gram9_run0 0 0 4 11 (-88245565550348) false).map Grid.toRows)
private def box27061_9_gram9_left : Option (Grid 12) := box27061_9_gram9_leftRows.map Grid.ofRows
private theorem box27061_9_gram9_left_eq : splitChild? row27061Orientation.signs box27061_9_gram9_run0 0 0 4 11 (-88245565550348) false = box27061_9_gram9_left := by decide +kernel

private def box27061_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_9_gram9_run0 0 0 4 11 (-88245565550348) true).map Grid.toRows)
private def box27061_9_gram9_right : Option (Grid 12) := box27061_9_gram9_rightRows.map Grid.ofRows
private theorem box27061_9_gram9_right_eq : splitChild? row27061Orientation.signs box27061_9_gram9_run0 0 0 4 11 (-88245565550348) true = box27061_9_gram9_right := by decide +kernel

private def box27061_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram9_left.bind (run row27061Orientation.signs 23 0x219882a7a287a89182919261a2909240914021404230213092b642b632b696b4a1b4a0b490b4b3a4b0a4b394b041))).map Grid.toRows)
private def box27061_9_gram10_run0 : Option (Grid 12) := box27061_9_gram10_run0Rows.map Grid.ofRows
private theorem box27061_9_gram10_run0_eq : (box27061_9_gram9_left.bind (run row27061Orientation.signs 23 0x219882a7a287a89182919261a2909240914021404230213092b642b632b696b4a1b4a0b490b4b3a4b0a4b394b041)) = box27061_9_gram10_run0 := by decide +kernel

private theorem box27061_9_gram10_run : box27061_9_gram9_left.bind (run row27061Orientation.signs 23 0x219882a7a287a89182919261a2909240914021404230213092b642b632b696b4a1b4a0b490b4b3a4b0a4b394b041) = box27061_9_gram10_run0 :=
  box27061_9_gram10_run0_eq

def box27061_9_gram10 : Tree 12 := .close 23 0x219882a7a287a89182919261a2909240914021404230213092b642b632b696b4a1b4a0b490b4b3a4b0a4b394b041
private theorem box27061_9_gram10_checked : box27061_9_gram10.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box27061_9_gram10_run (by decide +kernel)

private def box27061_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram9_right.bind (run row27061Orientation.signs 28 0x20a9a287a863a092869192819261826186212130321082a7a2878163a891869182613261a290219090a4a094a9648163869192b6a6b496b4))).map Grid.toRows)
private def box27061_9_gram11_run0 : Option (Grid 12) := box27061_9_gram11_run0Rows.map Grid.ofRows
private theorem box27061_9_gram11_run0_eq : (box27061_9_gram9_right.bind (run row27061Orientation.signs 28 0x20a9a287a863a092869192819261826186212130321082a7a2878163a891869182613261a290219090a4a094a9648163869192b6a6b496b4)) = box27061_9_gram11_run0 := by decide +kernel

private theorem box27061_9_gram11_run : box27061_9_gram9_right.bind (run row27061Orientation.signs 28 0x20a9a287a863a092869192819261826186212130321082a7a2878163a891869182613261a290219090a4a094a9648163869192b6a6b496b4) = box27061_9_gram11_run0 :=
  box27061_9_gram11_run0_eq

def box27061_9_gram11 : Tree 12 := .close 28 0x20a9a287a863a092869192819261826186212130321082a7a2878163a891869182613261a290219090a4a094a9648163869192b6a6b496b4
private theorem box27061_9_gram11_checked : box27061_9_gram11.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box27061_9_gram11_run (by decide +kernel)

def box27061_9_gram9 : Tree 12 := .split 6 0x32102160a041a1b561b5b261 4 11 (-88245565550348) box27061_9_gram10 box27061_9_gram11
private theorem box27061_9_gram9_checked : box27061_9_gram9.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27061_9_gram9_run box27061_9_gram9_left_eq box27061_9_gram9_right_eq box27061_9_gram10_checked box27061_9_gram11_checked

def box27061_9_gram5 : Tree 12 := .split 2 0x96b4b3a4 1 11 (104095794048338) box27061_9_gram6 box27061_9_gram9
private theorem box27061_9_gram5_checked : box27061_9_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_9_gram5_run box27061_9_gram5_left_eq box27061_9_gram5_right_eq box27061_9_gram6_checked box27061_9_gram9_checked

private def box27061_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_9_gram4_right.bind (run row27061Orientation.signs 2 0x94b696b4))).map Grid.toRows)
private def box27061_9_gram12_run0 : Option (Grid 12) := box27061_9_gram12_run0Rows.map Grid.ofRows
private theorem box27061_9_gram12_run0_eq : (box27061_9_gram4_right.bind (run row27061Orientation.signs 2 0x94b696b4)) = box27061_9_gram12_run0 := by decide +kernel

private theorem box27061_9_gram12_run : box27061_9_gram4_right.bind (run row27061Orientation.signs 2 0x94b696b4) = box27061_9_gram12_run0 :=
  box27061_9_gram12_run0_eq

def box27061_9_gram12 : Tree 12 := .close 2 0x94b696b4
private theorem box27061_9_gram12_checked : box27061_9_gram12.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_9_gram12_run (by decide +kernel)

def box27061_9_gram4 : Tree 12 := .split 1 0xb261 4 11 (-66602845987537) box27061_9_gram5 box27061_9_gram12
private theorem box27061_9_gram4_checked : box27061_9_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_9_gram4_run box27061_9_gram4_left_eq box27061_9_gram4_right_eq box27061_9_gram5_checked box27061_9_gram12_checked

def box27061_9_gram2 : Tree 12 := .split 0 0x0 1 11 (77257363472760) box27061_9_gram3 box27061_9_gram4
private theorem box27061_9_gram2_checked : box27061_9_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_9_gram2_run box27061_9_gram2_left_eq box27061_9_gram2_right_eq box27061_9_gram3_checked box27061_9_gram4_checked

def box27061_9_gram0 : Tree 12 := .split 10 0xb061a0416031924061a4a964a653a04390439041 4 11 (-109888285113159) box27061_9_gram1 box27061_9_gram2
private theorem box27061_9_gram0_checked : box27061_9_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_9_start = true :=
  Tree.checkToFrom_split_eq box27061_9_gram0_run box27061_9_gram0_left_eq box27061_9_gram0_right_eq box27061_9_gram1_checked box27061_9_gram2_checked

def box27061_9 : CoherenceTree 12 := .box box27061_9_gram0

theorem box27061_9_checked : box27061_9.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27061_9_gram0)
    box27061_9_start_eq box27061_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
