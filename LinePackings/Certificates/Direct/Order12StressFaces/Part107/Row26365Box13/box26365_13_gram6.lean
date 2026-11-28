module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

/-! # Gram checks for row 26365 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_13_gram6_run : box26365_13_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram5_left

private def box26365_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram5_left 0 0 2 4 (-122399335048425) false).map Grid.toRows)
private def box26365_13_gram6_left : Option (Grid 12) := box26365_13_gram6_leftRows.map Grid.ofRows
private theorem box26365_13_gram6_left_eq : splitChild? row26365Orientation.signs box26365_13_gram5_left 0 0 2 4 (-122399335048425) false = box26365_13_gram6_left := by decide +kernel

private def box26365_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram5_left 0 0 2 4 (-122399335048425) true).map Grid.toRows)
private def box26365_13_gram6_right : Option (Grid 12) := box26365_13_gram6_rightRows.map Grid.ofRows
private theorem box26365_13_gram6_right_eq : splitChild? row26365Orientation.signs box26365_13_gram5_left 0 0 2 4 (-122399335048425) true = box26365_13_gram6_right := by decide +kernel

private def box26365_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram6_left.bind (run row26365Orientation.signs 1 0x5293))).map Grid.toRows)
private def box26365_13_gram7_run0 : Option (Grid 12) := box26365_13_gram7_run0Rows.map Grid.ofRows
private theorem box26365_13_gram7_run0_eq : (box26365_13_gram6_left.bind (run row26365Orientation.signs 1 0x5293)) = box26365_13_gram7_run0 := by decide +kernel

private theorem box26365_13_gram7_run : box26365_13_gram6_left.bind (run row26365Orientation.signs 1 0x5293) = box26365_13_gram7_run0 :=
  box26365_13_gram7_run0_eq

private def box26365_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram7_run0 0 0 2 9 (-197630129977246) false).map Grid.toRows)
private def box26365_13_gram7_left : Option (Grid 12) := box26365_13_gram7_leftRows.map Grid.ofRows
private theorem box26365_13_gram7_left_eq : splitChild? row26365Orientation.signs box26365_13_gram7_run0 0 0 2 9 (-197630129977246) false = box26365_13_gram7_left := by decide +kernel

private def box26365_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram7_run0 0 0 2 9 (-197630129977246) true).map Grid.toRows)
private def box26365_13_gram7_right : Option (Grid 12) := box26365_13_gram7_rightRows.map Grid.ofRows
private theorem box26365_13_gram7_right_eq : splitChild? row26365Orientation.signs box26365_13_gram7_run0 0 0 2 9 (-197630129977246) true = box26365_13_gram7_right := by decide +kernel

private def box26365_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram7_left.bind (run row26365Orientation.signs 10 0x9140a1659165907270426521a294529374929642))).map Grid.toRows)
private def box26365_13_gram8_run0 : Option (Grid 12) := box26365_13_gram8_run0Rows.map Grid.ofRows
private theorem box26365_13_gram8_run0_eq : (box26365_13_gram7_left.bind (run row26365Orientation.signs 10 0x9140a1659165907270426521a294529374929642)) = box26365_13_gram8_run0 := by decide +kernel

private theorem box26365_13_gram8_run : box26365_13_gram7_left.bind (run row26365Orientation.signs 10 0x9140a1659165907270426521a294529374929642) = box26365_13_gram8_run0 :=
  box26365_13_gram8_run0_eq

private def box26365_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram8_run0 0 0 2 4 (-130079960958831) false).map Grid.toRows)
private def box26365_13_gram8_left : Option (Grid 12) := box26365_13_gram8_leftRows.map Grid.ofRows
private theorem box26365_13_gram8_left_eq : splitChild? row26365Orientation.signs box26365_13_gram8_run0 0 0 2 4 (-130079960958831) false = box26365_13_gram8_left := by decide +kernel

private def box26365_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram8_run0 0 0 2 4 (-130079960958831) true).map Grid.toRows)
private def box26365_13_gram8_right : Option (Grid 12) := box26365_13_gram8_rightRows.map Grid.ofRows
private theorem box26365_13_gram8_right_eq : splitChild? row26365Orientation.signs box26365_13_gram8_run0 0 0 2 4 (-130079960958831) true = box26365_13_gram8_right := by decide +kernel

private def box26365_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram8_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_13_gram9_run0 : Option (Grid 12) := box26365_13_gram9_run0Rows.map Grid.ofRows
private theorem box26365_13_gram9_run0_eq : (box26365_13_gram8_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_13_gram9_run0 := by decide +kernel

private theorem box26365_13_gram9_run : box26365_13_gram8_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_13_gram9_run0 :=
  box26365_13_gram9_run0_eq

def box26365_13_gram9 : Tree 12 := .close 1 0x4120
private theorem box26365_13_gram9_checked : box26365_13_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram9_run (by decide +kernel)

private def box26365_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram8_right.bind (run row26365Orientation.signs 32 0xb472b462b6a1b681b281b27171b6b4a6b176b1a5b681b561b1a6b1a5b5a2b6a165a1b681b6a8b287b1a5a165529387b2b5a265a1a861a2618261a82153217160b287b1a6a186a1656194529365a18761a2615261a821934091407130a186a1656194736496427642714290426042a8216521632132402140))).map Grid.toRows)
private def box26365_13_gram10_run0 : Option (Grid 12) := box26365_13_gram10_run0Rows.map Grid.ofRows
private theorem box26365_13_gram10_run0_eq : (box26365_13_gram8_right.bind (run row26365Orientation.signs 32 0xb472b462b6a1b681b281b27171b6b4a6b176b1a5b681b561b1a6b1a5b5a2b6a165a1b681b6a8b287b1a5a165529387b2b5a265a1a861a2618261a82153217160b287b1a6a186a1656194529365a18761a2615261a821934091407130a186a1656194736496427642714290426042a8216521632132402140)) = box26365_13_gram10_run0 := by decide +kernel

private def box26365_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram10_run0.bind (run row26365Orientation.signs 28 0xb472b462b6a1b681b281b27171b6b4a6b176b1a5b681b561b1a6b1a5b5a2b6a165a1b681b6a8b287b1a5a165529387b2b5a265a1a861a261))).map Grid.toRows)
private def box26365_13_gram10_run32 : Option (Grid 12) := box26365_13_gram10_run32Rows.map Grid.ofRows
private theorem box26365_13_gram10_run32_eq : (box26365_13_gram10_run0.bind (run row26365Orientation.signs 28 0xb472b462b6a1b681b281b27171b6b4a6b176b1a5b681b561b1a6b1a5b5a2b6a165a1b681b6a8b287b1a5a165529387b2b5a265a1a861a261)) = box26365_13_gram10_run32 := by decide +kernel

private theorem box26365_13_gram10_run : box26365_13_gram8_right.bind (run row26365Orientation.signs 60 0xb472b462b6a1b681b281b27171b6b4a6b176b1a5b681b561b1a6b1a5b5a2b6a165a1b681b6a8b287b1a5a165529387b2b5a265a1a861a2618261a82153217160b287b1a6a186a1656194529365a18761a2615261a821934091407130a186a1656194736496427642714290426042a8216521632132402140) = box26365_13_gram10_run32 :=
  run_from_eq row26365Orientation.signs 32 28 0xb472b462b6a1b681b281b27171b6b4a6b176b1a5b681b561b1a6b1a5b5a2b6a165a1b681b6a8b287b1a5a165529387b2b5a265a1a861a2618261a82153217160b287b1a6a186a1656194529365a18761a2615261a821934091407130a186a1656194736496427642714290426042a8216521632132402140 box26365_13_gram10_run0_eq (box26365_13_gram10_run32_eq)

def box26365_13_gram10 : Tree 12 := .close 60 0xb472b462b6a1b681b281b27171b6b4a6b176b1a5b681b561b1a6b1a5b5a2b6a165a1b681b6a8b287b1a5a165529387b2b5a265a1a861a2618261a82153217160b287b1a6a186a1656194529365a18761a2615261a821934091407130a186a1656194736496427642714290426042a8216521632132402140
private theorem box26365_13_gram10_checked : box26365_13_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram10_run (by decide +kernel)

def box26365_13_gram8 : Tree 12 := .split 10 0x9140a1659165907270426521a294529374929642 2 4 (-130079960958831) box26365_13_gram9 box26365_13_gram10
private theorem box26365_13_gram8_checked : box26365_13_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram8_run box26365_13_gram8_left_eq box26365_13_gram8_right_eq box26365_13_gram9_checked box26365_13_gram10_checked

private def box26365_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram7_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_13_gram11_run0 : Option (Grid 12) := box26365_13_gram11_run0Rows.map Grid.ofRows
private theorem box26365_13_gram11_run0_eq : (box26365_13_gram7_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_13_gram11_run0 := by decide +kernel

private theorem box26365_13_gram11_run : box26365_13_gram7_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_13_gram11_run0 :=
  box26365_13_gram11_run0_eq

private def box26365_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram11_run0 0 0 2 4 (-130079960958831) false).map Grid.toRows)
private def box26365_13_gram11_left : Option (Grid 12) := box26365_13_gram11_leftRows.map Grid.ofRows
private theorem box26365_13_gram11_left_eq : splitChild? row26365Orientation.signs box26365_13_gram11_run0 0 0 2 4 (-130079960958831) false = box26365_13_gram11_left := by decide +kernel

private def box26365_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram11_run0 0 0 2 4 (-130079960958831) true).map Grid.toRows)
private def box26365_13_gram11_right : Option (Grid 12) := box26365_13_gram11_rightRows.map Grid.ofRows
private theorem box26365_13_gram11_right_eq : splitChild? row26365Orientation.signs box26365_13_gram11_run0 0 0 2 4 (-130079960958831) true = box26365_13_gram11_right := by decide +kernel

private def box26365_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram11_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_13_gram12_run0 : Option (Grid 12) := box26365_13_gram12_run0Rows.map Grid.ofRows
private theorem box26365_13_gram12_run0_eq : (box26365_13_gram11_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_13_gram12_run0 := by decide +kernel

private theorem box26365_13_gram12_run : box26365_13_gram11_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_13_gram12_run0 :=
  box26365_13_gram12_run0_eq

def box26365_13_gram12 : Tree 12 := .close 1 0x4120
private theorem box26365_13_gram12_checked : box26365_13_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram12_run (by decide +kernel)

private def box26365_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram11_right.bind (run row26365Orientation.signs 32 0xb281b271712021b882b7b29771b6b176b1a5b964b972b472b6a1b681b2818761b56171b6b4a6b1a6b1a5b681b561b1a6b1a565a1b681b521b1a6b1a5b532b681b6a8b287b1a5a16587b2b372b53265a1a861a821b287a1657364529387b265a1a26153216340b287a16587b265a187618261526163217160b287b1a67196a186a1656194876476427142a82165219140a1659165a27452937492b3829642904260428432a261652132402140))).map Grid.toRows)
private def box26365_13_gram13_run0 : Option (Grid 12) := box26365_13_gram13_run0Rows.map Grid.ofRows
private theorem box26365_13_gram13_run0_eq : (box26365_13_gram11_right.bind (run row26365Orientation.signs 32 0xb281b271712021b882b7b29771b6b176b1a5b964b972b472b6a1b681b2818761b56171b6b4a6b1a6b1a5b681b561b1a6b1a565a1b681b521b1a6b1a5b532b681b6a8b287b1a5a16587b2b372b53265a1a861a821b287a1657364529387b265a1a26153216340b287a16587b265a187618261526163217160b287b1a67196a186a1656194876476427142a82165219140a1659165a27452937492b3829642904260428432a261652132402140)) = box26365_13_gram13_run0 := by decide +kernel

private def box26365_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram13_run0.bind (run row26365Orientation.signs 32 0xb281b271712021b882b7b29771b6b176b1a5b964b972b472b6a1b681b2818761b56171b6b4a6b1a6b1a5b681b561b1a6b1a565a1b681b521b1a6b1a5b532b681b6a8b287b1a5a16587b2b372b53265a1a861a821b287a1657364529387b265a1a26153216340b287a16587b2))).map Grid.toRows)
private def box26365_13_gram13_run32 : Option (Grid 12) := box26365_13_gram13_run32Rows.map Grid.ofRows
private theorem box26365_13_gram13_run32_eq : (box26365_13_gram13_run0.bind (run row26365Orientation.signs 32 0xb281b271712021b882b7b29771b6b176b1a5b964b972b472b6a1b681b2818761b56171b6b4a6b1a6b1a5b681b561b1a6b1a565a1b681b521b1a6b1a5b532b681b6a8b287b1a5a16587b2b372b53265a1a861a821b287a1657364529387b265a1a26153216340b287a16587b2)) = box26365_13_gram13_run32 := by decide +kernel

private def box26365_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram13_run32.bind (run row26365Orientation.signs 22 0xb281b271712021b882b7b29771b6b176b1a5b964b972b472b6a1b681b2818761b56171b6b4a6b1a6b1a5b681))).map Grid.toRows)
private def box26365_13_gram13_run64 : Option (Grid 12) := box26365_13_gram13_run64Rows.map Grid.ofRows
private theorem box26365_13_gram13_run64_eq : (box26365_13_gram13_run32.bind (run row26365Orientation.signs 22 0xb281b271712021b882b7b29771b6b176b1a5b964b972b472b6a1b681b2818761b56171b6b4a6b1a6b1a5b681)) = box26365_13_gram13_run64 := by decide +kernel

private theorem box26365_13_gram13_run : box26365_13_gram11_right.bind (run row26365Orientation.signs 86 0xb281b271712021b882b7b29771b6b176b1a5b964b972b472b6a1b681b2818761b56171b6b4a6b1a6b1a5b681b561b1a6b1a565a1b681b521b1a6b1a5b532b681b6a8b287b1a5a16587b2b372b53265a1a861a821b287a1657364529387b265a1a26153216340b287a16587b265a187618261526163217160b287b1a67196a186a1656194876476427142a82165219140a1659165a27452937492b3829642904260428432a261652132402140) = box26365_13_gram13_run64 :=
  run_from_eq row26365Orientation.signs 32 54 0xb281b271712021b882b7b29771b6b176b1a5b964b972b472b6a1b681b2818761b56171b6b4a6b1a6b1a5b681b561b1a6b1a565a1b681b521b1a6b1a5b532b681b6a8b287b1a5a16587b2b372b53265a1a861a821b287a1657364529387b265a1a26153216340b287a16587b265a187618261526163217160b287b1a67196a186a1656194876476427142a82165219140a1659165a27452937492b3829642904260428432a261652132402140 box26365_13_gram13_run0_eq (run_from_eq row26365Orientation.signs 32 22 0xb281b271712021b882b7b29771b6b176b1a5b964b972b472b6a1b681b2818761b56171b6b4a6b1a6b1a5b681b561b1a6b1a565a1b681b521b1a6b1a5b532b681b6a8b287b1a5a16587b2b372b53265a1a861a821b287a1657364529387b265a1a26153216340b287a16587b2 box26365_13_gram13_run32_eq (box26365_13_gram13_run64_eq))

def box26365_13_gram13 : Tree 12 := .close 86 0xb281b271712021b882b7b29771b6b176b1a5b964b972b472b6a1b681b2818761b56171b6b4a6b1a6b1a5b681b561b1a6b1a565a1b681b521b1a6b1a5b532b681b6a8b287b1a5a16587b2b372b53265a1a861a821b287a1657364529387b265a1a26153216340b287a16587b265a187618261526163217160b287b1a67196a186a1656194876476427142a82165219140a1659165a27452937492b3829642904260428432a261652132402140
private theorem box26365_13_gram13_checked : box26365_13_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram13_run (by decide +kernel)

def box26365_13_gram11 : Tree 12 := .split 3 0x907270427492 2 4 (-130079960958831) box26365_13_gram12 box26365_13_gram13
private theorem box26365_13_gram11_checked : box26365_13_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram11_run box26365_13_gram11_left_eq box26365_13_gram11_right_eq box26365_13_gram12_checked box26365_13_gram13_checked

def box26365_13_gram7 : Tree 12 := .split 1 0x5293 2 9 (-197630129977246) box26365_13_gram8 box26365_13_gram11
private theorem box26365_13_gram7_checked : box26365_13_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram7_run box26365_13_gram7_left_eq box26365_13_gram7_right_eq box26365_13_gram8_checked box26365_13_gram11_checked

private theorem box26365_13_gram14_run : box26365_13_gram6_right.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram6_right :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram6_right

private def box26365_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram6_right 0 0 2 9 (-197630129977246) false).map Grid.toRows)
private def box26365_13_gram14_left : Option (Grid 12) := box26365_13_gram14_leftRows.map Grid.ofRows
private theorem box26365_13_gram14_left_eq : splitChild? row26365Orientation.signs box26365_13_gram6_right 0 0 2 9 (-197630129977246) false = box26365_13_gram14_left := by decide +kernel

private def box26365_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram6_right 0 0 2 9 (-197630129977246) true).map Grid.toRows)
private def box26365_13_gram14_right : Option (Grid 12) := box26365_13_gram14_rightRows.map Grid.ofRows
private theorem box26365_13_gram14_right_eq : splitChild? row26365Orientation.signs box26365_13_gram6_right 0 0 2 9 (-197630129977246) true = box26365_13_gram14_right := by decide +kernel

private def box26365_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram14_left.bind (run row26365Orientation.signs 23 0xa186a16565a1a261a821a186a1656194a821852191406593907263527042a1659165a2946593529374929642a261))).map Grid.toRows)
private def box26365_13_gram15_run0 : Option (Grid 12) := box26365_13_gram15_run0Rows.map Grid.ofRows
private theorem box26365_13_gram15_run0_eq : (box26365_13_gram14_left.bind (run row26365Orientation.signs 23 0xa186a16565a1a261a821a186a1656194a821852191406593907263527042a1659165a2946593529374929642a261)) = box26365_13_gram15_run0 := by decide +kernel

private theorem box26365_13_gram15_run : box26365_13_gram14_left.bind (run row26365Orientation.signs 23 0xa186a16565a1a261a821a186a1656194a821852191406593907263527042a1659165a2946593529374929642a261) = box26365_13_gram15_run0 :=
  box26365_13_gram15_run0_eq

private def box26365_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram15_run0 0 0 2 4 (-114718709138019) false).map Grid.toRows)
private def box26365_13_gram15_left : Option (Grid 12) := box26365_13_gram15_leftRows.map Grid.ofRows
private theorem box26365_13_gram15_left_eq : splitChild? row26365Orientation.signs box26365_13_gram15_run0 0 0 2 4 (-114718709138019) false = box26365_13_gram15_left := by decide +kernel

private def box26365_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram15_run0 0 0 2 4 (-114718709138019) true).map Grid.toRows)
private def box26365_13_gram15_right : Option (Grid 12) := box26365_13_gram15_rightRows.map Grid.ofRows
private theorem box26365_13_gram15_right_eq : splitChild? row26365Orientation.signs box26365_13_gram15_run0 0 0 2 4 (-114718709138019) true = box26365_13_gram15_right := by decide +kernel

private def box26365_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram15_left.bind (run row26365Orientation.signs 30 0x6581856185baa861b561b1a6a165b6a165a1b681b6a8b1a5a1656194b5a265a1a861a261a8219140b287b1a6a186a16561949642904265a1a8212140))).map Grid.toRows)
private def box26365_13_gram16_run0 : Option (Grid 12) := box26365_13_gram16_run0Rows.map Grid.ofRows
private theorem box26365_13_gram16_run0_eq : (box26365_13_gram15_left.bind (run row26365Orientation.signs 30 0x6581856185baa861b561b1a6a165b6a165a1b681b6a8b1a5a1656194b5a265a1a861a261a8219140b287b1a6a186a16561949642904265a1a8212140)) = box26365_13_gram16_run0 := by decide +kernel

private theorem box26365_13_gram16_run : box26365_13_gram15_left.bind (run row26365Orientation.signs 30 0x6581856185baa861b561b1a6a165b6a165a1b681b6a8b1a5a1656194b5a265a1a861a261a8219140b287b1a6a186a16561949642904265a1a8212140) = box26365_13_gram16_run0 :=
  box26365_13_gram16_run0_eq

def box26365_13_gram16 : Tree 12 := .close 30 0x6581856185baa861b561b1a6a165b6a165a1b681b6a8b1a5a1656194b5a265a1a861a261a8219140b287b1a6a186a16561949642904265a1a8212140
private theorem box26365_13_gram16_checked : box26365_13_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram16_run (by decide +kernel)

private def box26365_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram15_right.bind (run row26365Orientation.signs 29 0xb182b172b28182612140b287b1a681a6b1a5a16561942194b5a28761a261914071407120b287a186a29461949642764271429042704265a1a821))).map Grid.toRows)
private def box26365_13_gram17_run0 : Option (Grid 12) := box26365_13_gram17_run0Rows.map Grid.ofRows
private theorem box26365_13_gram17_run0_eq : (box26365_13_gram15_right.bind (run row26365Orientation.signs 29 0xb182b172b28182612140b287b1a681a6b1a5a16561942194b5a28761a261914071407120b287a186a29461949642764271429042704265a1a821)) = box26365_13_gram17_run0 := by decide +kernel

private theorem box26365_13_gram17_run : box26365_13_gram15_right.bind (run row26365Orientation.signs 29 0xb182b172b28182612140b287b1a681a6b1a5a16561942194b5a28761a261914071407120b287a186a29461949642764271429042704265a1a821) = box26365_13_gram17_run0 :=
  box26365_13_gram17_run0_eq

def box26365_13_gram17 : Tree 12 := .close 29 0xb182b172b28182612140b287b1a681a6b1a5a16561942194b5a28761a261914071407120b287a186a29461949642764271429042704265a1a821
private theorem box26365_13_gram17_checked : box26365_13_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram17_run (by decide +kernel)

def box26365_13_gram15 : Tree 12 := .split 23 0xa186a16565a1a261a821a186a1656194a821852191406593907263527042a1659165a2946593529374929642a261 2 4 (-114718709138019) box26365_13_gram16 box26365_13_gram17
private theorem box26365_13_gram15_checked : box26365_13_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram15_run box26365_13_gram15_left_eq box26365_13_gram15_right_eq box26365_13_gram16_checked box26365_13_gram17_checked

private def box26365_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram14_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_13_gram18_run0 : Option (Grid 12) := box26365_13_gram18_run0Rows.map Grid.ofRows
private theorem box26365_13_gram18_run0_eq : (box26365_13_gram14_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_13_gram18_run0 := by decide +kernel

private theorem box26365_13_gram18_run : box26365_13_gram14_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_13_gram18_run0 :=
  box26365_13_gram18_run0_eq

private def box26365_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram18_run0 0 0 2 4 (-114718709138019) false).map Grid.toRows)
private def box26365_13_gram18_left : Option (Grid 12) := box26365_13_gram18_leftRows.map Grid.ofRows
private theorem box26365_13_gram18_left_eq : splitChild? row26365Orientation.signs box26365_13_gram18_run0 0 0 2 4 (-114718709138019) false = box26365_13_gram18_left := by decide +kernel

private def box26365_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram18_run0 0 0 2 4 (-114718709138019) true).map Grid.toRows)
private def box26365_13_gram18_right : Option (Grid 12) := box26365_13_gram18_rightRows.map Grid.ofRows
private theorem box26365_13_gram18_right_eq : splitChild? row26365Orientation.signs box26365_13_gram18_run0 0 0 2 4 (-114718709138019) true = box26365_13_gram18_right := by decide +kernel

private def box26365_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram18_left.bind (run row26365Orientation.signs 29 0xa186a16565a1a821a1866194a261a8219140a186a165916565937142a261a8216340a16563946094a27465935293749296429042843232402140))).map Grid.toRows)
private def box26365_13_gram19_run0 : Option (Grid 12) := box26365_13_gram19_run0Rows.map Grid.ofRows
private theorem box26365_13_gram19_run0_eq : (box26365_13_gram18_left.bind (run row26365Orientation.signs 29 0xa186a16565a1a821a1866194a261a8219140a186a165916565937142a261a8216340a16563946094a27465935293749296429042843232402140)) = box26365_13_gram19_run0 := by decide +kernel

private theorem box26365_13_gram19_run : box26365_13_gram18_left.bind (run row26365Orientation.signs 29 0xa186a16565a1a821a1866194a261a8219140a186a165916565937142a261a8216340a16563946094a27465935293749296429042843232402140) = box26365_13_gram19_run0 :=
  box26365_13_gram19_run0_eq

private def box26365_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram19_run0 0 0 2 9 (-191965202048082) false).map Grid.toRows)
private def box26365_13_gram19_left : Option (Grid 12) := box26365_13_gram19_leftRows.map Grid.ofRows
private theorem box26365_13_gram19_left_eq : splitChild? row26365Orientation.signs box26365_13_gram19_run0 0 0 2 9 (-191965202048082) false = box26365_13_gram19_left := by decide +kernel

private def box26365_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram19_run0 0 0 2 9 (-191965202048082) true).map Grid.toRows)
private def box26365_13_gram19_right : Option (Grid 12) := box26365_13_gram19_rightRows.map Grid.ofRows
private theorem box26365_13_gram19_right_eq : splitChild? row26365Orientation.signs box26365_13_gram19_run0 0 0 2 9 (-191965202048082) true = box26365_13_gram19_right := by decide +kernel

private def box26365_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram19_left.bind (run row26365Orientation.signs 32 0xb072b062b681b281b671b2718261b06176217140214071b8b1a681a6a186b1a5a16561942194b5a291627042604265a1b681b6718761a26191407140b6a8b287b1a681a67196a186b1a5a1656194609487b2b5a2b6927092b9729072916271429042704265a1a8618761a2618261a8219140b2877196a186a1656194a2748764529376927492907291629642904265a1a821))).map Grid.toRows)
private def box26365_13_gram20_run0 : Option (Grid 12) := box26365_13_gram20_run0Rows.map Grid.ofRows
private theorem box26365_13_gram20_run0_eq : (box26365_13_gram19_left.bind (run row26365Orientation.signs 32 0xb072b062b681b281b671b2718261b06176217140214071b8b1a681a6a186b1a5a16561942194b5a291627042604265a1b681b6718761a26191407140b6a8b287b1a681a67196a186b1a5a1656194609487b2b5a2b6927092b9729072916271429042704265a1a8618761a2618261a8219140b2877196a186a1656194a2748764529376927492907291629642904265a1a821)) = box26365_13_gram20_run0 := by decide +kernel

private def box26365_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram20_run0.bind (run row26365Orientation.signs 32 0xb072b062b681b281b671b2718261b06176217140214071b8b1a681a6a186b1a5a16561942194b5a291627042604265a1b681b6718761a26191407140b6a8b287b1a681a67196a186b1a5a1656194609487b2))).map Grid.toRows)
private def box26365_13_gram20_run32 : Option (Grid 12) := box26365_13_gram20_run32Rows.map Grid.ofRows
private theorem box26365_13_gram20_run32_eq : (box26365_13_gram20_run0.bind (run row26365Orientation.signs 32 0xb072b062b681b281b671b2718261b06176217140214071b8b1a681a6a186b1a5a16561942194b5a291627042604265a1b681b6718761a26191407140b6a8b287b1a681a67196a186b1a5a1656194609487b2)) = box26365_13_gram20_run32 := by decide +kernel

private def box26365_13_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram20_run32.bind (run row26365Orientation.signs 9 0xb072b062b681b281b671b2718261b0617621))).map Grid.toRows)
private def box26365_13_gram20_run64 : Option (Grid 12) := box26365_13_gram20_run64Rows.map Grid.ofRows
private theorem box26365_13_gram20_run64_eq : (box26365_13_gram20_run32.bind (run row26365Orientation.signs 9 0xb072b062b681b281b671b2718261b0617621)) = box26365_13_gram20_run64 := by decide +kernel

private theorem box26365_13_gram20_run : box26365_13_gram19_left.bind (run row26365Orientation.signs 73 0xb072b062b681b281b671b2718261b06176217140214071b8b1a681a6a186b1a5a16561942194b5a291627042604265a1b681b6718761a26191407140b6a8b287b1a681a67196a186b1a5a1656194609487b2b5a2b6927092b9729072916271429042704265a1a8618761a2618261a8219140b2877196a186a1656194a2748764529376927492907291629642904265a1a821) = box26365_13_gram20_run64 :=
  run_from_eq row26365Orientation.signs 32 41 0xb072b062b681b281b671b2718261b06176217140214071b8b1a681a6a186b1a5a16561942194b5a291627042604265a1b681b6718761a26191407140b6a8b287b1a681a67196a186b1a5a1656194609487b2b5a2b6927092b9729072916271429042704265a1a8618761a2618261a8219140b2877196a186a1656194a2748764529376927492907291629642904265a1a821 box26365_13_gram20_run0_eq (run_from_eq row26365Orientation.signs 32 9 0xb072b062b681b281b671b2718261b06176217140214071b8b1a681a6a186b1a5a16561942194b5a291627042604265a1b681b6718761a26191407140b6a8b287b1a681a67196a186b1a5a1656194609487b2 box26365_13_gram20_run32_eq (box26365_13_gram20_run64_eq))

def box26365_13_gram20 : Tree 12 := .close 73 0xb072b062b681b281b671b2718261b06176217140214071b8b1a681a6a186b1a5a16561942194b5a291627042604265a1b681b6718761a26191407140b6a8b287b1a681a67196a186b1a5a1656194609487b2b5a2b6927092b9729072916271429042704265a1a8618761a2618261a8219140b2877196a186a1656194a2748764529376927492907291629642904265a1a821
private theorem box26365_13_gram20_checked : box26365_13_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram20_run (by decide +kernel)

private def box26365_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram19_right.bind (run row26365Orientation.signs 32 0xb486b476b472b6a1b681b281b287b1a681a6b1a5a16587b2b561b6a882b7b287b1a665a1a8618761b6a881a67196a186b1a5a1656194b5a2916265a1a861a261a8219140b287a186a1656194907291627142704265a187619140a186a276a1657194619487647692749290729162964265a1a821))).map Grid.toRows)
private def box26365_13_gram21_run0 : Option (Grid 12) := box26365_13_gram21_run0Rows.map Grid.ofRows
private theorem box26365_13_gram21_run0_eq : (box26365_13_gram19_right.bind (run row26365Orientation.signs 32 0xb486b476b472b6a1b681b281b287b1a681a6b1a5a16587b2b561b6a882b7b287b1a665a1a8618761b6a881a67196a186b1a5a1656194b5a2916265a1a861a261a8219140b287a186a1656194907291627142704265a187619140a186a276a1657194619487647692749290729162964265a1a821)) = box26365_13_gram21_run0 := by decide +kernel

private def box26365_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram21_run0.bind (run row26365Orientation.signs 26 0xb486b476b472b6a1b681b281b287b1a681a6b1a5a16587b2b561b6a882b7b287b1a665a1a8618761b6a881a67196a186b1a5a165))).map Grid.toRows)
private def box26365_13_gram21_run32 : Option (Grid 12) := box26365_13_gram21_run32Rows.map Grid.ofRows
private theorem box26365_13_gram21_run32_eq : (box26365_13_gram21_run0.bind (run row26365Orientation.signs 26 0xb486b476b472b6a1b681b281b287b1a681a6b1a5a16587b2b561b6a882b7b287b1a665a1a8618761b6a881a67196a186b1a5a165)) = box26365_13_gram21_run32 := by decide +kernel

private theorem box26365_13_gram21_run : box26365_13_gram19_right.bind (run row26365Orientation.signs 58 0xb486b476b472b6a1b681b281b287b1a681a6b1a5a16587b2b561b6a882b7b287b1a665a1a8618761b6a881a67196a186b1a5a1656194b5a2916265a1a861a261a8219140b287a186a1656194907291627142704265a187619140a186a276a1657194619487647692749290729162964265a1a821) = box26365_13_gram21_run32 :=
  run_from_eq row26365Orientation.signs 32 26 0xb486b476b472b6a1b681b281b287b1a681a6b1a5a16587b2b561b6a882b7b287b1a665a1a8618761b6a881a67196a186b1a5a1656194b5a2916265a1a861a261a8219140b287a186a1656194907291627142704265a187619140a186a276a1657194619487647692749290729162964265a1a821 box26365_13_gram21_run0_eq (box26365_13_gram21_run32_eq)

def box26365_13_gram21 : Tree 12 := .close 58 0xb486b476b472b6a1b681b281b287b1a681a6b1a5a16587b2b561b6a882b7b287b1a665a1a8618761b6a881a67196a186b1a5a1656194b5a2916265a1a861a261a8219140b287a186a1656194907291627142704265a187619140a186a276a1657194619487647692749290729162964265a1a821
private theorem box26365_13_gram21_checked : box26365_13_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram21_run (by decide +kernel)

def box26365_13_gram19 : Tree 12 := .split 29 0xa186a16565a1a821a1866194a261a8219140a186a165916565937142a261a8216340a16563946094a27465935293749296429042843232402140 2 9 (-191965202048082) box26365_13_gram20 box26365_13_gram21
private theorem box26365_13_gram19_checked : box26365_13_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram19_run box26365_13_gram19_left_eq box26365_13_gram19_right_eq box26365_13_gram20_checked box26365_13_gram21_checked

private def box26365_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram18_right.bind (run row26365Orientation.signs 32 0xb172b132b2818261b3213240b287b1a6a186b1a5a1656194b682b38291427142b532813265a152a18761a261826152613241a821872153212140b287a186a16561942194876465935293814363818761a82176218460934063409140714091307120a1656094a274a26465937492964276427142904270426042))).map Grid.toRows)
private def box26365_13_gram22_run0 : Option (Grid 12) := box26365_13_gram22_run0Rows.map Grid.ofRows
private theorem box26365_13_gram22_run0_eq : (box26365_13_gram18_right.bind (run row26365Orientation.signs 32 0xb172b132b2818261b3213240b287b1a6a186b1a5a1656194b682b38291427142b532813265a152a18761a261826152613241a821872153212140b287a186a16561942194876465935293814363818761a82176218460934063409140714091307120a1656094a274a26465937492964276427142904270426042)) = box26365_13_gram22_run0 := by decide +kernel

private def box26365_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram22_run0.bind (run row26365Orientation.signs 29 0xb172b132b2818261b3213240b287b1a6a186b1a5a1656194b682b38291427142b532813265a152a18761a261826152613241a821872153212140))).map Grid.toRows)
private def box26365_13_gram22_run32 : Option (Grid 12) := box26365_13_gram22_run32Rows.map Grid.ofRows
private theorem box26365_13_gram22_run32_eq : (box26365_13_gram22_run0.bind (run row26365Orientation.signs 29 0xb172b132b2818261b3213240b287b1a6a186b1a5a1656194b682b38291427142b532813265a152a18761a261826152613241a821872153212140)) = box26365_13_gram22_run32 := by decide +kernel

private theorem box26365_13_gram22_run : box26365_13_gram18_right.bind (run row26365Orientation.signs 61 0xb172b132b2818261b3213240b287b1a6a186b1a5a1656194b682b38291427142b532813265a152a18761a261826152613241a821872153212140b287a186a16561942194876465935293814363818761a82176218460934063409140714091307120a1656094a274a26465937492964276427142904270426042) = box26365_13_gram22_run32 :=
  run_from_eq row26365Orientation.signs 32 29 0xb172b132b2818261b3213240b287b1a6a186b1a5a1656194b682b38291427142b532813265a152a18761a261826152613241a821872153212140b287a186a16561942194876465935293814363818761a82176218460934063409140714091307120a1656094a274a26465937492964276427142904270426042 box26365_13_gram22_run0_eq (box26365_13_gram22_run32_eq)

def box26365_13_gram22 : Tree 12 := .close 61 0xb172b132b2818261b3213240b287b1a6a186b1a5a1656194b682b38291427142b532813265a152a18761a261826152613241a821872153212140b287a186a16561942194876465935293814363818761a82176218460934063409140714091307120a1656094a274a26465937492964276427142904270426042
private theorem box26365_13_gram22_checked : box26365_13_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram22_run (by decide +kernel)

def box26365_13_gram18 : Tree 12 := .split 3 0x907270427492 2 4 (-114718709138019) box26365_13_gram19 box26365_13_gram22
private theorem box26365_13_gram18_checked : box26365_13_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram18_run box26365_13_gram18_left_eq box26365_13_gram18_right_eq box26365_13_gram19_checked box26365_13_gram22_checked

def box26365_13_gram14 : Tree 12 := .split 0 0x0 2 9 (-197630129977246) box26365_13_gram15 box26365_13_gram18
private theorem box26365_13_gram14_checked : box26365_13_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram14_run box26365_13_gram14_left_eq box26365_13_gram14_right_eq box26365_13_gram15_checked box26365_13_gram18_checked

def box26365_13_gram6 : Tree 12 := .split 0 0x0 2 4 (-122399335048425) box26365_13_gram7 box26365_13_gram14
theorem box26365_13_gram6_checked : box26365_13_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram6_run box26365_13_gram6_left_eq box26365_13_gram6_right_eq box26365_13_gram7_checked box26365_13_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
