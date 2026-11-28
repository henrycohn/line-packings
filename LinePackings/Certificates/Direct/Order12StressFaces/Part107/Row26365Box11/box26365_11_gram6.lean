module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds

/-! # Gram checks for row 26365 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_11_gram6_run : box26365_11_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram5_left

private def box26365_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram5_left 0 0 2 4 (-123896344051505) false).map Grid.toRows)
private def box26365_11_gram6_left : Option (Grid 12) := box26365_11_gram6_leftRows.map Grid.ofRows
private theorem box26365_11_gram6_left_eq : splitChild? row26365Orientation.signs box26365_11_gram5_left 0 0 2 4 (-123896344051505) false = box26365_11_gram6_left := by decide +kernel

private def box26365_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram5_left 0 0 2 4 (-123896344051505) true).map Grid.toRows)
private def box26365_11_gram6_right : Option (Grid 12) := box26365_11_gram6_rightRows.map Grid.ofRows
private theorem box26365_11_gram6_right_eq : splitChild? row26365Orientation.signs box26365_11_gram5_left 0 0 2 4 (-123896344051505) true = box26365_11_gram6_right := by decide +kernel

private def box26365_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram6_left.bind (run row26365Orientation.signs 4 0x7120843232402140))).map Grid.toRows)
private def box26365_11_gram7_run0 : Option (Grid 12) := box26365_11_gram7_run0Rows.map Grid.ofRows
private theorem box26365_11_gram7_run0_eq : (box26365_11_gram6_left.bind (run row26365Orientation.signs 4 0x7120843232402140)) = box26365_11_gram7_run0 := by decide +kernel

private theorem box26365_11_gram7_run : box26365_11_gram6_left.bind (run row26365Orientation.signs 4 0x7120843232402140) = box26365_11_gram7_run0 :=
  box26365_11_gram7_run0_eq

private def box26365_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram7_run0 0 0 2 9 (-196800792545669) false).map Grid.toRows)
private def box26365_11_gram7_left : Option (Grid 12) := box26365_11_gram7_leftRows.map Grid.ofRows
private theorem box26365_11_gram7_left_eq : splitChild? row26365Orientation.signs box26365_11_gram7_run0 0 0 2 9 (-196800792545669) false = box26365_11_gram7_left := by decide +kernel

private def box26365_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram7_run0 0 0 2 9 (-196800792545669) true).map Grid.toRows)
private def box26365_11_gram7_right : Option (Grid 12) := box26365_11_gram7_rightRows.map Grid.ofRows
private theorem box26365_11_gram7_right_eq : splitChild? row26365Orientation.signs box26365_11_gram7_run0 0 0 2 9 (-196800792545669) true = box26365_11_gram7_right := by decide +kernel

private def box26365_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram7_left.bind (run row26365Orientation.signs 6 0xa16590727042652152937492))).map Grid.toRows)
private def box26365_11_gram8_run0 : Option (Grid 12) := box26365_11_gram8_run0Rows.map Grid.ofRows
private theorem box26365_11_gram8_run0_eq : (box26365_11_gram7_left.bind (run row26365Orientation.signs 6 0xa16590727042652152937492)) = box26365_11_gram8_run0 := by decide +kernel

private theorem box26365_11_gram8_run : box26365_11_gram7_left.bind (run row26365Orientation.signs 6 0xa16590727042652152937492) = box26365_11_gram8_run0 :=
  box26365_11_gram8_run0_eq

private def box26365_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram8_run0 0 0 2 4 (-131941142088590) false).map Grid.toRows)
private def box26365_11_gram8_left : Option (Grid 12) := box26365_11_gram8_leftRows.map Grid.ofRows
private theorem box26365_11_gram8_left_eq : splitChild? row26365Orientation.signs box26365_11_gram8_run0 0 0 2 4 (-131941142088590) false = box26365_11_gram8_left := by decide +kernel

private def box26365_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram8_run0 0 0 2 4 (-131941142088590) true).map Grid.toRows)
private def box26365_11_gram8_right : Option (Grid 12) := box26365_11_gram8_rightRows.map Grid.ofRows
private theorem box26365_11_gram8_right_eq : splitChild? row26365Orientation.signs box26365_11_gram8_run0 0 0 2 4 (-131941142088590) true = box26365_11_gram8_right := by decide +kernel

private def box26365_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram8_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_11_gram9_run0 : Option (Grid 12) := box26365_11_gram9_run0Rows.map Grid.ofRows
private theorem box26365_11_gram9_run0_eq : (box26365_11_gram8_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_11_gram9_run0 := by decide +kernel

private theorem box26365_11_gram9_run : box26365_11_gram8_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_11_gram9_run0 :=
  box26365_11_gram9_run0_eq

def box26365_11_gram9 : Tree 12 := .close 1 0x4120
private theorem box26365_11_gram9_checked : box26365_11_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram9_run (by decide +kernel)

private def box26365_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram8_right.bind (run row26365Orientation.signs 32 0x427676b4b674b472b681b281b287b4a6b1a6b1a587b2b532b681b321b6a8b287b1a5a16587b2b382b53265a1a861a821b321b287b1a5a16587b2b5a265a18761a261826152617160b287b1a6a1866194876487b276427142a8219140b2879165a27487647492964276426042))).map Grid.toRows)
private def box26365_11_gram10_run0 : Option (Grid 12) := box26365_11_gram10_run0Rows.map Grid.ofRows
private theorem box26365_11_gram10_run0_eq : (box26365_11_gram8_right.bind (run row26365Orientation.signs 32 0x427676b4b674b472b681b281b287b4a6b1a6b1a587b2b532b681b321b6a8b287b1a5a16587b2b382b53265a1a861a821b321b287b1a5a16587b2b5a265a18761a261826152617160b287b1a6a1866194876487b276427142a8219140b2879165a27487647492964276426042)) = box26365_11_gram10_run0 := by decide +kernel

private def box26365_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram10_run0.bind (run row26365Orientation.signs 22 0x427676b4b674b472b681b281b287b4a6b1a6b1a587b2b532b681b321b6a8b287b1a5a16587b2b382b53265a1))).map Grid.toRows)
private def box26365_11_gram10_run32 : Option (Grid 12) := box26365_11_gram10_run32Rows.map Grid.ofRows
private theorem box26365_11_gram10_run32_eq : (box26365_11_gram10_run0.bind (run row26365Orientation.signs 22 0x427676b4b674b472b681b281b287b4a6b1a6b1a587b2b532b681b321b6a8b287b1a5a16587b2b382b53265a1)) = box26365_11_gram10_run32 := by decide +kernel

private theorem box26365_11_gram10_run : box26365_11_gram8_right.bind (run row26365Orientation.signs 54 0x427676b4b674b472b681b281b287b4a6b1a6b1a587b2b532b681b321b6a8b287b1a5a16587b2b382b53265a1a861a821b321b287b1a5a16587b2b5a265a18761a261826152617160b287b1a6a1866194876487b276427142a8219140b2879165a27487647492964276426042) = box26365_11_gram10_run32 :=
  run_from_eq row26365Orientation.signs 32 22 0x427676b4b674b472b681b281b287b4a6b1a6b1a587b2b532b681b321b6a8b287b1a5a16587b2b382b53265a1a861a821b321b287b1a5a16587b2b5a265a18761a261826152617160b287b1a6a1866194876487b276427142a8219140b2879165a27487647492964276426042 box26365_11_gram10_run0_eq (box26365_11_gram10_run32_eq)

def box26365_11_gram10 : Tree 12 := .close 54 0x427676b4b674b472b681b281b287b4a6b1a6b1a587b2b532b681b321b6a8b287b1a5a16587b2b382b53265a1a861a821b321b287b1a5a16587b2b5a265a18761a261826152617160b287b1a6a1866194876487b276427142a8219140b2879165a27487647492964276426042
private theorem box26365_11_gram10_checked : box26365_11_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram10_run (by decide +kernel)

def box26365_11_gram8 : Tree 12 := .split 6 0xa16590727042652152937492 2 4 (-131941142088590) box26365_11_gram9 box26365_11_gram10
private theorem box26365_11_gram8_checked : box26365_11_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram8_run box26365_11_gram8_left_eq box26365_11_gram8_right_eq box26365_11_gram9_checked box26365_11_gram10_checked

private def box26365_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram7_right.bind (run row26365Orientation.signs 28 0xa261b287a186a165619487b291628761a8216521a1866194a26191409130b287a186907271427042a821a27487645293769274929642a261))).map Grid.toRows)
private def box26365_11_gram11_run0 : Option (Grid 12) := box26365_11_gram11_run0Rows.map Grid.ofRows
private theorem box26365_11_gram11_run0_eq : (box26365_11_gram7_right.bind (run row26365Orientation.signs 28 0xa261b287a186a165619487b291628761a8216521a1866194a26191409130b287a186907271427042a821a27487645293769274929642a261)) = box26365_11_gram11_run0 := by decide +kernel

private theorem box26365_11_gram11_run : box26365_11_gram7_right.bind (run row26365Orientation.signs 28 0xa261b287a186a165619487b291628761a8216521a1866194a26191409130b287a186907271427042a821a27487645293769274929642a261) = box26365_11_gram11_run0 :=
  box26365_11_gram11_run0_eq

private def box26365_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram11_run0 0 0 2 4 (-131941142088590) false).map Grid.toRows)
private def box26365_11_gram11_left : Option (Grid 12) := box26365_11_gram11_leftRows.map Grid.ofRows
private theorem box26365_11_gram11_left_eq : splitChild? row26365Orientation.signs box26365_11_gram11_run0 0 0 2 4 (-131941142088590) false = box26365_11_gram11_left := by decide +kernel

private def box26365_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram11_run0 0 0 2 4 (-131941142088590) true).map Grid.toRows)
private def box26365_11_gram11_right : Option (Grid 12) := box26365_11_gram11_rightRows.map Grid.ofRows
private theorem box26365_11_gram11_right_eq : splitChild? row26365Orientation.signs box26365_11_gram11_run0 0 0 2 4 (-131941142088590) true = box26365_11_gram11_right := by decide +kernel

private def box26365_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram11_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_11_gram12_run0 : Option (Grid 12) := box26365_11_gram12_run0Rows.map Grid.ofRows
private theorem box26365_11_gram12_run0_eq : (box26365_11_gram11_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_11_gram12_run0 := by decide +kernel

private theorem box26365_11_gram12_run : box26365_11_gram11_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_11_gram12_run0 :=
  box26365_11_gram12_run0_eq

def box26365_11_gram12 : Tree 12 := .close 1 0x4120
private theorem box26365_11_gram12_checked : box26365_11_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram12_run (by decide +kernel)

private def box26365_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram11_right.bind (run row26365Orientation.signs 32 0x429774b6b4a6b674b472b681b281b287b4a6b1a6b1a5a16587b2b681b561b1a6b1a5b53265a1b681b321b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a26182617160b287a186a165619487b291627642714265a187618261a82171609140b287a1866194a274876487b27492916296427642714290426042a821))).map Grid.toRows)
private def box26365_11_gram13_run0 : Option (Grid 12) := box26365_11_gram13_run0Rows.map Grid.ofRows
private theorem box26365_11_gram13_run0_eq : (box26365_11_gram11_right.bind (run row26365Orientation.signs 32 0x429774b6b4a6b674b472b681b281b287b4a6b1a6b1a5a16587b2b681b561b1a6b1a5b53265a1b681b321b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a26182617160b287a186a165619487b291627642714265a187618261a82171609140b287a1866194a274876487b27492916296427642714290426042a821)) = box26365_11_gram13_run0 := by decide +kernel

private def box26365_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram13_run0.bind (run row26365Orientation.signs 32 0x429774b6b4a6b674b472b681b281b287b4a6b1a6b1a5a16587b2b681b561b1a6b1a5b53265a1b681b321b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a6a186b1a5a165619487b29162b53265a1))).map Grid.toRows)
private def box26365_11_gram13_run32 : Option (Grid 12) := box26365_11_gram13_run32Rows.map Grid.ofRows
private theorem box26365_11_gram13_run32_eq : (box26365_11_gram13_run0.bind (run row26365Orientation.signs 32 0x429774b6b4a6b674b472b681b281b287b4a6b1a6b1a5a16587b2b681b561b1a6b1a5b53265a1b681b321b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a6a186b1a5a165619487b29162b53265a1)) = box26365_11_gram13_run32 := by decide +kernel

private def box26365_11_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram13_run32.bind (run row26365Orientation.signs 9 0x429774b6b4a6b674b472b681b281b287b4a6))).map Grid.toRows)
private def box26365_11_gram13_run64 : Option (Grid 12) := box26365_11_gram13_run64Rows.map Grid.ofRows
private theorem box26365_11_gram13_run64_eq : (box26365_11_gram13_run32.bind (run row26365Orientation.signs 9 0x429774b6b4a6b674b472b681b281b287b4a6)) = box26365_11_gram13_run64 := by decide +kernel

private theorem box26365_11_gram13_run : box26365_11_gram11_right.bind (run row26365Orientation.signs 73 0x429774b6b4a6b674b472b681b281b287b4a6b1a6b1a5a16587b2b681b561b1a6b1a5b53265a1b681b321b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a26182617160b287a186a165619487b291627642714265a187618261a82171609140b287a1866194a274876487b27492916296427642714290426042a821) = box26365_11_gram13_run64 :=
  run_from_eq row26365Orientation.signs 32 41 0x429774b6b4a6b674b472b681b281b287b4a6b1a6b1a5a16587b2b681b561b1a6b1a5b53265a1b681b321b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a26182617160b287a186a165619487b291627642714265a187618261a82171609140b287a1866194a274876487b27492916296427642714290426042a821 box26365_11_gram13_run0_eq (run_from_eq row26365Orientation.signs 32 9 0x429774b6b4a6b674b472b681b281b287b4a6b1a6b1a5a16587b2b681b561b1a6b1a5b53265a1b681b321b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a6a186b1a5a165619487b29162b53265a1 box26365_11_gram13_run32_eq (box26365_11_gram13_run64_eq))

def box26365_11_gram13 : Tree 12 := .close 73 0x429774b6b4a6b674b472b681b281b287b4a6b1a6b1a5a16587b2b681b561b1a6b1a5b53265a1b681b321b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a26182617160b287a186a165619487b291627642714265a187618261a82171609140b287a1866194a274876487b27492916296427642714290426042a821
private theorem box26365_11_gram13_checked : box26365_11_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram13_run (by decide +kernel)

def box26365_11_gram11 : Tree 12 := .split 28 0xa261b287a186a165619487b291628761a8216521a1866194a26191409130b287a186907271427042a821a27487645293769274929642a261 2 4 (-131941142088590) box26365_11_gram12 box26365_11_gram13
private theorem box26365_11_gram11_checked : box26365_11_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram11_run box26365_11_gram11_left_eq box26365_11_gram11_right_eq box26365_11_gram12_checked box26365_11_gram13_checked

def box26365_11_gram7 : Tree 12 := .split 4 0x7120843232402140 2 9 (-196800792545669) box26365_11_gram8 box26365_11_gram11
private theorem box26365_11_gram7_checked : box26365_11_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram7_run box26365_11_gram7_left_eq box26365_11_gram7_right_eq box26365_11_gram8_checked box26365_11_gram11_checked

private theorem box26365_11_gram14_run : box26365_11_gram6_right.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram6_right :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram6_right

private def box26365_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram6_right 0 0 2 9 (-196800792545669) false).map Grid.toRows)
private def box26365_11_gram14_left : Option (Grid 12) := box26365_11_gram14_leftRows.map Grid.ofRows
private theorem box26365_11_gram14_left_eq : splitChild? row26365Orientation.signs box26365_11_gram6_right 0 0 2 9 (-196800792545669) false = box26365_11_gram14_left := by decide +kernel

private def box26365_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram6_right 0 0 2 9 (-196800792545669) true).map Grid.toRows)
private def box26365_11_gram14_right : Option (Grid 12) := box26365_11_gram14_rightRows.map Grid.ofRows
private theorem box26365_11_gram14_right_eq : splitChild? row26365Orientation.signs box26365_11_gram6_right 0 0 2 9 (-196800792545669) true = box26365_11_gram14_right := by decide +kernel

private def box26365_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram14_left.bind (run row26365Orientation.signs 4 0x90727042a2947492))).map Grid.toRows)
private def box26365_11_gram15_run0 : Option (Grid 12) := box26365_11_gram15_run0Rows.map Grid.ofRows
private theorem box26365_11_gram15_run0_eq : (box26365_11_gram14_left.bind (run row26365Orientation.signs 4 0x90727042a2947492)) = box26365_11_gram15_run0 := by decide +kernel

private theorem box26365_11_gram15_run : box26365_11_gram14_left.bind (run row26365Orientation.signs 4 0x90727042a2947492) = box26365_11_gram15_run0 :=
  box26365_11_gram15_run0_eq

private def box26365_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram15_run0 0 0 2 4 (-115851546014421) false).map Grid.toRows)
private def box26365_11_gram15_left : Option (Grid 12) := box26365_11_gram15_leftRows.map Grid.ofRows
private theorem box26365_11_gram15_left_eq : splitChild? row26365Orientation.signs box26365_11_gram15_run0 0 0 2 4 (-115851546014421) false = box26365_11_gram15_left := by decide +kernel

private def box26365_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram15_run0 0 0 2 4 (-115851546014421) true).map Grid.toRows)
private def box26365_11_gram15_right : Option (Grid 12) := box26365_11_gram15_rightRows.map Grid.ofRows
private theorem box26365_11_gram15_right_eq : splitChild? row26365Orientation.signs box26365_11_gram15_run0 0 0 2 4 (-115851546014421) true = box26365_11_gram15_right := by decide +kernel

private def box26365_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram15_left.bind (run row26365Orientation.signs 32 0x6581856185ba81a6a861b561b1a6b1a5a165b5a2b6a165a1b681a261b6a8b28781a6b1a5a16587b2b5a265a1a861a821b2878761a2618261a186a16571946194659387b2a82163409140b287a16591656094876465935293964276427142904260428432a26132402140))).map Grid.toRows)
private def box26365_11_gram16_run0 : Option (Grid 12) := box26365_11_gram16_run0Rows.map Grid.ofRows
private theorem box26365_11_gram16_run0_eq : (box26365_11_gram15_left.bind (run row26365Orientation.signs 32 0x6581856185ba81a6a861b561b1a6b1a5a165b5a2b6a165a1b681a261b6a8b28781a6b1a5a16587b2b5a265a1a861a821b2878761a2618261a186a16571946194659387b2a82163409140b287a16591656094876465935293964276427142904260428432a26132402140)) = box26365_11_gram16_run0 := by decide +kernel

private def box26365_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram16_run0.bind (run row26365Orientation.signs 21 0x6581856185ba81a6a861b561b1a6b1a5a165b5a2b6a165a1b681a261b6a8b28781a6b1a5a16587b2b5a2))).map Grid.toRows)
private def box26365_11_gram16_run32 : Option (Grid 12) := box26365_11_gram16_run32Rows.map Grid.ofRows
private theorem box26365_11_gram16_run32_eq : (box26365_11_gram16_run0.bind (run row26365Orientation.signs 21 0x6581856185ba81a6a861b561b1a6b1a5a165b5a2b6a165a1b681a261b6a8b28781a6b1a5a16587b2b5a2)) = box26365_11_gram16_run32 := by decide +kernel

private theorem box26365_11_gram16_run : box26365_11_gram15_left.bind (run row26365Orientation.signs 53 0x6581856185ba81a6a861b561b1a6b1a5a165b5a2b6a165a1b681a261b6a8b28781a6b1a5a16587b2b5a265a1a861a821b2878761a2618261a186a16571946194659387b2a82163409140b287a16591656094876465935293964276427142904260428432a26132402140) = box26365_11_gram16_run32 :=
  run_from_eq row26365Orientation.signs 32 21 0x6581856185ba81a6a861b561b1a6b1a5a165b5a2b6a165a1b681a261b6a8b28781a6b1a5a16587b2b5a265a1a861a821b2878761a2618261a186a16571946194659387b2a82163409140b287a16591656094876465935293964276427142904260428432a26132402140 box26365_11_gram16_run0_eq (box26365_11_gram16_run32_eq)

def box26365_11_gram16 : Tree 12 := .close 53 0x6581856185ba81a6a861b561b1a6b1a5a165b5a2b6a165a1b681a261b6a8b28781a6b1a5a16587b2b5a265a1a861a821b2878761a2618261a186a16571946194659387b2a82163409140b287a16591656094876465935293964276427142904260428432a26132402140
private theorem box26365_11_gram16_checked : box26365_11_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram16_run (by decide +kernel)

private def box26365_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram15_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b5a2b1827142813265a152a18761a26182615261324187212140b287b1a6a18661942194764271428761a8219140714091307130a165a2947364659374929642764290427042a261))).map Grid.toRows)
private def box26365_11_gram17_run0 : Option (Grid 12) := box26365_11_gram17_run0Rows.map Grid.ofRows
private theorem box26365_11_gram17_run0_eq : (box26365_11_gram15_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b5a2b1827142813265a152a18761a26182615261324187212140b287b1a6a18661942194764271428761a8219140714091307130a165a2947364659374929642764290427042a261)) = box26365_11_gram17_run0 := by decide +kernel

private def box26365_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram17_run0.bind (run row26365Orientation.signs 7 0x81b7b1a5a165b5a2b18271428132))).map Grid.toRows)
private def box26365_11_gram17_run32 : Option (Grid 12) := box26365_11_gram17_run32Rows.map Grid.ofRows
private theorem box26365_11_gram17_run32_eq : (box26365_11_gram17_run0.bind (run row26365Orientation.signs 7 0x81b7b1a5a165b5a2b18271428132)) = box26365_11_gram17_run32 := by decide +kernel

private theorem box26365_11_gram17_run : box26365_11_gram15_right.bind (run row26365Orientation.signs 39 0x81b7b1a5a165b5a2b1827142813265a152a18761a26182615261324187212140b287b1a6a18661942194764271428761a8219140714091307130a165a2947364659374929642764290427042a261) = box26365_11_gram17_run32 :=
  run_from_eq row26365Orientation.signs 32 7 0x81b7b1a5a165b5a2b1827142813265a152a18761a26182615261324187212140b287b1a6a18661942194764271428761a8219140714091307130a165a2947364659374929642764290427042a261 box26365_11_gram17_run0_eq (box26365_11_gram17_run32_eq)

def box26365_11_gram17 : Tree 12 := .close 39 0x81b7b1a5a165b5a2b1827142813265a152a18761a26182615261324187212140b287b1a6a18661942194764271428761a8219140714091307130a165a2947364659374929642764290427042a261
private theorem box26365_11_gram17_checked : box26365_11_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram17_run (by decide +kernel)

def box26365_11_gram15 : Tree 12 := .split 4 0x90727042a2947492 2 4 (-115851546014421) box26365_11_gram16 box26365_11_gram17
private theorem box26365_11_gram15_checked : box26365_11_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram15_run box26365_11_gram15_left_eq box26365_11_gram15_right_eq box26365_11_gram16_checked box26365_11_gram17_checked

private def box26365_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram14_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_11_gram18_run0 : Option (Grid 12) := box26365_11_gram18_run0Rows.map Grid.ofRows
private theorem box26365_11_gram18_run0_eq : (box26365_11_gram14_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_11_gram18_run0 := by decide +kernel

private theorem box26365_11_gram18_run : box26365_11_gram14_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_11_gram18_run0 :=
  box26365_11_gram18_run0_eq

private def box26365_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram18_run0 0 0 2 4 (-115851546014421) false).map Grid.toRows)
private def box26365_11_gram18_left : Option (Grid 12) := box26365_11_gram18_leftRows.map Grid.ofRows
private theorem box26365_11_gram18_left_eq : splitChild? row26365Orientation.signs box26365_11_gram18_run0 0 0 2 4 (-115851546014421) false = box26365_11_gram18_left := by decide +kernel

private def box26365_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram18_run0 0 0 2 4 (-115851546014421) true).map Grid.toRows)
private def box26365_11_gram18_right : Option (Grid 12) := box26365_11_gram18_rightRows.map Grid.ofRows
private theorem box26365_11_gram18_right_eq : splitChild? row26365Orientation.signs box26365_11_gram18_run0 0 0 2 4 (-115851546014421) true = box26365_11_gram18_right := by decide +kernel

private def box26365_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram18_left.bind (run row26365Orientation.signs 12 0xa186a821a2619130a186a274904260428432a82132402140))).map Grid.toRows)
private def box26365_11_gram19_run0 : Option (Grid 12) := box26365_11_gram19_run0Rows.map Grid.ofRows
private theorem box26365_11_gram19_run0_eq : (box26365_11_gram18_left.bind (run row26365Orientation.signs 12 0xa186a821a2619130a186a274904260428432a82132402140)) = box26365_11_gram19_run0 := by decide +kernel

private theorem box26365_11_gram19_run : box26365_11_gram18_left.bind (run row26365Orientation.signs 12 0xa186a821a2619130a186a274904260428432a82132402140) = box26365_11_gram19_run0 :=
  box26365_11_gram19_run0_eq

private def box26365_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram19_run0 0 0 2 9 (-191090631807650) false).map Grid.toRows)
private def box26365_11_gram19_left : Option (Grid 12) := box26365_11_gram19_leftRows.map Grid.ofRows
private theorem box26365_11_gram19_left_eq : splitChild? row26365Orientation.signs box26365_11_gram19_run0 0 0 2 9 (-191090631807650) false = box26365_11_gram19_left := by decide +kernel

private def box26365_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram19_run0 0 0 2 9 (-191090631807650) true).map Grid.toRows)
private def box26365_11_gram19_right : Option (Grid 12) := box26365_11_gram19_rightRows.map Grid.ofRows
private theorem box26365_11_gram19_right_eq : splitChild? row26365Orientation.signs box26365_11_gram19_run0 0 0 2 9 (-191090631807650) true = box26365_11_gram19_right := by decide +kernel

private def box26365_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram19_left.bind (run row26365Orientation.signs 32 0xb1a5b582b182b5328532813252a1b271a26182615261324153217140214085a6b1a681a67196a186b1a5a1656194219465935293b692b972916271427042b5325261a8219340634091406140b287a186a165639461946094a2748764659352937692749296429042a261))).map Grid.toRows)
private def box26365_11_gram20_run0 : Option (Grid 12) := box26365_11_gram20_run0Rows.map Grid.ofRows
private theorem box26365_11_gram20_run0_eq : (box26365_11_gram19_left.bind (run row26365Orientation.signs 32 0xb1a5b582b182b5328532813252a1b271a26182615261324153217140214085a6b1a681a67196a186b1a5a1656194219465935293b692b972916271427042b5325261a8219340634091406140b287a186a165639461946094a2748764659352937692749296429042a261)) = box26365_11_gram20_run0 := by decide +kernel

private def box26365_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram20_run0.bind (run row26365Orientation.signs 21 0xb1a5b582b182b5328532813252a1b271a26182615261324153217140214085a6b1a681a67196a186b1a5))).map Grid.toRows)
private def box26365_11_gram20_run32 : Option (Grid 12) := box26365_11_gram20_run32Rows.map Grid.ofRows
private theorem box26365_11_gram20_run32_eq : (box26365_11_gram20_run0.bind (run row26365Orientation.signs 21 0xb1a5b582b182b5328532813252a1b271a26182615261324153217140214085a6b1a681a67196a186b1a5)) = box26365_11_gram20_run32 := by decide +kernel

private theorem box26365_11_gram20_run : box26365_11_gram19_left.bind (run row26365Orientation.signs 53 0xb1a5b582b182b5328532813252a1b271a26182615261324153217140214085a6b1a681a67196a186b1a5a1656194219465935293b692b972916271427042b5325261a8219340634091406140b287a186a165639461946094a2748764659352937692749296429042a261) = box26365_11_gram20_run32 :=
  run_from_eq row26365Orientation.signs 32 21 0xb1a5b582b182b5328532813252a1b271a26182615261324153217140214085a6b1a681a67196a186b1a5a1656194219465935293b692b972916271427042b5325261a8219340634091406140b287a186a165639461946094a2748764659352937692749296429042a261 box26365_11_gram20_run0_eq (box26365_11_gram20_run32_eq)

def box26365_11_gram20 : Tree 12 := .close 53 0xb1a5b582b182b5328532813252a1b271a26182615261324153217140214085a6b1a681a67196a186b1a5a1656194219465935293b692b972916271427042b5325261a8219340634091406140b287a186a165639461946094a2748764659352937692749296429042a261
private theorem box26365_11_gram20_checked : box26365_11_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram20_run (by decide +kernel)

private def box26365_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram19_right.bind (run row26365Orientation.signs 32 0xb1a5a165b582b182b532813265a152a1b271a26132417140214082b785a6b1a6a186b1a5a1656194219491627042b532853265a1b671876191407140b287b1a67196a186b1a561947092714290427042a82191409130a276a16587646593529376927492907291629642a261))).map Grid.toRows)
private def box26365_11_gram21_run0 : Option (Grid 12) := box26365_11_gram21_run0Rows.map Grid.ofRows
private theorem box26365_11_gram21_run0_eq : (box26365_11_gram19_right.bind (run row26365Orientation.signs 32 0xb1a5a165b582b182b532813265a152a1b271a26132417140214082b785a6b1a6a186b1a5a1656194219491627042b532853265a1b671876191407140b287b1a67196a186b1a561947092714290427042a82191409130a276a16587646593529376927492907291629642a261)) = box26365_11_gram21_run0 := by decide +kernel

private def box26365_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram21_run0.bind (run row26365Orientation.signs 22 0xb1a5a165b582b182b532813265a152a1b271a26132417140214082b785a6b1a6a186b1a5a165619421949162))).map Grid.toRows)
private def box26365_11_gram21_run32 : Option (Grid 12) := box26365_11_gram21_run32Rows.map Grid.ofRows
private theorem box26365_11_gram21_run32_eq : (box26365_11_gram21_run0.bind (run row26365Orientation.signs 22 0xb1a5a165b582b182b532813265a152a1b271a26132417140214082b785a6b1a6a186b1a5a165619421949162)) = box26365_11_gram21_run32 := by decide +kernel

private theorem box26365_11_gram21_run : box26365_11_gram19_right.bind (run row26365Orientation.signs 54 0xb1a5a165b582b182b532813265a152a1b271a26132417140214082b785a6b1a6a186b1a5a1656194219491627042b532853265a1b671876191407140b287b1a67196a186b1a561947092714290427042a82191409130a276a16587646593529376927492907291629642a261) = box26365_11_gram21_run32 :=
  run_from_eq row26365Orientation.signs 32 22 0xb1a5a165b582b182b532813265a152a1b271a26132417140214082b785a6b1a6a186b1a5a1656194219491627042b532853265a1b671876191407140b287b1a67196a186b1a561947092714290427042a82191409130a276a16587646593529376927492907291629642a261 box26365_11_gram21_run0_eq (box26365_11_gram21_run32_eq)

def box26365_11_gram21 : Tree 12 := .close 54 0xb1a5a165b582b182b532813265a152a1b271a26132417140214082b785a6b1a6a186b1a5a1656194219491627042b532853265a1b671876191407140b287b1a67196a186b1a561947092714290427042a82191409130a276a16587646593529376927492907291629642a261
private theorem box26365_11_gram21_checked : box26365_11_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram21_run (by decide +kernel)

def box26365_11_gram19 : Tree 12 := .split 12 0xa186a821a2619130a186a274904260428432a82132402140 2 9 (-191090631807650) box26365_11_gram20 box26365_11_gram21
private theorem box26365_11_gram19_checked : box26365_11_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram19_run box26365_11_gram19_left_eq box26365_11_gram19_right_eq box26365_11_gram20_checked box26365_11_gram21_checked

private def box26365_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram18_right.bind (run row26365Orientation.signs 32 0x71b8b1a5a165b182b532813265a152a18761a26182615261324153212140b287b1a6a186619421748764529381438761a821762184609140714091307130a1656094a2747364a2646593749296427642714290427042))).map Grid.toRows)
private def box26365_11_gram22_run0 : Option (Grid 12) := box26365_11_gram22_run0Rows.map Grid.ofRows
private theorem box26365_11_gram22_run0_eq : (box26365_11_gram18_right.bind (run row26365Orientation.signs 32 0x71b8b1a5a165b182b532813265a152a18761a26182615261324153212140b287b1a6a186619421748764529381438761a821762184609140714091307130a1656094a2747364a2646593749296427642714290427042)) = box26365_11_gram22_run0 := by decide +kernel

private def box26365_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram22_run0.bind (run row26365Orientation.signs 11 0x71b8b1a5a165b182b532813265a152a18761a2618261))).map Grid.toRows)
private def box26365_11_gram22_run32 : Option (Grid 12) := box26365_11_gram22_run32Rows.map Grid.ofRows
private theorem box26365_11_gram22_run32_eq : (box26365_11_gram22_run0.bind (run row26365Orientation.signs 11 0x71b8b1a5a165b182b532813265a152a18761a2618261)) = box26365_11_gram22_run32 := by decide +kernel

private theorem box26365_11_gram22_run : box26365_11_gram18_right.bind (run row26365Orientation.signs 43 0x71b8b1a5a165b182b532813265a152a18761a26182615261324153212140b287b1a6a186619421748764529381438761a821762184609140714091307130a1656094a2747364a2646593749296427642714290427042) = box26365_11_gram22_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0x71b8b1a5a165b182b532813265a152a18761a26182615261324153212140b287b1a6a186619421748764529381438761a821762184609140714091307130a1656094a2747364a2646593749296427642714290427042 box26365_11_gram22_run0_eq (box26365_11_gram22_run32_eq)

def box26365_11_gram22 : Tree 12 := .close 43 0x71b8b1a5a165b182b532813265a152a18761a26182615261324153212140b287b1a6a186619421748764529381438761a821762184609140714091307130a1656094a2747364a2646593749296427642714290427042
private theorem box26365_11_gram22_checked : box26365_11_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram22_run (by decide +kernel)

def box26365_11_gram18 : Tree 12 := .split 3 0x907270427492 2 4 (-115851546014421) box26365_11_gram19 box26365_11_gram22
private theorem box26365_11_gram18_checked : box26365_11_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram18_run box26365_11_gram18_left_eq box26365_11_gram18_right_eq box26365_11_gram19_checked box26365_11_gram22_checked

def box26365_11_gram14 : Tree 12 := .split 0 0x0 2 9 (-196800792545669) box26365_11_gram15 box26365_11_gram18
private theorem box26365_11_gram14_checked : box26365_11_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram14_run box26365_11_gram14_left_eq box26365_11_gram14_right_eq box26365_11_gram15_checked box26365_11_gram18_checked

def box26365_11_gram6 : Tree 12 := .split 0 0x0 2 4 (-123896344051505) box26365_11_gram7 box26365_11_gram14
theorem box26365_11_gram6_checked : box26365_11_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram6_run box26365_11_gram6_left_eq box26365_11_gram6_right_eq box26365_11_gram7_checked box26365_11_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
