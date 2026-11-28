module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

/-! # Gram checks for row 26365 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_12_gram6_run : box26365_12_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram5_left

private def box26365_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram5_left 0 0 2 4 (-123152357067096) false).map Grid.toRows)
private def box26365_12_gram6_left : Option (Grid 12) := box26365_12_gram6_leftRows.map Grid.ofRows
private theorem box26365_12_gram6_left_eq : splitChild? row26365Orientation.signs box26365_12_gram5_left 0 0 2 4 (-123152357067096) false = box26365_12_gram6_left := by decide +kernel

private def box26365_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram5_left 0 0 2 4 (-123152357067096) true).map Grid.toRows)
private def box26365_12_gram6_right : Option (Grid 12) := box26365_12_gram6_rightRows.map Grid.ofRows
private theorem box26365_12_gram6_right_eq : splitChild? row26365Orientation.signs box26365_12_gram5_left 0 0 2 4 (-123152357067096) true = box26365_12_gram6_right := by decide +kernel

private theorem box26365_12_gram7_run : box26365_12_gram6_left.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram6_left :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram6_left

private def box26365_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram6_left 0 0 2 9 (-197215400650879) false).map Grid.toRows)
private def box26365_12_gram7_left : Option (Grid 12) := box26365_12_gram7_leftRows.map Grid.ofRows
private theorem box26365_12_gram7_left_eq : splitChild? row26365Orientation.signs box26365_12_gram6_left 0 0 2 9 (-197215400650879) false = box26365_12_gram7_left := by decide +kernel

private def box26365_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram6_left 0 0 2 9 (-197215400650879) true).map Grid.toRows)
private def box26365_12_gram7_right : Option (Grid 12) := box26365_12_gram7_rightRows.map Grid.ofRows
private theorem box26365_12_gram7_right_eq : splitChild? row26365Orientation.signs box26365_12_gram6_left 0 0 2 9 (-197215400650879) true = box26365_12_gram7_right := by decide +kernel

private def box26365_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram7_left.bind (run row26365Orientation.signs 4 0x9072704252937492))).map Grid.toRows)
private def box26365_12_gram8_run0 : Option (Grid 12) := box26365_12_gram8_run0Rows.map Grid.ofRows
private theorem box26365_12_gram8_run0_eq : (box26365_12_gram7_left.bind (run row26365Orientation.signs 4 0x9072704252937492)) = box26365_12_gram8_run0 := by decide +kernel

private theorem box26365_12_gram8_run : box26365_12_gram7_left.bind (run row26365Orientation.signs 4 0x9072704252937492) = box26365_12_gram8_run0 :=
  box26365_12_gram8_run0_eq

private def box26365_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram8_run0 0 0 2 4 (-131015488189820) false).map Grid.toRows)
private def box26365_12_gram8_left : Option (Grid 12) := box26365_12_gram8_leftRows.map Grid.ofRows
private theorem box26365_12_gram8_left_eq : splitChild? row26365Orientation.signs box26365_12_gram8_run0 0 0 2 4 (-131015488189820) false = box26365_12_gram8_left := by decide +kernel

private def box26365_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram8_run0 0 0 2 4 (-131015488189820) true).map Grid.toRows)
private def box26365_12_gram8_right : Option (Grid 12) := box26365_12_gram8_rightRows.map Grid.ofRows
private theorem box26365_12_gram8_right_eq : splitChild? row26365Orientation.signs box26365_12_gram8_run0 0 0 2 4 (-131015488189820) true = box26365_12_gram8_right := by decide +kernel

private def box26365_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram8_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_12_gram9_run0 : Option (Grid 12) := box26365_12_gram9_run0Rows.map Grid.ofRows
private theorem box26365_12_gram9_run0_eq : (box26365_12_gram8_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_12_gram9_run0 := by decide +kernel

private theorem box26365_12_gram9_run : box26365_12_gram8_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_12_gram9_run0 :=
  box26365_12_gram9_run0_eq

def box26365_12_gram9 : Tree 12 := .close 1 0x4120
private theorem box26365_12_gram9_checked : box26365_12_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram9_run (by decide +kernel)

private def box26365_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram8_right.bind (run row26365Orientation.signs 32 0xb4a6b476b674b472b681b281b4a6b1a6b1a5a165b53265a1b681b321b6a8b287b1a5a16587b2b5a2b38265a1a861a821b287a16587b265a18761a2618261526171607130b287b1a6a186619487647364529387b276427142a82193409140b287a1659165a27487647492964276429042604284326521632132402140))).map Grid.toRows)
private def box26365_12_gram10_run0 : Option (Grid 12) := box26365_12_gram10_run0Rows.map Grid.ofRows
private theorem box26365_12_gram10_run0_eq : (box26365_12_gram8_right.bind (run row26365Orientation.signs 32 0xb4a6b476b674b472b681b281b4a6b1a6b1a5a165b53265a1b681b321b6a8b287b1a5a16587b2b5a2b38265a1a861a821b287a16587b265a18761a2618261526171607130b287b1a6a186619487647364529387b276427142a82193409140b287a1659165a27487647492964276429042604284326521632132402140)) = box26365_12_gram10_run0 := by decide +kernel

private def box26365_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram10_run0.bind (run row26365Orientation.signs 30 0xb4a6b476b674b472b681b281b4a6b1a6b1a5a165b53265a1b681b321b6a8b287b1a5a16587b2b5a2b38265a1a861a821b287a16587b265a18761a261))).map Grid.toRows)
private def box26365_12_gram10_run32 : Option (Grid 12) := box26365_12_gram10_run32Rows.map Grid.ofRows
private theorem box26365_12_gram10_run32_eq : (box26365_12_gram10_run0.bind (run row26365Orientation.signs 30 0xb4a6b476b674b472b681b281b4a6b1a6b1a5a165b53265a1b681b321b6a8b287b1a5a16587b2b5a2b38265a1a861a821b287a16587b265a18761a261)) = box26365_12_gram10_run32 := by decide +kernel

private theorem box26365_12_gram10_run : box26365_12_gram8_right.bind (run row26365Orientation.signs 62 0xb4a6b476b674b472b681b281b4a6b1a6b1a5a165b53265a1b681b321b6a8b287b1a5a16587b2b5a2b38265a1a861a821b287a16587b265a18761a2618261526171607130b287b1a6a186619487647364529387b276427142a82193409140b287a1659165a27487647492964276429042604284326521632132402140) = box26365_12_gram10_run32 :=
  run_from_eq row26365Orientation.signs 32 30 0xb4a6b476b674b472b681b281b4a6b1a6b1a5a165b53265a1b681b321b6a8b287b1a5a16587b2b5a2b38265a1a861a821b287a16587b265a18761a2618261526171607130b287b1a6a186619487647364529387b276427142a82193409140b287a1659165a27487647492964276429042604284326521632132402140 box26365_12_gram10_run0_eq (box26365_12_gram10_run32_eq)

def box26365_12_gram10 : Tree 12 := .close 62 0xb4a6b476b674b472b681b281b4a6b1a6b1a5a165b53265a1b681b321b6a8b287b1a5a16587b2b5a2b38265a1a861a821b287a16587b265a18761a2618261526171607130b287b1a6a186619487647364529387b276427142a82193409140b287a1659165a27487647492964276429042604284326521632132402140
private theorem box26365_12_gram10_checked : box26365_12_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram10_run (by decide +kernel)

def box26365_12_gram8 : Tree 12 := .split 4 0x9072704252937492 2 4 (-131015488189820) box26365_12_gram9 box26365_12_gram10
private theorem box26365_12_gram8_checked : box26365_12_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram8_run box26365_12_gram8_left_eq box26365_12_gram8_right_eq box26365_12_gram9_checked box26365_12_gram10_checked

private def box26365_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram7_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_12_gram11_run0 : Option (Grid 12) := box26365_12_gram11_run0Rows.map Grid.ofRows
private theorem box26365_12_gram11_run0_eq : (box26365_12_gram7_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_12_gram11_run0 := by decide +kernel

private theorem box26365_12_gram11_run : box26365_12_gram7_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_12_gram11_run0 :=
  box26365_12_gram11_run0_eq

private def box26365_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram11_run0 0 0 2 4 (-131015488189820) false).map Grid.toRows)
private def box26365_12_gram11_left : Option (Grid 12) := box26365_12_gram11_leftRows.map Grid.ofRows
private theorem box26365_12_gram11_left_eq : splitChild? row26365Orientation.signs box26365_12_gram11_run0 0 0 2 4 (-131015488189820) false = box26365_12_gram11_left := by decide +kernel

private def box26365_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram11_run0 0 0 2 4 (-131015488189820) true).map Grid.toRows)
private def box26365_12_gram11_right : Option (Grid 12) := box26365_12_gram11_rightRows.map Grid.ofRows
private theorem box26365_12_gram11_right_eq : splitChild? row26365Orientation.signs box26365_12_gram11_run0 0 0 2 4 (-131015488189820) true = box26365_12_gram11_right := by decide +kernel

private def box26365_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram11_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_12_gram12_run0 : Option (Grid 12) := box26365_12_gram12_run0Rows.map Grid.ofRows
private theorem box26365_12_gram12_run0_eq : (box26365_12_gram11_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_12_gram12_run0 := by decide +kernel

private theorem box26365_12_gram12_run : box26365_12_gram11_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_12_gram12_run0 :=
  box26365_12_gram12_run0_eq

def box26365_12_gram12 : Tree 12 := .close 1 0x4120
private theorem box26365_12_gram12_checked : box26365_12_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram12_run (by decide +kernel)

private def box26365_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram11_right.bind (run row26365Orientation.signs 32 0xb486b476b674b472b681b28184bab287b4a6b1a6b1a5a16587b2b47265a1b681b561b1a6b1a5a16565a1b681b521b1a6b681b6a8b287b1a5a16587b2b53265a1a8618261a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a2617160b287a16587b265a187618261b287a186a165619487b2916265a187618261a8217160b287a186a1657194619476427142a821652191409130a27487645293749296427642904260428432a26132402140))).map Grid.toRows)
private def box26365_12_gram13_run0 : Option (Grid 12) := box26365_12_gram13_run0Rows.map Grid.ofRows
private theorem box26365_12_gram13_run0_eq : (box26365_12_gram11_right.bind (run row26365Orientation.signs 32 0xb486b476b674b472b681b28184bab287b4a6b1a6b1a5a16587b2b47265a1b681b561b1a6b1a5a16565a1b681b521b1a6b681b6a8b287b1a5a16587b2b53265a1a8618261a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a2617160b287a16587b265a187618261b287a186a165619487b2916265a187618261a8217160b287a186a1657194619476427142a821652191409130a27487645293749296427642904260428432a26132402140)) = box26365_12_gram13_run0 := by decide +kernel

private def box26365_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram13_run0.bind (run row26365Orientation.signs 32 0xb486b476b674b472b681b28184bab287b4a6b1a6b1a5a16587b2b47265a1b681b561b1a6b1a5a16565a1b681b521b1a6b681b6a8b287b1a5a16587b2b53265a1a8618261a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a2617160b287a16587b265a187618261b287a186))).map Grid.toRows)
private def box26365_12_gram13_run32 : Option (Grid 12) := box26365_12_gram13_run32Rows.map Grid.ofRows
private theorem box26365_12_gram13_run32_eq : (box26365_12_gram13_run0.bind (run row26365Orientation.signs 32 0xb486b476b674b472b681b28184bab287b4a6b1a6b1a5a16587b2b47265a1b681b561b1a6b1a5a16565a1b681b521b1a6b681b6a8b287b1a5a16587b2b53265a1a8618261a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a2617160b287a16587b265a187618261b287a186)) = box26365_12_gram13_run32 := by decide +kernel

private def box26365_12_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram13_run32.bind (run row26365Orientation.signs 25 0xb486b476b674b472b681b28184bab287b4a6b1a6b1a5a16587b2b47265a1b681b561b1a6b1a5a16565a1b681b521b1a6b681))).map Grid.toRows)
private def box26365_12_gram13_run64 : Option (Grid 12) := box26365_12_gram13_run64Rows.map Grid.ofRows
private theorem box26365_12_gram13_run64_eq : (box26365_12_gram13_run32.bind (run row26365Orientation.signs 25 0xb486b476b674b472b681b28184bab287b4a6b1a6b1a5a16587b2b47265a1b681b561b1a6b1a5a16565a1b681b521b1a6b681)) = box26365_12_gram13_run64 := by decide +kernel

private theorem box26365_12_gram13_run : box26365_12_gram11_right.bind (run row26365Orientation.signs 89 0xb486b476b674b472b681b28184bab287b4a6b1a6b1a5a16587b2b47265a1b681b561b1a6b1a5a16565a1b681b521b1a6b681b6a8b287b1a5a16587b2b53265a1a8618261a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a2617160b287a16587b265a187618261b287a186a165619487b2916265a187618261a8217160b287a186a1657194619476427142a821652191409130a27487645293749296427642904260428432a26132402140) = box26365_12_gram13_run64 :=
  run_from_eq row26365Orientation.signs 32 57 0xb486b476b674b472b681b28184bab287b4a6b1a6b1a5a16587b2b47265a1b681b561b1a6b1a5a16565a1b681b521b1a6b681b6a8b287b1a5a16587b2b53265a1a8618261a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a2617160b287a16587b265a187618261b287a186a165619487b2916265a187618261a8217160b287a186a1657194619476427142a821652191409130a27487645293749296427642904260428432a26132402140 box26365_12_gram13_run0_eq (run_from_eq row26365Orientation.signs 32 25 0xb486b476b674b472b681b28184bab287b4a6b1a6b1a5a16587b2b47265a1b681b561b1a6b1a5a16565a1b681b521b1a6b681b6a8b287b1a5a16587b2b53265a1a8618261a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a2617160b287a16587b265a187618261b287a186 box26365_12_gram13_run32_eq (box26365_12_gram13_run64_eq))

def box26365_12_gram13 : Tree 12 := .close 89 0xb486b476b674b472b681b28184bab287b4a6b1a6b1a5a16587b2b47265a1b681b561b1a6b1a5a16565a1b681b521b1a6b681b6a8b287b1a5a16587b2b53265a1a8618261a821b321b287b1a6a186b1a5a165619487b29162b53265a18761a2617160b287a16587b265a187618261b287a186a165619487b2916265a187618261a8217160b287a186a1657194619476427142a821652191409130a27487645293749296427642904260428432a26132402140
private theorem box26365_12_gram13_checked : box26365_12_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram13_run (by decide +kernel)

def box26365_12_gram11 : Tree 12 := .split 3 0x907270427492 2 4 (-131015488189820) box26365_12_gram12 box26365_12_gram13
private theorem box26365_12_gram11_checked : box26365_12_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram11_run box26365_12_gram11_left_eq box26365_12_gram11_right_eq box26365_12_gram12_checked box26365_12_gram13_checked

def box26365_12_gram7 : Tree 12 := .split 0 0x0 2 9 (-197215400650879) box26365_12_gram8 box26365_12_gram11
private theorem box26365_12_gram7_checked : box26365_12_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram7_run box26365_12_gram7_left_eq box26365_12_gram7_right_eq box26365_12_gram8_checked box26365_12_gram11_checked

private def box26365_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram6_right.bind (run row26365Orientation.signs 1 0x6042))).map Grid.toRows)
private def box26365_12_gram14_run0 : Option (Grid 12) := box26365_12_gram14_run0Rows.map Grid.ofRows
private theorem box26365_12_gram14_run0_eq : (box26365_12_gram6_right.bind (run row26365Orientation.signs 1 0x6042)) = box26365_12_gram14_run0 := by decide +kernel

private theorem box26365_12_gram14_run : box26365_12_gram6_right.bind (run row26365Orientation.signs 1 0x6042) = box26365_12_gram14_run0 :=
  box26365_12_gram14_run0_eq

private def box26365_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram14_run0 0 0 2 9 (-197215400650879) false).map Grid.toRows)
private def box26365_12_gram14_left : Option (Grid 12) := box26365_12_gram14_leftRows.map Grid.ofRows
private theorem box26365_12_gram14_left_eq : splitChild? row26365Orientation.signs box26365_12_gram14_run0 0 0 2 9 (-197215400650879) false = box26365_12_gram14_left := by decide +kernel

private def box26365_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram14_run0 0 0 2 9 (-197215400650879) true).map Grid.toRows)
private def box26365_12_gram14_right : Option (Grid 12) := box26365_12_gram14_rightRows.map Grid.ofRows
private theorem box26365_12_gram14_right_eq : splitChild? row26365Orientation.signs box26365_12_gram14_run0 0 0 2 9 (-197215400650879) true = box26365_12_gram14_right := by decide +kernel

private def box26365_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram14_left.bind (run row26365Orientation.signs 32 0xa82187b2a261b287a18687b2a821b287a16591656194659387b26381a261b287a18691656194659387b26381a8216340b287a186a16591656194609465939072635287427042a821a1659165a2946593529374929642))).map Grid.toRows)
private def box26365_12_gram15_run0 : Option (Grid 12) := box26365_12_gram15_run0Rows.map Grid.ofRows
private theorem box26365_12_gram15_run0_eq : (box26365_12_gram14_left.bind (run row26365Orientation.signs 32 0xa82187b2a261b287a18687b2a821b287a16591656194659387b26381a261b287a18691656194659387b26381a8216340b287a186a16591656194609465939072635287427042a821a1659165a2946593529374929642)) = box26365_12_gram15_run0 := by decide +kernel

private def box26365_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram15_run0.bind (run row26365Orientation.signs 11 0xa82187b2a261b287a18687b2a821b287a16591656194))).map Grid.toRows)
private def box26365_12_gram15_run32 : Option (Grid 12) := box26365_12_gram15_run32Rows.map Grid.ofRows
private theorem box26365_12_gram15_run32_eq : (box26365_12_gram15_run0.bind (run row26365Orientation.signs 11 0xa82187b2a261b287a18687b2a821b287a16591656194)) = box26365_12_gram15_run32 := by decide +kernel

private theorem box26365_12_gram15_run : box26365_12_gram14_left.bind (run row26365Orientation.signs 43 0xa82187b2a261b287a18687b2a821b287a16591656194659387b26381a261b287a18691656194659387b26381a8216340b287a186a16591656194609465939072635287427042a821a1659165a2946593529374929642) = box26365_12_gram15_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0xa82187b2a261b287a18687b2a821b287a16591656194659387b26381a261b287a18691656194659387b26381a8216340b287a186a16591656194609465939072635287427042a821a1659165a2946593529374929642 box26365_12_gram15_run0_eq (box26365_12_gram15_run32_eq)

private def box26365_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram15_run32 0 0 2 4 (-115289225944372) false).map Grid.toRows)
private def box26365_12_gram15_left : Option (Grid 12) := box26365_12_gram15_leftRows.map Grid.ofRows
private theorem box26365_12_gram15_left_eq : splitChild? row26365Orientation.signs box26365_12_gram15_run32 0 0 2 4 (-115289225944372) false = box26365_12_gram15_left := by decide +kernel

private def box26365_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram15_run32 0 0 2 4 (-115289225944372) true).map Grid.toRows)
private def box26365_12_gram15_right : Option (Grid 12) := box26365_12_gram15_rightRows.map Grid.ofRows
private theorem box26365_12_gram15_right_eq : splitChild? row26365Orientation.signs box26365_12_gram15_run32 0 0 2 4 (-115289225944372) true = box26365_12_gram15_right := by decide +kernel

private def box26365_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram15_left.bind (run row26365Orientation.signs 26 0x6581856185baa861b561b1a681a6a16565a1b681b6a881a6a861a821b1a5a165b5a265a1a261a1866194a8219140964290422140))).map Grid.toRows)
private def box26365_12_gram16_run0 : Option (Grid 12) := box26365_12_gram16_run0Rows.map Grid.ofRows
private theorem box26365_12_gram16_run0_eq : (box26365_12_gram15_left.bind (run row26365Orientation.signs 26 0x6581856185baa861b561b1a681a6a16565a1b681b6a881a6a861a821b1a5a165b5a265a1a261a1866194a8219140964290422140)) = box26365_12_gram16_run0 := by decide +kernel

private theorem box26365_12_gram16_run : box26365_12_gram15_left.bind (run row26365Orientation.signs 26 0x6581856185baa861b561b1a681a6a16565a1b681b6a881a6a861a821b1a5a165b5a265a1a261a1866194a8219140964290422140) = box26365_12_gram16_run0 :=
  box26365_12_gram16_run0_eq

def box26365_12_gram16 : Tree 12 := .close 26 0x6581856185baa861b561b1a681a6a16565a1b681b6a881a6a861a821b1a5a165b5a265a1a261a1866194a8219140964290422140
private theorem box26365_12_gram16_checked : box26365_12_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram16_run (by decide +kernel)

private def box26365_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram15_right.bind (run row26365Orientation.signs 32 0xb186b1a5a1656194b674b683b483b563b682b382b472b3729142b6a165a1b28182613241632153218460734063402140b287b1a681a6a186b1a5a1656194219465935293b5a276427042604263818761a2615261a8217621216093406340914071407120b287a186a29461946094736474928742964276427142904270426042))).map Grid.toRows)
private def box26365_12_gram17_run0 : Option (Grid 12) := box26365_12_gram17_run0Rows.map Grid.ofRows
private theorem box26365_12_gram17_run0_eq : (box26365_12_gram15_right.bind (run row26365Orientation.signs 32 0xb186b1a5a1656194b674b683b483b563b682b382b472b3729142b6a165a1b28182613241632153218460734063402140b287b1a681a6a186b1a5a1656194219465935293b5a276427042604263818761a2615261a8217621216093406340914071407120b287a186a29461946094736474928742964276427142904270426042)) = box26365_12_gram17_run0 := by decide +kernel

private def box26365_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram17_run0.bind (run row26365Orientation.signs 32 0xb186b1a5a1656194b674b683b483b563b682b382b472b3729142b6a165a1b28182613241632153218460734063402140b287b1a681a6a186b1a5a16561942194))).map Grid.toRows)
private def box26365_12_gram17_run32 : Option (Grid 12) := box26365_12_gram17_run32Rows.map Grid.ofRows
private theorem box26365_12_gram17_run32_eq : (box26365_12_gram17_run0.bind (run row26365Orientation.signs 32 0xb186b1a5a1656194b674b683b483b563b682b382b472b3729142b6a165a1b28182613241632153218460734063402140b287b1a681a6a186b1a5a16561942194)) = box26365_12_gram17_run32 := by decide +kernel

private theorem box26365_12_gram17_run : box26365_12_gram15_right.bind (run row26365Orientation.signs 64 0xb186b1a5a1656194b674b683b483b563b682b382b472b3729142b6a165a1b28182613241632153218460734063402140b287b1a681a6a186b1a5a1656194219465935293b5a276427042604263818761a2615261a8217621216093406340914071407120b287a186a29461946094736474928742964276427142904270426042) = box26365_12_gram17_run32 :=
  run_from_eq row26365Orientation.signs 32 32 0xb186b1a5a1656194b674b683b483b563b682b382b472b3729142b6a165a1b28182613241632153218460734063402140b287b1a681a6a186b1a5a1656194219465935293b5a276427042604263818761a2615261a8217621216093406340914071407120b287a186a29461946094736474928742964276427142904270426042 box26365_12_gram17_run0_eq (box26365_12_gram17_run32_eq)

def box26365_12_gram17 : Tree 12 := .close 64 0xb186b1a5a1656194b674b683b483b563b682b382b472b3729142b6a165a1b28182613241632153218460734063402140b287b1a681a6a186b1a5a1656194219465935293b5a276427042604263818761a2615261a8217621216093406340914071407120b287a186a29461946094736474928742964276427142904270426042
private theorem box26365_12_gram17_checked : box26365_12_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram17_run (by decide +kernel)

def box26365_12_gram15 : Tree 12 := .split 43 0xa82187b2a261b287a18687b2a821b287a16591656194659387b26381a261b287a18691656194659387b26381a8216340b287a186a16591656194609465939072635287427042a821a1659165a2946593529374929642 2 4 (-115289225944372) box26365_12_gram16 box26365_12_gram17
private theorem box26365_12_gram15_checked : box26365_12_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram15_run box26365_12_gram15_left_eq box26365_12_gram15_right_eq box26365_12_gram16_checked box26365_12_gram17_checked

private def box26365_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram14_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_12_gram18_run0 : Option (Grid 12) := box26365_12_gram18_run0Rows.map Grid.ofRows
private theorem box26365_12_gram18_run0_eq : (box26365_12_gram14_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_12_gram18_run0 := by decide +kernel

private theorem box26365_12_gram18_run : box26365_12_gram14_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_12_gram18_run0 :=
  box26365_12_gram18_run0_eq

private def box26365_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram18_run0 0 0 2 4 (-115289225944372) false).map Grid.toRows)
private def box26365_12_gram18_left : Option (Grid 12) := box26365_12_gram18_leftRows.map Grid.ofRows
private theorem box26365_12_gram18_left_eq : splitChild? row26365Orientation.signs box26365_12_gram18_run0 0 0 2 4 (-115289225944372) false = box26365_12_gram18_left := by decide +kernel

private def box26365_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram18_run0 0 0 2 4 (-115289225944372) true).map Grid.toRows)
private def box26365_12_gram18_right : Option (Grid 12) := box26365_12_gram18_rightRows.map Grid.ofRows
private theorem box26365_12_gram18_right_eq : splitChild? row26365Orientation.signs box26365_12_gram18_run0 0 0 2 4 (-115289225944372) true = box26365_12_gram18_right := by decide +kernel

private def box26365_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram18_left.bind (run row26365Orientation.signs 3 0x904232402140))).map Grid.toRows)
private def box26365_12_gram19_run0 : Option (Grid 12) := box26365_12_gram19_run0Rows.map Grid.ofRows
private theorem box26365_12_gram19_run0_eq : (box26365_12_gram18_left.bind (run row26365Orientation.signs 3 0x904232402140)) = box26365_12_gram19_run0 := by decide +kernel

private theorem box26365_12_gram19_run : box26365_12_gram18_left.bind (run row26365Orientation.signs 3 0x904232402140) = box26365_12_gram19_run0 :=
  box26365_12_gram19_run0_eq

private def box26365_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram19_run0 0 0 2 9 (-191527826011999) false).map Grid.toRows)
private def box26365_12_gram19_left : Option (Grid 12) := box26365_12_gram19_leftRows.map Grid.ofRows
private theorem box26365_12_gram19_left_eq : splitChild? row26365Orientation.signs box26365_12_gram19_run0 0 0 2 9 (-191527826011999) false = box26365_12_gram19_left := by decide +kernel

private def box26365_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram19_run0 0 0 2 9 (-191527826011999) true).map Grid.toRows)
private def box26365_12_gram19_right : Option (Grid 12) := box26365_12_gram19_rightRows.map Grid.ofRows
private theorem box26365_12_gram19_right_eq : splitChild? row26365Orientation.signs box26365_12_gram19_run0 0 0 2 9 (-191527826011999) true = box26365_12_gram19_right := by decide +kernel

private def box26365_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram19_left.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b1827142b532813265a152a18761a2618261526132418721532171402140b287b1a681a67196a186a1656194219487646593529371427042a82184609340634091409130a1656094a274659376927492709296429042a261))).map Grid.toRows)
private def box26365_12_gram20_run0 : Option (Grid 12) := box26365_12_gram20_run0Rows.map Grid.ofRows
private theorem box26365_12_gram20_run0_eq : (box26365_12_gram19_left.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b1827142b532813265a152a18761a2618261526132418721532171402140b287b1a681a67196a186a1656194219487646593529371427042a82184609340634091409130a1656094a274659376927492709296429042a261)) = box26365_12_gram20_run0 := by decide +kernel

private def box26365_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram20_run0.bind (run row26365Orientation.signs 15 0x81b7b1a5a165b1827142b532813265a152a18761a2618261526132418721))).map Grid.toRows)
private def box26365_12_gram20_run32 : Option (Grid 12) := box26365_12_gram20_run32Rows.map Grid.ofRows
private theorem box26365_12_gram20_run32_eq : (box26365_12_gram20_run0.bind (run row26365Orientation.signs 15 0x81b7b1a5a165b1827142b532813265a152a18761a2618261526132418721)) = box26365_12_gram20_run32 := by decide +kernel

private theorem box26365_12_gram20_run : box26365_12_gram19_left.bind (run row26365Orientation.signs 47 0x81b7b1a5a165b1827142b532813265a152a18761a2618261526132418721532171402140b287b1a681a67196a186a1656194219487646593529371427042a82184609340634091409130a1656094a274659376927492709296429042a261) = box26365_12_gram20_run32 :=
  run_from_eq row26365Orientation.signs 32 15 0x81b7b1a5a165b1827142b532813265a152a18761a2618261526132418721532171402140b287b1a681a67196a186a1656194219487646593529371427042a82184609340634091409130a1656094a274659376927492709296429042a261 box26365_12_gram20_run0_eq (box26365_12_gram20_run32_eq)

def box26365_12_gram20 : Tree 12 := .close 47 0x81b7b1a5a165b1827142b532813265a152a18761a2618261526132418721532171402140b287b1a681a67196a186a1656194219487646593529371427042a82184609340634091409130a1656094a274659376927492709296429042a261
private theorem box26365_12_gram20_checked : box26365_12_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram20_run (by decide +kernel)

private def box26365_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram19_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a16587b2b1827142b532813265a152a18761a2618261532171402140b287b1a681a6a186a16561942194876452939162704265a18761a8218460934091407140a186a165719461946094659370929072714290427042a82191409130a27676927492907291629642a261))).map Grid.toRows)
private def box26365_12_gram21_run0 : Option (Grid 12) := box26365_12_gram21_run0Rows.map Grid.ofRows
private theorem box26365_12_gram21_run0_eq : (box26365_12_gram19_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a16587b2b1827142b532813265a152a18761a2618261532171402140b287b1a681a6a186a16561942194876452939162704265a18761a8218460934091407140a186a165719461946094659370929072714290427042a82191409130a27676927492907291629642a261)) = box26365_12_gram21_run0 := by decide +kernel

private def box26365_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram21_run0.bind (run row26365Orientation.signs 23 0x81b7b1a5a16587b2b1827142b532813265a152a18761a2618261532171402140b287b1a681a6a186a16561942194))).map Grid.toRows)
private def box26365_12_gram21_run32 : Option (Grid 12) := box26365_12_gram21_run32Rows.map Grid.ofRows
private theorem box26365_12_gram21_run32_eq : (box26365_12_gram21_run0.bind (run row26365Orientation.signs 23 0x81b7b1a5a16587b2b1827142b532813265a152a18761a2618261532171402140b287b1a681a6a186a16561942194)) = box26365_12_gram21_run32 := by decide +kernel

private theorem box26365_12_gram21_run : box26365_12_gram19_right.bind (run row26365Orientation.signs 55 0x81b7b1a5a16587b2b1827142b532813265a152a18761a2618261532171402140b287b1a681a6a186a16561942194876452939162704265a18761a8218460934091407140a186a165719461946094659370929072714290427042a82191409130a27676927492907291629642a261) = box26365_12_gram21_run32 :=
  run_from_eq row26365Orientation.signs 32 23 0x81b7b1a5a16587b2b1827142b532813265a152a18761a2618261532171402140b287b1a681a6a186a16561942194876452939162704265a18761a8218460934091407140a186a165719461946094659370929072714290427042a82191409130a27676927492907291629642a261 box26365_12_gram21_run0_eq (box26365_12_gram21_run32_eq)

def box26365_12_gram21 : Tree 12 := .close 55 0x81b7b1a5a16587b2b1827142b532813265a152a18761a2618261532171402140b287b1a681a6a186a16561942194876452939162704265a18761a8218460934091407140a186a165719461946094659370929072714290427042a82191409130a27676927492907291629642a261
private theorem box26365_12_gram21_checked : box26365_12_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram21_run (by decide +kernel)

def box26365_12_gram19 : Tree 12 := .split 3 0x904232402140 2 9 (-191527826011999) box26365_12_gram20 box26365_12_gram21
private theorem box26365_12_gram19_checked : box26365_12_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram19_run box26365_12_gram19_left_eq box26365_12_gram19_right_eq box26365_12_gram20_checked box26365_12_gram21_checked

private def box26365_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram18_right.bind (run row26365Orientation.signs 32 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b682b3827142b532813265a152a18761a261826152613241a82153212140b287a186a16561942194876465935293a82176218460934063409140714091307130a1656094a2747364a264659374929642764290427042))).map Grid.toRows)
private def box26365_12_gram22_run0 : Option (Grid 12) := box26365_12_gram22_run0Rows.map Grid.ofRows
private theorem box26365_12_gram22_run0_eq : (box26365_12_gram18_right.bind (run row26365Orientation.signs 32 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b682b3827142b532813265a152a18761a261826152613241a82153212140b287a186a16561942194876465935293a82176218460934063409140714091307130a1656094a2747364a264659374929642764290427042)) = box26365_12_gram22_run0 := by decide +kernel

private def box26365_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram22_run0.bind (run row26365Orientation.signs 22 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b682b3827142b532813265a152a18761a26182615261))).map Grid.toRows)
private def box26365_12_gram22_run32 : Option (Grid 12) := box26365_12_gram22_run32Rows.map Grid.ofRows
private theorem box26365_12_gram22_run32_eq : (box26365_12_gram22_run0.bind (run row26365Orientation.signs 22 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b682b3827142b532813265a152a18761a26182615261)) = box26365_12_gram22_run32 := by decide +kernel

private theorem box26365_12_gram22_run : box26365_12_gram18_right.bind (run row26365Orientation.signs 54 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b682b3827142b532813265a152a18761a261826152613241a82153212140b287a186a16561942194876465935293a82176218460934063409140714091307130a1656094a2747364a264659374929642764290427042) = box26365_12_gram22_run32 :=
  run_from_eq row26365Orientation.signs 32 22 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b682b3827142b532813265a152a18761a261826152613241a82153212140b287a186a16561942194876465935293a82176218460934063409140714091307130a1656094a2747364a264659374929642764290427042 box26365_12_gram22_run0_eq (box26365_12_gram22_run32_eq)

def box26365_12_gram22 : Tree 12 := .close 54 0xb172b132b2818261b3213240b287b1a6a186b1a5a165b682b3827142b532813265a152a18761a261826152613241a82153212140b287a186a16561942194876465935293a82176218460934063409140714091307130a1656094a2747364a264659374929642764290427042
private theorem box26365_12_gram22_checked : box26365_12_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram22_run (by decide +kernel)

def box26365_12_gram18 : Tree 12 := .split 3 0x907270427492 2 4 (-115289225944372) box26365_12_gram19 box26365_12_gram22
private theorem box26365_12_gram18_checked : box26365_12_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram18_run box26365_12_gram18_left_eq box26365_12_gram18_right_eq box26365_12_gram19_checked box26365_12_gram22_checked

def box26365_12_gram14 : Tree 12 := .split 1 0x6042 2 9 (-197215400650879) box26365_12_gram15 box26365_12_gram18
private theorem box26365_12_gram14_checked : box26365_12_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram14_run box26365_12_gram14_left_eq box26365_12_gram14_right_eq box26365_12_gram15_checked box26365_12_gram18_checked

def box26365_12_gram6 : Tree 12 := .split 0 0x0 2 4 (-123152357067096) box26365_12_gram7 box26365_12_gram14
theorem box26365_12_gram6_checked : box26365_12_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram6_run box26365_12_gram6_left_eq box26365_12_gram6_right_eq box26365_12_gram7_checked box26365_12_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
