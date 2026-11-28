module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.Bounds

/-! # Gram checks for row 26365 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_7_gram6_run : box26365_7_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_7_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_7_gram5_left

private def box26365_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram5_left 0 0 2 4 (-126785036693642) false).map Grid.toRows)
private def box26365_7_gram6_left : Option (Grid 12) := box26365_7_gram6_leftRows.map Grid.ofRows
private theorem box26365_7_gram6_left_eq : splitChild? row26365Orientation.signs box26365_7_gram5_left 0 0 2 4 (-126785036693642) false = box26365_7_gram6_left := by decide +kernel

private def box26365_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram5_left 0 0 2 4 (-126785036693642) true).map Grid.toRows)
private def box26365_7_gram6_right : Option (Grid 12) := box26365_7_gram6_rightRows.map Grid.ofRows
private theorem box26365_7_gram6_right_eq : splitChild? row26365Orientation.signs box26365_7_gram5_left 0 0 2 4 (-126785036693642) true = box26365_7_gram6_right := by decide +kernel

private def box26365_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram6_left.bind (run row26365Orientation.signs 11 0xa261a165714270426521712052937492843232402140))).map Grid.toRows)
private def box26365_7_gram7_run0 : Option (Grid 12) := box26365_7_gram7_run0Rows.map Grid.ofRows
private theorem box26365_7_gram7_run0_eq : (box26365_7_gram6_left.bind (run row26365Orientation.signs 11 0xa261a165714270426521712052937492843232402140)) = box26365_7_gram7_run0 := by decide +kernel

private theorem box26365_7_gram7_run : box26365_7_gram6_left.bind (run row26365Orientation.signs 11 0xa261a165714270426521712052937492843232402140) = box26365_7_gram7_run0 :=
  box26365_7_gram7_run0_eq

private def box26365_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram7_run0 0 0 2 9 (-195143572336402) false).map Grid.toRows)
private def box26365_7_gram7_left : Option (Grid 12) := box26365_7_gram7_leftRows.map Grid.ofRows
private theorem box26365_7_gram7_left_eq : splitChild? row26365Orientation.signs box26365_7_gram7_run0 0 0 2 9 (-195143572336402) false = box26365_7_gram7_left := by decide +kernel

private def box26365_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram7_run0 0 0 2 9 (-195143572336402) true).map Grid.toRows)
private def box26365_7_gram7_right : Option (Grid 12) := box26365_7_gram7_rightRows.map Grid.ofRows
private theorem box26365_7_gram7_right_eq : splitChild? row26365Orientation.signs box26365_7_gram7_run0 0 0 2 9 (-195143572336402) true = box26365_7_gram7_right := by decide +kernel

private def box26365_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram7_left.bind (run row26365Orientation.signs 32 0xb392b982b382b972b932b281b321b14098ba82b7b287b1a4b48387b2b392b382b972b472b072b281a951a82182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b281a261b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b287a186619487b28761a261a82191409130b287a186a16587b290727642714270428761a8216521b287a2749864876452937692749291629642))).map Grid.toRows)
private def box26365_7_gram8_run0 : Option (Grid 12) := box26365_7_gram8_run0Rows.map Grid.ofRows
private theorem box26365_7_gram8_run0_eq : (box26365_7_gram7_left.bind (run row26365Orientation.signs 32 0xb392b982b382b972b932b281b321b14098ba82b7b287b1a4b48387b2b392b382b972b472b072b281a951a82182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b281a261b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b287a186619487b28761a261a82191409130b287a186a16587b290727642714270428761a8216521b287a2749864876452937692749291629642)) = box26365_7_gram8_run0 := by decide +kernel

private def box26365_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram8_run0.bind (run row26365Orientation.signs 32 0xb392b982b382b972b932b281b321b14098ba82b7b287b1a4b48387b2b392b382b972b472b072b281a951a82182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b281a261b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a1))).map Grid.toRows)
private def box26365_7_gram8_run32 : Option (Grid 12) := box26365_7_gram8_run32Rows.map Grid.ofRows
private theorem box26365_7_gram8_run32_eq : (box26365_7_gram8_run0.bind (run row26365Orientation.signs 32 0xb392b982b382b972b932b281b321b14098ba82b7b287b1a4b48387b2b392b382b972b472b072b281a951a82182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b281a261b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a1)) = box26365_7_gram8_run32 := by decide +kernel

private def box26365_7_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram8_run32.bind (run row26365Orientation.signs 30 0xb392b982b382b972b932b281b321b14098ba82b7b287b1a4b48387b2b392b382b972b472b072b281a951a82182b7b287b1a5a16587b2b53265a1b281))).map Grid.toRows)
private def box26365_7_gram8_run64 : Option (Grid 12) := box26365_7_gram8_run64Rows.map Grid.ofRows
private theorem box26365_7_gram8_run64_eq : (box26365_7_gram8_run32.bind (run row26365Orientation.signs 30 0xb392b982b382b972b932b281b321b14098ba82b7b287b1a4b48387b2b392b382b972b472b072b281a951a82182b7b287b1a5a16587b2b53265a1b281)) = box26365_7_gram8_run64 := by decide +kernel

private theorem box26365_7_gram8_run : box26365_7_gram7_left.bind (run row26365Orientation.signs 94 0xb392b982b382b972b932b281b321b14098ba82b7b287b1a4b48387b2b392b382b972b472b072b281a951a82182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b281a261b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b287a186619487b28761a261a82191409130b287a186a16587b290727642714270428761a8216521b287a2749864876452937692749291629642) = box26365_7_gram8_run64 :=
  run_from_eq row26365Orientation.signs 32 62 0xb392b982b382b972b932b281b321b14098ba82b7b287b1a4b48387b2b392b382b972b472b072b281a951a82182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b281a261b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b287a186619487b28761a261a82191409130b287a186a16587b290727642714270428761a8216521b287a2749864876452937692749291629642 box26365_7_gram8_run0_eq (run_from_eq row26365Orientation.signs 32 30 0xb392b982b382b972b932b281b321b14098ba82b7b287b1a4b48387b2b392b382b972b472b072b281a951a82182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b281a261b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a1 box26365_7_gram8_run32_eq (box26365_7_gram8_run64_eq))

def box26365_7_gram8 : Tree 12 := .close 94 0xb392b982b382b972b932b281b321b14098ba82b7b287b1a4b48387b2b392b382b972b472b072b281a951a82182b7b287b1a5a16587b2b53265a1b281b321b287b1a5a16587b2b53265a1b281a261b321b287b1a6a186b1a5a16587b2b53265a187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b287a186619487b28761a261a82191409130b287a186a16587b290727642714270428761a8216521b287a2749864876452937692749291629642
private theorem box26365_7_gram8_checked : box26365_7_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram8_run (by decide +kernel)

private def box26365_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram7_right.bind (run row26365Orientation.signs 32 0xb287b1a6a186b1a5a16587b2b53265a18761a261a821b287a186619487b28761a261a8219140b287a186719461949072714270428761a82191409130a274529376927492907291629642))).map Grid.toRows)
private def box26365_7_gram9_run0 : Option (Grid 12) := box26365_7_gram9_run0Rows.map Grid.ofRows
private theorem box26365_7_gram9_run0_eq : (box26365_7_gram7_right.bind (run row26365Orientation.signs 32 0xb287b1a6a186b1a5a16587b2b53265a18761a261a821b287a186619487b28761a261a8219140b287a186719461949072714270428761a82191409130a274529376927492907291629642)) = box26365_7_gram9_run0 := by decide +kernel

private def box26365_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram9_run0.bind (run row26365Orientation.signs 5 0xb287b1a6a186b1a5a165))).map Grid.toRows)
private def box26365_7_gram9_run32 : Option (Grid 12) := box26365_7_gram9_run32Rows.map Grid.ofRows
private theorem box26365_7_gram9_run32_eq : (box26365_7_gram9_run0.bind (run row26365Orientation.signs 5 0xb287b1a6a186b1a5a165)) = box26365_7_gram9_run32 := by decide +kernel

private theorem box26365_7_gram9_run : box26365_7_gram7_right.bind (run row26365Orientation.signs 37 0xb287b1a6a186b1a5a16587b2b53265a18761a261a821b287a186619487b28761a261a8219140b287a186719461949072714270428761a82191409130a274529376927492907291629642) = box26365_7_gram9_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0xb287b1a6a186b1a5a16587b2b53265a18761a261a821b287a186619487b28761a261a8219140b287a186719461949072714270428761a82191409130a274529376927492907291629642 box26365_7_gram9_run0_eq (box26365_7_gram9_run32_eq)

private def box26365_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram9_run32 0 0 2 4 (-135548641987090) false).map Grid.toRows)
private def box26365_7_gram9_left : Option (Grid 12) := box26365_7_gram9_leftRows.map Grid.ofRows
private theorem box26365_7_gram9_left_eq : splitChild? row26365Orientation.signs box26365_7_gram9_run32 0 0 2 4 (-135548641987090) false = box26365_7_gram9_left := by decide +kernel

private def box26365_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram9_run32 0 0 2 4 (-135548641987090) true).map Grid.toRows)
private def box26365_7_gram9_right : Option (Grid 12) := box26365_7_gram9_rightRows.map Grid.ofRows
private theorem box26365_7_gram9_right_eq : splitChild? row26365Orientation.signs box26365_7_gram9_run32 0 0 2 4 (-135548641987090) true = box26365_7_gram9_right := by decide +kernel

private def box26365_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram9_left.bind (run row26365Orientation.signs 24 0xb186b1a5b1a46194b674b683b483b392b382b972b47296427642b932b53284328132b2818261b3216321532132402140))).map Grid.toRows)
private def box26365_7_gram10_run0 : Option (Grid 12) := box26365_7_gram10_run0Rows.map Grid.ofRows
private theorem box26365_7_gram10_run0_eq : (box26365_7_gram9_left.bind (run row26365Orientation.signs 24 0xb186b1a5b1a46194b674b683b483b392b382b972b47296427642b932b53284328132b2818261b3216321532132402140)) = box26365_7_gram10_run0 := by decide +kernel

private theorem box26365_7_gram10_run : box26365_7_gram9_left.bind (run row26365Orientation.signs 24 0xb186b1a5b1a46194b674b683b483b392b382b972b47296427642b932b53284328132b2818261b3216321532132402140) = box26365_7_gram10_run0 :=
  box26365_7_gram10_run0_eq

def box26365_7_gram10 : Tree 12 := .close 24 0xb186b1a5b1a46194b674b683b483b392b382b972b47296427642b932b53284328132b2818261b3216321532132402140
private theorem box26365_7_gram10_checked : box26365_7_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram10_run (by decide +kernel)

private def box26365_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram9_right.bind (run row26365Orientation.signs 32 0xb392b982b382b972b9329832b28198ba82b7b287b1a587b2b382b972b532b281a86187618261a951a821b321b287b1a67196a186b1a5a165619487b2b38276427142b53265a18761a2618261a821b3219140b1a67196a186b1a5a1656194a2749864749291629642764271429042b53265a1a821))).map Grid.toRows)
private def box26365_7_gram11_run0 : Option (Grid 12) := box26365_7_gram11_run0Rows.map Grid.ofRows
private theorem box26365_7_gram11_run0_eq : (box26365_7_gram9_right.bind (run row26365Orientation.signs 32 0xb392b982b382b972b9329832b28198ba82b7b287b1a587b2b382b972b532b281a86187618261a951a821b321b287b1a67196a186b1a5a165619487b2b38276427142b53265a18761a2618261a821b3219140b1a67196a186b1a5a1656194a2749864749291629642764271429042b53265a1a821)) = box26365_7_gram11_run0 := by decide +kernel

private def box26365_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram11_run0.bind (run row26365Orientation.signs 26 0xb392b982b382b972b9329832b28198ba82b7b287b1a587b2b382b972b532b281a86187618261a951a821b321b287b1a67196a186))).map Grid.toRows)
private def box26365_7_gram11_run32 : Option (Grid 12) := box26365_7_gram11_run32Rows.map Grid.ofRows
private theorem box26365_7_gram11_run32_eq : (box26365_7_gram11_run0.bind (run row26365Orientation.signs 26 0xb392b982b382b972b9329832b28198ba82b7b287b1a587b2b382b972b532b281a86187618261a951a821b321b287b1a67196a186)) = box26365_7_gram11_run32 := by decide +kernel

private theorem box26365_7_gram11_run : box26365_7_gram9_right.bind (run row26365Orientation.signs 58 0xb392b982b382b972b9329832b28198ba82b7b287b1a587b2b382b972b532b281a86187618261a951a821b321b287b1a67196a186b1a5a165619487b2b38276427142b53265a18761a2618261a821b3219140b1a67196a186b1a5a1656194a2749864749291629642764271429042b53265a1a821) = box26365_7_gram11_run32 :=
  run_from_eq row26365Orientation.signs 32 26 0xb392b982b382b972b9329832b28198ba82b7b287b1a587b2b382b972b532b281a86187618261a951a821b321b287b1a67196a186b1a5a165619487b2b38276427142b53265a18761a2618261a821b3219140b1a67196a186b1a5a1656194a2749864749291629642764271429042b53265a1a821 box26365_7_gram11_run0_eq (box26365_7_gram11_run32_eq)

def box26365_7_gram11 : Tree 12 := .close 58 0xb392b982b382b972b9329832b28198ba82b7b287b1a587b2b382b972b532b281a86187618261a951a821b321b287b1a67196a186b1a5a165619487b2b38276427142b53265a18761a2618261a821b3219140b1a67196a186b1a5a1656194a2749864749291629642764271429042b53265a1a821
private theorem box26365_7_gram11_checked : box26365_7_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram11_run (by decide +kernel)

def box26365_7_gram9 : Tree 12 := .split 37 0xb287b1a6a186b1a5a16587b2b53265a18761a261a821b287a186619487b28761a261a8219140b287a186719461949072714270428761a82191409130a274529376927492907291629642 2 4 (-135548641987090) box26365_7_gram10 box26365_7_gram11
private theorem box26365_7_gram9_checked : box26365_7_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram9_run box26365_7_gram9_left_eq box26365_7_gram9_right_eq box26365_7_gram10_checked box26365_7_gram11_checked

def box26365_7_gram7 : Tree 12 := .split 11 0xa261a165714270426521712052937492843232402140 2 9 (-195143572336402) box26365_7_gram8 box26365_7_gram9
private theorem box26365_7_gram7_checked : box26365_7_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram7_run box26365_7_gram7_left_eq box26365_7_gram7_right_eq box26365_7_gram8_checked box26365_7_gram9_checked

private def box26365_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram6_right.bind (run row26365Orientation.signs 1 0xa264))).map Grid.toRows)
private def box26365_7_gram12_run0 : Option (Grid 12) := box26365_7_gram12_run0Rows.map Grid.ofRows
private theorem box26365_7_gram12_run0_eq : (box26365_7_gram6_right.bind (run row26365Orientation.signs 1 0xa264)) = box26365_7_gram12_run0 := by decide +kernel

private theorem box26365_7_gram12_run : box26365_7_gram6_right.bind (run row26365Orientation.signs 1 0xa264) = box26365_7_gram12_run0 :=
  box26365_7_gram12_run0_eq

private def box26365_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram12_run0 0 0 2 9 (-195143572336402) false).map Grid.toRows)
private def box26365_7_gram12_left : Option (Grid 12) := box26365_7_gram12_leftRows.map Grid.ofRows
private theorem box26365_7_gram12_left_eq : splitChild? row26365Orientation.signs box26365_7_gram12_run0 0 0 2 9 (-195143572336402) false = box26365_7_gram12_left := by decide +kernel

private def box26365_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram12_run0 0 0 2 9 (-195143572336402) true).map Grid.toRows)
private def box26365_7_gram12_right : Option (Grid 12) := box26365_7_gram12_rightRows.map Grid.ofRows
private theorem box26365_7_gram12_right_eq : splitChild? row26365Orientation.signs box26365_7_gram12_run0 0 0 2 9 (-195143572336402) true = box26365_7_gram12_right := by decide +kernel

private def box26365_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram12_left.bind (run row26365Orientation.signs 32 0x85baa861b5618561b6a8b1a5a1656194b18265a1a8618261b287b5a6b1a681a6a18691a5a165619487b265a18761b6a8b287a18691a5a165619487b2916265a1a861a821a186a1656194916265a18761a2618261a821a186a1657194619421946593634091409130b28760949042a82190728742764271427042a165a27474929642))).map Grid.toRows)
private def box26365_7_gram13_run0 : Option (Grid 12) := box26365_7_gram13_run0Rows.map Grid.ofRows
private theorem box26365_7_gram13_run0_eq : (box26365_7_gram12_left.bind (run row26365Orientation.signs 32 0x85baa861b5618561b6a8b1a5a1656194b18265a1a8618261b287b5a6b1a681a6a18691a5a165619487b265a18761b6a8b287a18691a5a165619487b2916265a1a861a821a186a1656194916265a18761a2618261a821a186a1657194619421946593634091409130b28760949042a82190728742764271427042a165a27474929642)) = box26365_7_gram13_run0 := by decide +kernel

private def box26365_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram13_run0.bind (run row26365Orientation.signs 32 0x85baa861b5618561b6a8b1a5a1656194b18265a1a8618261b287b5a6b1a681a6a18691a5a165619487b265a18761b6a8b287a18691a5a165619487b2916265a1a861))).map Grid.toRows)
private def box26365_7_gram13_run32 : Option (Grid 12) := box26365_7_gram13_run32Rows.map Grid.ofRows
private theorem box26365_7_gram13_run32_eq : (box26365_7_gram13_run0.bind (run row26365Orientation.signs 32 0x85baa861b5618561b6a8b1a5a1656194b18265a1a8618261b287b5a6b1a681a6a18691a5a165619487b265a18761b6a8b287a18691a5a165619487b2916265a1a861)) = box26365_7_gram13_run32 := by decide +kernel

private def box26365_7_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram13_run32.bind (run row26365Orientation.signs 1 0x85ba))).map Grid.toRows)
private def box26365_7_gram13_run64 : Option (Grid 12) := box26365_7_gram13_run64Rows.map Grid.ofRows
private theorem box26365_7_gram13_run64_eq : (box26365_7_gram13_run32.bind (run row26365Orientation.signs 1 0x85ba)) = box26365_7_gram13_run64 := by decide +kernel

private theorem box26365_7_gram13_run : box26365_7_gram12_left.bind (run row26365Orientation.signs 65 0x85baa861b5618561b6a8b1a5a1656194b18265a1a8618261b287b5a6b1a681a6a18691a5a165619487b265a18761b6a8b287a18691a5a165619487b2916265a1a861a821a186a1656194916265a18761a2618261a821a186a1657194619421946593634091409130b28760949042a82190728742764271427042a165a27474929642) = box26365_7_gram13_run64 :=
  run_from_eq row26365Orientation.signs 32 33 0x85baa861b5618561b6a8b1a5a1656194b18265a1a8618261b287b5a6b1a681a6a18691a5a165619487b265a18761b6a8b287a18691a5a165619487b2916265a1a861a821a186a1656194916265a18761a2618261a821a186a1657194619421946593634091409130b28760949042a82190728742764271427042a165a27474929642 box26365_7_gram13_run0_eq (run_from_eq row26365Orientation.signs 32 1 0x85baa861b5618561b6a8b1a5a1656194b18265a1a8618261b287b5a6b1a681a6a18691a5a165619487b265a18761b6a8b287a18691a5a165619487b2916265a1a861 box26365_7_gram13_run32_eq (box26365_7_gram13_run64_eq))

def box26365_7_gram13 : Tree 12 := .close 65 0x85baa861b5618561b6a8b1a5a1656194b18265a1a8618261b287b5a6b1a681a6a18691a5a165619487b265a18761b6a8b287a18691a5a165619487b2916265a1a861a821a186a1656194916265a18761a2618261a821a186a1657194619421946593634091409130b28760949042a82190728742764271427042a165a27474929642
private theorem box26365_7_gram13_checked : box26365_7_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram13_run (by decide +kernel)

private def box26365_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram12_right.bind (run row26365Orientation.signs 32 0x987187619851762185ba71b881a6b1a5b1828761b5618561b6a8b5a6b1a6a186b1a56194b563b38265a16381a86153618261b6a8b28781a6a18691a5a16587b265a16381a86187618261a821b287a186a16571946194219487b265a198618761a2618261a82163409140b287a186a1657194619421948764659387b290626042a8218460634091409130b287a165609465939042a261a1869072874271427042a8216340a165a2746593769274929642))).map Grid.toRows)
private def box26365_7_gram14_run0 : Option (Grid 12) := box26365_7_gram14_run0Rows.map Grid.ofRows
private theorem box26365_7_gram14_run0_eq : (box26365_7_gram12_right.bind (run row26365Orientation.signs 32 0x987187619851762185ba71b881a6b1a5b1828761b5618561b6a8b5a6b1a6a186b1a56194b563b38265a16381a86153618261b6a8b28781a6a18691a5a16587b265a16381a86187618261a821b287a186a16571946194219487b265a198618761a2618261a82163409140b287a186a1657194619421948764659387b290626042a8218460634091409130b287a165609465939042a261a1869072874271427042a8216340a165a2746593769274929642)) = box26365_7_gram14_run0 := by decide +kernel

private def box26365_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram14_run0.bind (run row26365Orientation.signs 32 0x987187619851762185ba71b881a6b1a5b1828761b5618561b6a8b5a6b1a6a186b1a56194b563b38265a16381a86153618261b6a8b28781a6a18691a5a16587b265a16381a86187618261a821b287a186a16571946194219487b265a198618761a2618261a82163409140b287a186a165))).map Grid.toRows)
private def box26365_7_gram14_run32 : Option (Grid 12) := box26365_7_gram14_run32Rows.map Grid.ofRows
private theorem box26365_7_gram14_run32_eq : (box26365_7_gram14_run0.bind (run row26365Orientation.signs 32 0x987187619851762185ba71b881a6b1a5b1828761b5618561b6a8b5a6b1a6a186b1a56194b563b38265a16381a86153618261b6a8b28781a6a18691a5a16587b265a16381a86187618261a821b287a186a16571946194219487b265a198618761a2618261a82163409140b287a186a165)) = box26365_7_gram14_run32 := by decide +kernel

private def box26365_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram14_run32.bind (run row26365Orientation.signs 24 0x987187619851762185ba71b881a6b1a5b1828761b5618561b6a8b5a6b1a6a186b1a56194b563b38265a16381a8615361))).map Grid.toRows)
private def box26365_7_gram14_run64 : Option (Grid 12) := box26365_7_gram14_run64Rows.map Grid.ofRows
private theorem box26365_7_gram14_run64_eq : (box26365_7_gram14_run32.bind (run row26365Orientation.signs 24 0x987187619851762185ba71b881a6b1a5b1828761b5618561b6a8b5a6b1a6a186b1a56194b563b38265a16381a8615361)) = box26365_7_gram14_run64 := by decide +kernel

private theorem box26365_7_gram14_run : box26365_7_gram12_right.bind (run row26365Orientation.signs 88 0x987187619851762185ba71b881a6b1a5b1828761b5618561b6a8b5a6b1a6a186b1a56194b563b38265a16381a86153618261b6a8b28781a6a18691a5a16587b265a16381a86187618261a821b287a186a16571946194219487b265a198618761a2618261a82163409140b287a186a1657194619421948764659387b290626042a8218460634091409130b287a165609465939042a261a1869072874271427042a8216340a165a2746593769274929642) = box26365_7_gram14_run64 :=
  run_from_eq row26365Orientation.signs 32 56 0x987187619851762185ba71b881a6b1a5b1828761b5618561b6a8b5a6b1a6a186b1a56194b563b38265a16381a86153618261b6a8b28781a6a18691a5a16587b265a16381a86187618261a821b287a186a16571946194219487b265a198618761a2618261a82163409140b287a186a1657194619421948764659387b290626042a8218460634091409130b287a165609465939042a261a1869072874271427042a8216340a165a2746593769274929642 box26365_7_gram14_run0_eq (run_from_eq row26365Orientation.signs 32 24 0x987187619851762185ba71b881a6b1a5b1828761b5618561b6a8b5a6b1a6a186b1a56194b563b38265a16381a86153618261b6a8b28781a6a18691a5a16587b265a16381a86187618261a821b287a186a16571946194219487b265a198618761a2618261a82163409140b287a186a165 box26365_7_gram14_run32_eq (box26365_7_gram14_run64_eq))

def box26365_7_gram14 : Tree 12 := .close 88 0x987187619851762185ba71b881a6b1a5b1828761b5618561b6a8b5a6b1a6a186b1a56194b563b38265a16381a86153618261b6a8b28781a6a18691a5a16587b265a16381a86187618261a821b287a186a16571946194219487b265a198618761a2618261a82163409140b287a186a1657194619421948764659387b290626042a8218460634091409130b287a165609465939042a261a1869072874271427042a8216340a165a2746593769274929642
private theorem box26365_7_gram14_checked : box26365_7_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram14_run (by decide +kernel)

def box26365_7_gram12 : Tree 12 := .split 1 0xa264 2 9 (-195143572336402) box26365_7_gram13 box26365_7_gram14
private theorem box26365_7_gram12_checked : box26365_7_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram12_run box26365_7_gram12_left_eq box26365_7_gram12_right_eq box26365_7_gram13_checked box26365_7_gram14_checked

def box26365_7_gram6 : Tree 12 := .split 0 0x0 2 4 (-126785036693642) box26365_7_gram7 box26365_7_gram12
theorem box26365_7_gram6_checked : box26365_7_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram6_run box26365_7_gram6_left_eq box26365_7_gram6_right_eq box26365_7_gram7_checked box26365_7_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
