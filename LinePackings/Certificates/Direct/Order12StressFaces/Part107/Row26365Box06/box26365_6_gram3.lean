module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.Bounds

/-! # Gram checks for row 26365 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_6_gram3_run : box26365_6_gram2_left.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram2_left :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram2_left

private def box26365_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram2_left 0 0 2 4 (-145368973397308) false).map Grid.toRows)
private def box26365_6_gram3_left : Option (Grid 12) := box26365_6_gram3_leftRows.map Grid.ofRows
private theorem box26365_6_gram3_left_eq : splitChild? row26365Orientation.signs box26365_6_gram2_left 0 0 2 4 (-145368973397308) false = box26365_6_gram3_left := by decide +kernel

private def box26365_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram2_left 0 0 2 4 (-145368973397308) true).map Grid.toRows)
private def box26365_6_gram3_right : Option (Grid 12) := box26365_6_gram3_rightRows.map Grid.ofRows
private theorem box26365_6_gram3_right_eq : splitChild? row26365Orientation.signs box26365_6_gram2_left 0 0 2 4 (-145368973397308) true = box26365_6_gram3_right := by decide +kernel

private def box26365_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram3_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_6_gram4_run0 : Option (Grid 12) := box26365_6_gram4_run0Rows.map Grid.ofRows
private theorem box26365_6_gram4_run0_eq : (box26365_6_gram3_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_6_gram4_run0 := by decide +kernel

private theorem box26365_6_gram4_run : box26365_6_gram3_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_6_gram4_run0 :=
  box26365_6_gram4_run0_eq

def box26365_6_gram4 : Tree 12 := .close 1 0x4120
private theorem box26365_6_gram4_checked : box26365_6_gram4.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram4_run (by decide +kernel)

private theorem box26365_6_gram5_run : box26365_6_gram3_right.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram3_right :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram3_right

private def box26365_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram3_right 0 0 2 9 (-183085206186910) false).map Grid.toRows)
private def box26365_6_gram5_left : Option (Grid 12) := box26365_6_gram5_leftRows.map Grid.ofRows
private theorem box26365_6_gram5_left_eq : splitChild? row26365Orientation.signs box26365_6_gram3_right 0 0 2 9 (-183085206186910) false = box26365_6_gram5_left := by decide +kernel

private def box26365_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram3_right 0 0 2 9 (-183085206186910) true).map Grid.toRows)
private def box26365_6_gram5_right : Option (Grid 12) := box26365_6_gram5_rightRows.map Grid.ofRows
private theorem box26365_6_gram5_right_eq : splitChild? row26365Orientation.signs box26365_6_gram3_right 0 0 2 9 (-183085206186910) true = box26365_6_gram5_right := by decide +kernel

private theorem box26365_6_gram6_run : box26365_6_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram5_left

private def box26365_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram5_left 0 0 2 4 (-127486090070164) false).map Grid.toRows)
private def box26365_6_gram6_left : Option (Grid 12) := box26365_6_gram6_leftRows.map Grid.ofRows
private theorem box26365_6_gram6_left_eq : splitChild? row26365Orientation.signs box26365_6_gram5_left 0 0 2 4 (-127486090070164) false = box26365_6_gram6_left := by decide +kernel

private def box26365_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram5_left 0 0 2 4 (-127486090070164) true).map Grid.toRows)
private def box26365_6_gram6_right : Option (Grid 12) := box26365_6_gram6_rightRows.map Grid.ofRows
private theorem box26365_6_gram6_right_eq : splitChild? row26365Orientation.signs box26365_6_gram5_left 0 0 2 4 (-127486090070164) true = box26365_6_gram6_right := by decide +kernel

private def box26365_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram6_left.bind (run row26365Orientation.signs 26 0xb28787b2a261b287a18687b2a821b2878761a261a186a165764271427042a82165217120a1655293804374926042843232402140))).map Grid.toRows)
private def box26365_6_gram7_run0 : Option (Grid 12) := box26365_6_gram7_run0Rows.map Grid.ofRows
private theorem box26365_6_gram7_run0_eq : (box26365_6_gram6_left.bind (run row26365Orientation.signs 26 0xb28787b2a261b287a18687b2a821b2878761a261a186a165764271427042a82165217120a1655293804374926042843232402140)) = box26365_6_gram7_run0 := by decide +kernel

private theorem box26365_6_gram7_run : box26365_6_gram6_left.bind (run row26365Orientation.signs 26 0xb28787b2a261b287a18687b2a821b2878761a261a186a165764271427042a82165217120a1655293804374926042843232402140) = box26365_6_gram7_run0 :=
  box26365_6_gram7_run0_eq

private def box26365_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram7_run0 0 0 2 9 (-194729570336977) false).map Grid.toRows)
private def box26365_6_gram7_left : Option (Grid 12) := box26365_6_gram7_leftRows.map Grid.ofRows
private theorem box26365_6_gram7_left_eq : splitChild? row26365Orientation.signs box26365_6_gram7_run0 0 0 2 9 (-194729570336977) false = box26365_6_gram7_left := by decide +kernel

private def box26365_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram7_run0 0 0 2 9 (-194729570336977) true).map Grid.toRows)
private def box26365_6_gram7_right : Option (Grid 12) := box26365_6_gram7_rightRows.map Grid.ofRows
private theorem box26365_6_gram7_right_eq : splitChild? row26365Orientation.signs box26365_6_gram7_run0 0 0 2 9 (-194729570336977) true = box26365_6_gram7_right := by decide +kernel

private def box26365_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram7_left.bind (run row26365Orientation.signs 32 0x904393b2b392b382b972b932b281b32182b7b287b1a5a16587b2b382b53265a1b28182b7b287b1a6a186b1a5a16587b2b53265a1b28187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b3219140b287b1a6a186b1a5a16561949072764271427042b5328761a821652191409130a186a2745293769274929072916290629642a821))).map Grid.toRows)
private def box26365_6_gram8_run0 : Option (Grid 12) := box26365_6_gram8_run0Rows.map Grid.ofRows
private theorem box26365_6_gram8_run0_eq : (box26365_6_gram7_left.bind (run row26365Orientation.signs 32 0x904393b2b392b382b972b932b281b32182b7b287b1a5a16587b2b382b53265a1b28182b7b287b1a6a186b1a5a16587b2b53265a1b28187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b3219140b287b1a6a186b1a5a16561949072764271427042b5328761a821652191409130a186a2745293769274929072916290629642a821)) = box26365_6_gram8_run0 := by decide +kernel

private def box26365_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram8_run0.bind (run row26365Orientation.signs 32 0x904393b2b392b382b972b932b281b32182b7b287b1a5a16587b2b382b53265a1b28182b7b287b1a6a186b1a5a16587b2b53265a1b28187618261a821b321b287b1a6a186b1a5a165619487b29162b532))).map Grid.toRows)
private def box26365_6_gram8_run32 : Option (Grid 12) := box26365_6_gram8_run32Rows.map Grid.ofRows
private theorem box26365_6_gram8_run32_eq : (box26365_6_gram8_run0.bind (run row26365Orientation.signs 32 0x904393b2b392b382b972b932b281b32182b7b287b1a5a16587b2b382b53265a1b28182b7b287b1a6a186b1a5a16587b2b53265a1b28187618261a821b321b287b1a6a186b1a5a165619487b29162b532)) = box26365_6_gram8_run32 := by decide +kernel

private def box26365_6_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram8_run32.bind (run row26365Orientation.signs 8 0x904393b2b392b382b972b932b281b321))).map Grid.toRows)
private def box26365_6_gram8_run64 : Option (Grid 12) := box26365_6_gram8_run64Rows.map Grid.ofRows
private theorem box26365_6_gram8_run64_eq : (box26365_6_gram8_run32.bind (run row26365Orientation.signs 8 0x904393b2b392b382b972b932b281b321)) = box26365_6_gram8_run64 := by decide +kernel

private theorem box26365_6_gram8_run : box26365_6_gram7_left.bind (run row26365Orientation.signs 72 0x904393b2b392b382b972b932b281b32182b7b287b1a5a16587b2b382b53265a1b28182b7b287b1a6a186b1a5a16587b2b53265a1b28187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b3219140b287b1a6a186b1a5a16561949072764271427042b5328761a821652191409130a186a2745293769274929072916290629642a821) = box26365_6_gram8_run64 :=
  run_from_eq row26365Orientation.signs 32 40 0x904393b2b392b382b972b932b281b32182b7b287b1a5a16587b2b382b53265a1b28182b7b287b1a6a186b1a5a16587b2b53265a1b28187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b3219140b287b1a6a186b1a5a16561949072764271427042b5328761a821652191409130a186a2745293769274929072916290629642a821 box26365_6_gram8_run0_eq (run_from_eq row26365Orientation.signs 32 8 0x904393b2b392b382b972b932b281b32182b7b287b1a5a16587b2b382b53265a1b28182b7b287b1a6a186b1a5a16587b2b53265a1b28187618261a821b321b287b1a6a186b1a5a165619487b29162b532 box26365_6_gram8_run32_eq (box26365_6_gram8_run64_eq))

def box26365_6_gram8 : Tree 12 := .close 72 0x904393b2b392b382b972b932b281b32182b7b287b1a5a16587b2b382b53265a1b28182b7b287b1a6a186b1a5a16587b2b53265a1b28187618261a821b321b287b1a6a186b1a5a165619487b29162b53265a187618261a821b3219140b287b1a6a186b1a5a16561949072764271427042b5328761a821652191409130a186a2745293769274929072916290629642a821
private theorem box26365_6_gram8_checked : box26365_6_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram8_run (by decide +kernel)

private def box26365_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram7_right.bind (run row26365Orientation.signs 32 0xb287b1a6a186b1a5a16587b2b53265a1a821b287a186a16587b265a1a261a821b287a186a16587b265a18761a821b287a186a1657194619487b2916265a18761a261a8219140b287a18661949072714270428761a82191409130a2745293769274929072916290629642))).map Grid.toRows)
private def box26365_6_gram9_run0 : Option (Grid 12) := box26365_6_gram9_run0Rows.map Grid.ofRows
private theorem box26365_6_gram9_run0_eq : (box26365_6_gram7_right.bind (run row26365Orientation.signs 32 0xb287b1a6a186b1a5a16587b2b53265a1a821b287a186a16587b265a1a261a821b287a186a16587b265a18761a821b287a186a1657194619487b2916265a18761a261a8219140b287a18661949072714270428761a82191409130a2745293769274929072916290629642)) = box26365_6_gram9_run0 := by decide +kernel

private def box26365_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram9_run0.bind (run row26365Orientation.signs 21 0xb287b1a6a186b1a5a16587b2b53265a1a821b287a186a16587b265a1a261a821b287a186a16587b265a1))).map Grid.toRows)
private def box26365_6_gram9_run32 : Option (Grid 12) := box26365_6_gram9_run32Rows.map Grid.ofRows
private theorem box26365_6_gram9_run32_eq : (box26365_6_gram9_run0.bind (run row26365Orientation.signs 21 0xb287b1a6a186b1a5a16587b2b53265a1a821b287a186a16587b265a1a261a821b287a186a16587b265a1)) = box26365_6_gram9_run32 := by decide +kernel

private theorem box26365_6_gram9_run : box26365_6_gram7_right.bind (run row26365Orientation.signs 53 0xb287b1a6a186b1a5a16587b2b53265a1a821b287a186a16587b265a1a261a821b287a186a16587b265a18761a821b287a186a1657194619487b2916265a18761a261a8219140b287a18661949072714270428761a82191409130a2745293769274929072916290629642) = box26365_6_gram9_run32 :=
  run_from_eq row26365Orientation.signs 32 21 0xb287b1a6a186b1a5a16587b2b53265a1a821b287a186a16587b265a1a261a821b287a186a16587b265a18761a821b287a186a1657194619487b2916265a18761a261a8219140b287a18661949072714270428761a82191409130a2745293769274929072916290629642 box26365_6_gram9_run0_eq (box26365_6_gram9_run32_eq)

private def box26365_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram9_run32 0 0 2 4 (-136427531733736) false).map Grid.toRows)
private def box26365_6_gram9_left : Option (Grid 12) := box26365_6_gram9_leftRows.map Grid.ofRows
private theorem box26365_6_gram9_left_eq : splitChild? row26365Orientation.signs box26365_6_gram9_run32 0 0 2 4 (-136427531733736) false = box26365_6_gram9_left := by decide +kernel

private def box26365_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram9_run32 0 0 2 4 (-136427531733736) true).map Grid.toRows)
private def box26365_6_gram9_right : Option (Grid 12) := box26365_6_gram9_rightRows.map Grid.ofRows
private theorem box26365_6_gram9_right_eq : splitChild? row26365Orientation.signs box26365_6_gram9_run32 0 0 2 4 (-136427531733736) true = box26365_6_gram9_right := by decide +kernel

private def box26365_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram9_left.bind (run row26365Orientation.signs 23 0xb186b1a5b1a46194b674b4837492b392b382b972b47296427642b932b53284328132b2818261b321532132402140))).map Grid.toRows)
private def box26365_6_gram10_run0 : Option (Grid 12) := box26365_6_gram10_run0Rows.map Grid.ofRows
private theorem box26365_6_gram10_run0_eq : (box26365_6_gram9_left.bind (run row26365Orientation.signs 23 0xb186b1a5b1a46194b674b4837492b392b382b972b47296427642b932b53284328132b2818261b321532132402140)) = box26365_6_gram10_run0 := by decide +kernel

private theorem box26365_6_gram10_run : box26365_6_gram9_left.bind (run row26365Orientation.signs 23 0xb186b1a5b1a46194b674b4837492b392b382b972b47296427642b932b53284328132b2818261b321532132402140) = box26365_6_gram10_run0 :=
  box26365_6_gram10_run0_eq

def box26365_6_gram10 : Tree 12 := .close 23 0xb186b1a5b1a46194b674b4837492b392b382b972b47296427642b932b53284328132b2818261b321532132402140
private theorem box26365_6_gram10_checked : box26365_6_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram10_run (by decide +kernel)

private def box26365_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram9_right.bind (run row26365Orientation.signs 32 0xb082b072b28182b7b287b1a5a165219487b27042b53265a1b28187618261b3219140b1a67196a186b1a5a1656194749291629642764271429042b53265a1a821))).map Grid.toRows)
private def box26365_6_gram11_run0 : Option (Grid 12) := box26365_6_gram11_run0Rows.map Grid.ofRows
private theorem box26365_6_gram11_run0_eq : (box26365_6_gram9_right.bind (run row26365Orientation.signs 32 0xb082b072b28182b7b287b1a5a165219487b27042b53265a1b28187618261b3219140b1a67196a186b1a5a1656194749291629642764271429042b53265a1a821)) = box26365_6_gram11_run0 := by decide +kernel

private theorem box26365_6_gram11_run : box26365_6_gram9_right.bind (run row26365Orientation.signs 32 0xb082b072b28182b7b287b1a5a165219487b27042b53265a1b28187618261b3219140b1a67196a186b1a5a1656194749291629642764271429042b53265a1a821) = box26365_6_gram11_run0 :=
  box26365_6_gram11_run0_eq

def box26365_6_gram11 : Tree 12 := .close 32 0xb082b072b28182b7b287b1a5a165219487b27042b53265a1b28187618261b3219140b1a67196a186b1a5a1656194749291629642764271429042b53265a1a821
private theorem box26365_6_gram11_checked : box26365_6_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram11_run (by decide +kernel)

def box26365_6_gram9 : Tree 12 := .split 53 0xb287b1a6a186b1a5a16587b2b53265a1a821b287a186a16587b265a1a261a821b287a186a16587b265a18761a821b287a186a1657194619487b2916265a18761a261a8219140b287a18661949072714270428761a82191409130a2745293769274929072916290629642 2 4 (-136427531733736) box26365_6_gram10 box26365_6_gram11
private theorem box26365_6_gram9_checked : box26365_6_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram9_run box26365_6_gram9_left_eq box26365_6_gram9_right_eq box26365_6_gram10_checked box26365_6_gram11_checked

def box26365_6_gram7 : Tree 12 := .split 26 0xb28787b2a261b287a18687b2a821b2878761a261a186a165764271427042a82165217120a1655293804374926042843232402140 2 9 (-194729570336977) box26365_6_gram8 box26365_6_gram9
private theorem box26365_6_gram7_checked : box26365_6_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram7_run box26365_6_gram7_left_eq box26365_6_gram7_right_eq box26365_6_gram8_checked box26365_6_gram9_checked

private theorem box26365_6_gram12_run : box26365_6_gram6_right.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram6_right :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram6_right

private def box26365_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram6_right 0 0 2 9 (-194729570336977) false).map Grid.toRows)
private def box26365_6_gram12_left : Option (Grid 12) := box26365_6_gram12_leftRows.map Grid.ofRows
private theorem box26365_6_gram12_left_eq : splitChild? row26365Orientation.signs box26365_6_gram6_right 0 0 2 9 (-194729570336977) false = box26365_6_gram12_left := by decide +kernel

private def box26365_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram6_right 0 0 2 9 (-194729570336977) true).map Grid.toRows)
private def box26365_6_gram12_right : Option (Grid 12) := box26365_6_gram12_rightRows.map Grid.ofRows
private theorem box26365_6_gram12_right_eq : splitChild? row26365Orientation.signs box26365_6_gram6_right 0 0 2 9 (-194729570336977) true = box26365_6_gram12_right := by decide +kernel

private def box26365_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram12_left.bind (run row26365Orientation.signs 32 0x856185ba619465a1a861b561b6a8b1a6a186b1a591a5a1656194b563b38265a1a86153618261b6a8b28781a6a18691a5a165619487b2916265a16381a861a821b287a186a1656194219487b2916265a18761a2618261a82163409140a186a165719461942194659390626042a821634091409130b28760949042a261a186a165659390728742764271427042a821a165a27474929642))).map Grid.toRows)
private def box26365_6_gram13_run0 : Option (Grid 12) := box26365_6_gram13_run0Rows.map Grid.ofRows
private theorem box26365_6_gram13_run0_eq : (box26365_6_gram12_left.bind (run row26365Orientation.signs 32 0x856185ba619465a1a861b561b6a8b1a6a186b1a591a5a1656194b563b38265a1a86153618261b6a8b28781a6a18691a5a165619487b2916265a16381a861a821b287a186a1656194219487b2916265a18761a2618261a82163409140a186a165719461942194659390626042a821634091409130b28760949042a261a186a165659390728742764271427042a821a165a27474929642)) = box26365_6_gram13_run0 := by decide +kernel

private def box26365_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram13_run0.bind (run row26365Orientation.signs 32 0x856185ba619465a1a861b561b6a8b1a6a186b1a591a5a1656194b563b38265a1a86153618261b6a8b28781a6a18691a5a165619487b2916265a16381a861a821b287a186a1656194219487b2916265a18761a2618261))).map Grid.toRows)
private def box26365_6_gram13_run32 : Option (Grid 12) := box26365_6_gram13_run32Rows.map Grid.ofRows
private theorem box26365_6_gram13_run32_eq : (box26365_6_gram13_run0.bind (run row26365Orientation.signs 32 0x856185ba619465a1a861b561b6a8b1a6a186b1a591a5a1656194b563b38265a1a86153618261b6a8b28781a6a18691a5a165619487b2916265a16381a861a821b287a186a1656194219487b2916265a18761a2618261)) = box26365_6_gram13_run32 := by decide +kernel

private def box26365_6_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram13_run32.bind (run row26365Orientation.signs 11 0x856185ba619465a1a861b561b6a8b1a6a186b1a591a5))).map Grid.toRows)
private def box26365_6_gram13_run64 : Option (Grid 12) := box26365_6_gram13_run64Rows.map Grid.ofRows
private theorem box26365_6_gram13_run64_eq : (box26365_6_gram13_run32.bind (run row26365Orientation.signs 11 0x856185ba619465a1a861b561b6a8b1a6a186b1a591a5)) = box26365_6_gram13_run64 := by decide +kernel

private theorem box26365_6_gram13_run : box26365_6_gram12_left.bind (run row26365Orientation.signs 75 0x856185ba619465a1a861b561b6a8b1a6a186b1a591a5a1656194b563b38265a1a86153618261b6a8b28781a6a18691a5a165619487b2916265a16381a861a821b287a186a1656194219487b2916265a18761a2618261a82163409140a186a165719461942194659390626042a821634091409130b28760949042a261a186a165659390728742764271427042a821a165a27474929642) = box26365_6_gram13_run64 :=
  run_from_eq row26365Orientation.signs 32 43 0x856185ba619465a1a861b561b6a8b1a6a186b1a591a5a1656194b563b38265a1a86153618261b6a8b28781a6a18691a5a165619487b2916265a16381a861a821b287a186a1656194219487b2916265a18761a2618261a82163409140a186a165719461942194659390626042a821634091409130b28760949042a261a186a165659390728742764271427042a821a165a27474929642 box26365_6_gram13_run0_eq (run_from_eq row26365Orientation.signs 32 11 0x856185ba619465a1a861b561b6a8b1a6a186b1a591a5a1656194b563b38265a1a86153618261b6a8b28781a6a18691a5a165619487b2916265a16381a861a821b287a186a1656194219487b2916265a18761a2618261 box26365_6_gram13_run32_eq (box26365_6_gram13_run64_eq))

def box26365_6_gram13 : Tree 12 := .close 75 0x856185ba619465a1a861b561b6a8b1a6a186b1a591a5a1656194b563b38265a1a86153618261b6a8b28781a6a18691a5a165619487b2916265a16381a861a821b287a186a1656194219487b2916265a18761a2618261a82163409140a186a165719461942194659390626042a821634091409130b28760949042a261a186a165659390728742764271427042a821a165a27474929642
private theorem box26365_6_gram13_checked : box26365_6_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram13_run (by decide +kernel)

private def box26365_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram12_right.bind (run row26365Orientation.signs 32 0xb972b962b681b2818261b297b1a681a6a186b1a5a1656194b563b382b97265a1638153618261b980b6a8b28781a6a18691a5a16587b2b08265a16381a86187618261a821b287a186a1657194619421949864804387b265a18761a2618261a821846063409140b287a186a1657194619421948764659390626042a8218460634091409130a1656094659387b29042a261b287a186b0729072874271427042a8216340a1656394a2746593769274929642))).map Grid.toRows)
private def box26365_6_gram14_run0 : Option (Grid 12) := box26365_6_gram14_run0Rows.map Grid.ofRows
private theorem box26365_6_gram14_run0_eq : (box26365_6_gram12_right.bind (run row26365Orientation.signs 32 0xb972b962b681b2818261b297b1a681a6a186b1a5a1656194b563b382b97265a1638153618261b980b6a8b28781a6a18691a5a16587b2b08265a16381a86187618261a821b287a186a1657194619421949864804387b265a18761a2618261a821846063409140b287a186a1657194619421948764659390626042a8218460634091409130a1656094659387b29042a261b287a186b0729072874271427042a8216340a1656394a2746593769274929642)) = box26365_6_gram14_run0 := by decide +kernel

private def box26365_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram14_run0.bind (run row26365Orientation.signs 32 0xb972b962b681b2818261b297b1a681a6a186b1a5a1656194b563b382b97265a1638153618261b980b6a8b28781a6a18691a5a16587b2b08265a16381a86187618261a821b287a186a1657194619421949864804387b265a18761a2618261a821846063409140b287a186a16571946194))).map Grid.toRows)
private def box26365_6_gram14_run32 : Option (Grid 12) := box26365_6_gram14_run32Rows.map Grid.ofRows
private theorem box26365_6_gram14_run32_eq : (box26365_6_gram14_run0.bind (run row26365Orientation.signs 32 0xb972b962b681b2818261b297b1a681a6a186b1a5a1656194b563b382b97265a1638153618261b980b6a8b28781a6a18691a5a16587b2b08265a16381a86187618261a821b287a186a1657194619421949864804387b265a18761a2618261a821846063409140b287a186a16571946194)) = box26365_6_gram14_run32 := by decide +kernel

private def box26365_6_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram14_run32.bind (run row26365Orientation.signs 24 0xb972b962b681b2818261b297b1a681a6a186b1a5a1656194b563b382b97265a1638153618261b980b6a8b28781a6a186))).map Grid.toRows)
private def box26365_6_gram14_run64 : Option (Grid 12) := box26365_6_gram14_run64Rows.map Grid.ofRows
private theorem box26365_6_gram14_run64_eq : (box26365_6_gram14_run32.bind (run row26365Orientation.signs 24 0xb972b962b681b2818261b297b1a681a6a186b1a5a1656194b563b382b97265a1638153618261b980b6a8b28781a6a186)) = box26365_6_gram14_run64 := by decide +kernel

private theorem box26365_6_gram14_run : box26365_6_gram12_right.bind (run row26365Orientation.signs 88 0xb972b962b681b2818261b297b1a681a6a186b1a5a1656194b563b382b97265a1638153618261b980b6a8b28781a6a18691a5a16587b2b08265a16381a86187618261a821b287a186a1657194619421949864804387b265a18761a2618261a821846063409140b287a186a1657194619421948764659390626042a8218460634091409130a1656094659387b29042a261b287a186b0729072874271427042a8216340a1656394a2746593769274929642) = box26365_6_gram14_run64 :=
  run_from_eq row26365Orientation.signs 32 56 0xb972b962b681b2818261b297b1a681a6a186b1a5a1656194b563b382b97265a1638153618261b980b6a8b28781a6a18691a5a16587b2b08265a16381a86187618261a821b287a186a1657194619421949864804387b265a18761a2618261a821846063409140b287a186a1657194619421948764659390626042a8218460634091409130a1656094659387b29042a261b287a186b0729072874271427042a8216340a1656394a2746593769274929642 box26365_6_gram14_run0_eq (run_from_eq row26365Orientation.signs 32 24 0xb972b962b681b2818261b297b1a681a6a186b1a5a1656194b563b382b97265a1638153618261b980b6a8b28781a6a18691a5a16587b2b08265a16381a86187618261a821b287a186a1657194619421949864804387b265a18761a2618261a821846063409140b287a186a16571946194 box26365_6_gram14_run32_eq (box26365_6_gram14_run64_eq))

def box26365_6_gram14 : Tree 12 := .close 88 0xb972b962b681b2818261b297b1a681a6a186b1a5a1656194b563b382b97265a1638153618261b980b6a8b28781a6a18691a5a16587b2b08265a16381a86187618261a821b287a186a1657194619421949864804387b265a18761a2618261a821846063409140b287a186a1657194619421948764659390626042a8218460634091409130a1656094659387b29042a261b287a186b0729072874271427042a8216340a1656394a2746593769274929642
private theorem box26365_6_gram14_checked : box26365_6_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram14_run (by decide +kernel)

def box26365_6_gram12 : Tree 12 := .split 0 0x0 2 9 (-194729570336977) box26365_6_gram13 box26365_6_gram14
private theorem box26365_6_gram12_checked : box26365_6_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram12_run box26365_6_gram12_left_eq box26365_6_gram12_right_eq box26365_6_gram13_checked box26365_6_gram14_checked

def box26365_6_gram6 : Tree 12 := .split 0 0x0 2 4 (-127486090070164) box26365_6_gram7 box26365_6_gram12
private theorem box26365_6_gram6_checked : box26365_6_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram6_run box26365_6_gram6_left_eq box26365_6_gram6_right_eq box26365_6_gram7_checked box26365_6_gram12_checked

private theorem box26365_6_gram15_run : box26365_6_gram5_right.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram5_right :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram5_right

private def box26365_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram5_right 0 0 2 4 (-127486090070164) false).map Grid.toRows)
private def box26365_6_gram15_left : Option (Grid 12) := box26365_6_gram15_leftRows.map Grid.ofRows
private theorem box26365_6_gram15_left_eq : splitChild? row26365Orientation.signs box26365_6_gram5_right 0 0 2 4 (-127486090070164) false = box26365_6_gram15_left := by decide +kernel

private def box26365_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram5_right 0 0 2 4 (-127486090070164) true).map Grid.toRows)
private def box26365_6_gram15_right : Option (Grid 12) := box26365_6_gram15_rightRows.map Grid.ofRows
private theorem box26365_6_gram15_right_eq : splitChild? row26365Orientation.signs box26365_6_gram5_right 0 0 2 4 (-127486090070164) true = box26365_6_gram15_right := by decide +kernel

private def box26365_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram15_left.bind (run row26365Orientation.signs 14 0xa186a1657042a261a82165215321a165529380437492843232402140))).map Grid.toRows)
private def box26365_6_gram16_run0 : Option (Grid 12) := box26365_6_gram16_run0Rows.map Grid.ofRows
private theorem box26365_6_gram16_run0_eq : (box26365_6_gram15_left.bind (run row26365Orientation.signs 14 0xa186a1657042a261a82165215321a165529380437492843232402140)) = box26365_6_gram16_run0 := by decide +kernel

private theorem box26365_6_gram16_run : box26365_6_gram15_left.bind (run row26365Orientation.signs 14 0xa186a1657042a261a82165215321a165529380437492843232402140) = box26365_6_gram16_run0 :=
  box26365_6_gram16_run0_eq

private def box26365_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram16_run0 0 0 2 9 (-171440842036844) false).map Grid.toRows)
private def box26365_6_gram16_left : Option (Grid 12) := box26365_6_gram16_leftRows.map Grid.ofRows
private theorem box26365_6_gram16_left_eq : splitChild? row26365Orientation.signs box26365_6_gram16_run0 0 0 2 9 (-171440842036844) false = box26365_6_gram16_left := by decide +kernel

private def box26365_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram16_run0 0 0 2 9 (-171440842036844) true).map Grid.toRows)
private def box26365_6_gram16_right : Option (Grid 12) := box26365_6_gram16_rightRows.map Grid.ofRows
private theorem box26365_6_gram16_right_eq : splitChild? row26365Orientation.signs box26365_6_gram16_run0 0 0 2 9 (-171440842036844) true = box26365_6_gram16_right := by decide +kernel

private def box26365_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram16_left.bind (run row26365Orientation.signs 26 0xb28787b2a821b28787b2a261b287a1868761a8219140a1657194907271427042652191409130a27652937692749290729642a261))).map Grid.toRows)
private def box26365_6_gram17_run0 : Option (Grid 12) := box26365_6_gram17_run0Rows.map Grid.ofRows
private theorem box26365_6_gram17_run0_eq : (box26365_6_gram16_left.bind (run row26365Orientation.signs 26 0xb28787b2a821b28787b2a261b287a1868761a8219140a1657194907271427042652191409130a27652937692749290729642a261)) = box26365_6_gram17_run0 := by decide +kernel

private theorem box26365_6_gram17_run : box26365_6_gram16_left.bind (run row26365Orientation.signs 26 0xb28787b2a821b28787b2a261b287a1868761a8219140a1657194907271427042652191409130a27652937692749290729642a261) = box26365_6_gram17_run0 :=
  box26365_6_gram17_run0_eq

private def box26365_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram17_run0 0 0 2 4 (-136427531733736) false).map Grid.toRows)
private def box26365_6_gram17_left : Option (Grid 12) := box26365_6_gram17_leftRows.map Grid.ofRows
private theorem box26365_6_gram17_left_eq : splitChild? row26365Orientation.signs box26365_6_gram17_run0 0 0 2 4 (-136427531733736) false = box26365_6_gram17_left := by decide +kernel

private def box26365_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram17_run0 0 0 2 4 (-136427531733736) true).map Grid.toRows)
private def box26365_6_gram17_right : Option (Grid 12) := box26365_6_gram17_rightRows.map Grid.ofRows
private theorem box26365_6_gram17_right_eq : splitChild? row26365Orientation.signs box26365_6_gram17_run0 0 0 2 4 (-136427531733736) true = box26365_6_gram17_right := by decide +kernel

private def box26365_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram17_left.bind (run row26365Orientation.signs 10 0x852185ba5293b53281328261a821532132402140))).map Grid.toRows)
private def box26365_6_gram18_run0 : Option (Grid 12) := box26365_6_gram18_run0Rows.map Grid.ofRows
private theorem box26365_6_gram18_run0_eq : (box26365_6_gram17_left.bind (run row26365Orientation.signs 10 0x852185ba5293b53281328261a821532132402140)) = box26365_6_gram18_run0 := by decide +kernel

private theorem box26365_6_gram18_run : box26365_6_gram17_left.bind (run row26365Orientation.signs 10 0x852185ba5293b53281328261a821532132402140) = box26365_6_gram18_run0 :=
  box26365_6_gram18_run0_eq

def box26365_6_gram18 : Tree 12 := .close 10 0x852185ba5293b53281328261a821532132402140
private theorem box26365_6_gram18_checked : box26365_6_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram18_run (by decide +kernel)

private def box26365_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram17_right.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182b7b287b1a6a186b1a5a165b48387b2b53265a1b28187618261a821b321b287b1a67196a186b1a5a165619487b27642714265a187618261a82191407196a1866194a27476927492964271429042b532))).map Grid.toRows)
private def box26365_6_gram19_run0 : Option (Grid 12) := box26365_6_gram19_run0Rows.map Grid.ofRows
private theorem box26365_6_gram19_run0_eq : (box26365_6_gram17_right.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182b7b287b1a6a186b1a5a165b48387b2b53265a1b28187618261a821b321b287b1a67196a186b1a5a165619487b27642714265a187618261a82191407196a1866194a27476927492964271429042b532)) = box26365_6_gram19_run0 := by decide +kernel

private def box26365_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram19_run0.bind (run row26365Orientation.signs 16 0xb043b392b382b082b972b472b072b28182b7b287b1a6a186b1a5a165b48387b2))).map Grid.toRows)
private def box26365_6_gram19_run32 : Option (Grid 12) := box26365_6_gram19_run32Rows.map Grid.ofRows
private theorem box26365_6_gram19_run32_eq : (box26365_6_gram19_run0.bind (run row26365Orientation.signs 16 0xb043b392b382b082b972b472b072b28182b7b287b1a6a186b1a5a165b48387b2)) = box26365_6_gram19_run32 := by decide +kernel

private theorem box26365_6_gram19_run : box26365_6_gram17_right.bind (run row26365Orientation.signs 48 0xb043b392b382b082b972b472b072b28182b7b287b1a6a186b1a5a165b48387b2b53265a1b28187618261a821b321b287b1a67196a186b1a5a165619487b27642714265a187618261a82191407196a1866194a27476927492964271429042b532) = box26365_6_gram19_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0xb043b392b382b082b972b472b072b28182b7b287b1a6a186b1a5a165b48387b2b53265a1b28187618261a821b321b287b1a67196a186b1a5a165619487b27642714265a187618261a82191407196a1866194a27476927492964271429042b532 box26365_6_gram19_run0_eq (box26365_6_gram19_run32_eq)

def box26365_6_gram19 : Tree 12 := .close 48 0xb043b392b382b082b972b472b072b28182b7b287b1a6a186b1a5a165b48387b2b53265a1b28187618261a821b321b287b1a67196a186b1a5a165619487b27642714265a187618261a82191407196a1866194a27476927492964271429042b532
private theorem box26365_6_gram19_checked : box26365_6_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram19_run (by decide +kernel)

def box26365_6_gram17 : Tree 12 := .split 26 0xb28787b2a821b28787b2a261b287a1868761a8219140a1657194907271427042652191409130a27652937692749290729642a261 2 4 (-136427531733736) box26365_6_gram18 box26365_6_gram19
private theorem box26365_6_gram17_checked : box26365_6_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram17_run box26365_6_gram17_left_eq box26365_6_gram17_right_eq box26365_6_gram18_checked box26365_6_gram19_checked

private def box26365_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram16_right.bind (run row26365Orientation.signs 32 0x85bab28787b2b532b28787b2b28787b2a165529365a1a8215321a297b287a165529387b2a74265a18761a2515321b2877196a18652938761a82153219140a297a186a16571945293a742714265a1a2519041a821532191409130a297a1865293769274929072a7429642a261a821))).map Grid.toRows)
private def box26365_6_gram20_run0 : Option (Grid 12) := box26365_6_gram20_run0Rows.map Grid.ofRows
private theorem box26365_6_gram20_run0_eq : (box26365_6_gram16_right.bind (run row26365Orientation.signs 32 0x85bab28787b2b532b28787b2b28787b2a165529365a1a8215321a297b287a165529387b2a74265a18761a2515321b2877196a18652938761a82153219140a297a186a16571945293a742714265a1a2519041a821532191409130a297a1865293769274929072a7429642a261a821)) = box26365_6_gram20_run0 := by decide +kernel

private def box26365_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram20_run0.bind (run row26365Orientation.signs 23 0x85bab28787b2b532b28787b2b28787b2a165529365a1a8215321a297b287a165529387b2a74265a18761a2515321))).map Grid.toRows)
private def box26365_6_gram20_run32 : Option (Grid 12) := box26365_6_gram20_run32Rows.map Grid.ofRows
private theorem box26365_6_gram20_run32_eq : (box26365_6_gram20_run0.bind (run row26365Orientation.signs 23 0x85bab28787b2b532b28787b2b28787b2a165529365a1a8215321a297b287a165529387b2a74265a18761a2515321)) = box26365_6_gram20_run32 := by decide +kernel

private theorem box26365_6_gram20_run : box26365_6_gram16_right.bind (run row26365Orientation.signs 55 0x85bab28787b2b532b28787b2b28787b2a165529365a1a8215321a297b287a165529387b2a74265a18761a2515321b2877196a18652938761a82153219140a297a186a16571945293a742714265a1a2519041a821532191409130a297a1865293769274929072a7429642a261a821) = box26365_6_gram20_run32 :=
  run_from_eq row26365Orientation.signs 32 23 0x85bab28787b2b532b28787b2b28787b2a165529365a1a8215321a297b287a165529387b2a74265a18761a2515321b2877196a18652938761a82153219140a297a186a16571945293a742714265a1a2519041a821532191409130a297a1865293769274929072a7429642a261a821 box26365_6_gram20_run0_eq (box26365_6_gram20_run32_eq)

private def box26365_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram20_run32 0 0 2 4 (-136427531733736) false).map Grid.toRows)
private def box26365_6_gram20_left : Option (Grid 12) := box26365_6_gram20_leftRows.map Grid.ofRows
private theorem box26365_6_gram20_left_eq : splitChild? row26365Orientation.signs box26365_6_gram20_run32 0 0 2 4 (-136427531733736) false = box26365_6_gram20_left := by decide +kernel

private def box26365_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram20_run32 0 0 2 4 (-136427531733736) true).map Grid.toRows)
private def box26365_6_gram20_right : Option (Grid 12) := box26365_6_gram20_rightRows.map Grid.ofRows
private theorem box26365_6_gram20_right_eq : splitChild? row26365Orientation.signs box26365_6_gram20_run32 0 0 2 4 (-136427531733736) true = box26365_6_gram20_right := by decide +kernel

private def box26365_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram20_left.bind (run row26365Orientation.signs 10 0x2183215353828152528182618521532132402140))).map Grid.toRows)
private def box26365_6_gram21_run0 : Option (Grid 12) := box26365_6_gram21_run0Rows.map Grid.ofRows
private theorem box26365_6_gram21_run0_eq : (box26365_6_gram20_left.bind (run row26365Orientation.signs 10 0x2183215353828152528182618521532132402140)) = box26365_6_gram21_run0 := by decide +kernel

private theorem box26365_6_gram21_run : box26365_6_gram20_left.bind (run row26365Orientation.signs 10 0x2183215353828152528182618521532132402140) = box26365_6_gram21_run0 :=
  box26365_6_gram21_run0_eq

def box26365_6_gram21 : Tree 12 := .close 10 0x2183215353828152528182618521532132402140
private theorem box26365_6_gram21_checked : box26365_6_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram21_run (by decide +kernel)

private def box26365_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram20_right.bind (run row26365Orientation.signs 32 0xb392b382b972b28182b7b287b1a5a165b1a4b48387b2b382b3728152b53265a1b28187618521b32185ba82b7b2877196b1a5a165736487b276427142b53265a1b2818761a821a297b1a67196a186b1a56394619476927492a74296427142b532))).map Grid.toRows)
private def box26365_6_gram22_run0 : Option (Grid 12) := box26365_6_gram22_run0Rows.map Grid.ofRows
private theorem box26365_6_gram22_run0_eq : (box26365_6_gram20_right.bind (run row26365Orientation.signs 32 0xb392b382b972b28182b7b287b1a5a165b1a4b48387b2b382b3728152b53265a1b28187618521b32185ba82b7b2877196b1a5a165736487b276427142b53265a1b2818761a821a297b1a67196a186b1a56394619476927492a74296427142b532)) = box26365_6_gram22_run0 := by decide +kernel

private def box26365_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram22_run0.bind (run row26365Orientation.signs 16 0xb392b382b972b28182b7b287b1a5a165b1a4b48387b2b382b3728152b53265a1))).map Grid.toRows)
private def box26365_6_gram22_run32 : Option (Grid 12) := box26365_6_gram22_run32Rows.map Grid.ofRows
private theorem box26365_6_gram22_run32_eq : (box26365_6_gram22_run0.bind (run row26365Orientation.signs 16 0xb392b382b972b28182b7b287b1a5a165b1a4b48387b2b382b3728152b53265a1)) = box26365_6_gram22_run32 := by decide +kernel

private theorem box26365_6_gram22_run : box26365_6_gram20_right.bind (run row26365Orientation.signs 48 0xb392b382b972b28182b7b287b1a5a165b1a4b48387b2b382b3728152b53265a1b28187618521b32185ba82b7b2877196b1a5a165736487b276427142b53265a1b2818761a821a297b1a67196a186b1a56394619476927492a74296427142b532) = box26365_6_gram22_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0xb392b382b972b28182b7b287b1a5a165b1a4b48387b2b382b3728152b53265a1b28187618521b32185ba82b7b2877196b1a5a165736487b276427142b53265a1b2818761a821a297b1a67196a186b1a56394619476927492a74296427142b532 box26365_6_gram22_run0_eq (box26365_6_gram22_run32_eq)

def box26365_6_gram22 : Tree 12 := .close 48 0xb392b382b972b28182b7b287b1a5a165b1a4b48387b2b382b3728152b53265a1b28187618521b32185ba82b7b2877196b1a5a165736487b276427142b53265a1b2818761a821a297b1a67196a186b1a56394619476927492a74296427142b532
private theorem box26365_6_gram22_checked : box26365_6_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram22_run (by decide +kernel)

def box26365_6_gram20 : Tree 12 := .split 55 0x85bab28787b2b532b28787b2b28787b2a165529365a1a8215321a297b287a165529387b2a74265a18761a2515321b2877196a18652938761a82153219140a297a186a16571945293a742714265a1a2519041a821532191409130a297a1865293769274929072a7429642a261a821 2 4 (-136427531733736) box26365_6_gram21 box26365_6_gram22
private theorem box26365_6_gram20_checked : box26365_6_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram20_run box26365_6_gram20_left_eq box26365_6_gram20_right_eq box26365_6_gram21_checked box26365_6_gram22_checked

def box26365_6_gram16 : Tree 12 := .split 14 0xa186a1657042a261a82165215321a165529380437492843232402140 2 9 (-171440842036844) box26365_6_gram17 box26365_6_gram20
private theorem box26365_6_gram16_checked : box26365_6_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram16_run box26365_6_gram16_left_eq box26365_6_gram16_right_eq box26365_6_gram17_checked box26365_6_gram20_checked

private theorem box26365_6_gram23_run : box26365_6_gram15_right.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram15_right :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram15_right

private def box26365_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram15_right 0 0 2 9 (-171440842036844) false).map Grid.toRows)
private def box26365_6_gram23_left : Option (Grid 12) := box26365_6_gram23_leftRows.map Grid.ofRows
private theorem box26365_6_gram23_left_eq : splitChild? row26365Orientation.signs box26365_6_gram15_right 0 0 2 9 (-171440842036844) false = box26365_6_gram23_left := by decide +kernel

private def box26365_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram15_right 0 0 2 9 (-171440842036844) true).map Grid.toRows)
private def box26365_6_gram23_right : Option (Grid 12) := box26365_6_gram23_rightRows.map Grid.ofRows
private theorem box26365_6_gram23_right_eq : splitChild? row26365Orientation.signs box26365_6_gram15_right 0 0 2 9 (-171440842036844) true = box26365_6_gram23_right := by decide +kernel

private def box26365_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram23_left.bind (run row26365Orientation.signs 6 0xa186a821a165907270427492))).map Grid.toRows)
private def box26365_6_gram24_run0 : Option (Grid 12) := box26365_6_gram24_run0Rows.map Grid.ofRows
private theorem box26365_6_gram24_run0_eq : (box26365_6_gram23_left.bind (run row26365Orientation.signs 6 0xa186a821a165907270427492)) = box26365_6_gram24_run0 := by decide +kernel

private theorem box26365_6_gram24_run : box26365_6_gram23_left.bind (run row26365Orientation.signs 6 0xa186a821a165907270427492) = box26365_6_gram24_run0 :=
  box26365_6_gram24_run0_eq

private def box26365_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram24_run0 0 0 2 4 (-118544648406592) false).map Grid.toRows)
private def box26365_6_gram24_left : Option (Grid 12) := box26365_6_gram24_leftRows.map Grid.ofRows
private theorem box26365_6_gram24_left_eq : splitChild? row26365Orientation.signs box26365_6_gram24_run0 0 0 2 4 (-118544648406592) false = box26365_6_gram24_left := by decide +kernel

private def box26365_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram24_run0 0 0 2 4 (-118544648406592) true).map Grid.toRows)
private def box26365_6_gram24_right : Option (Grid 12) := box26365_6_gram24_rightRows.map Grid.ofRows
private theorem box26365_6_gram24_right_eq : splitChild? row26365Orientation.signs box26365_6_gram24_run0 0 0 2 4 (-118544648406592) true = box26365_6_gram24_right := by decide +kernel

private def box26365_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram24_left.bind (run row26365Orientation.signs 32 0xa16565a36593a382a162a352614252a1a861a2618261a2513241a8216321532163402140a310a186a16561942194a064659352936042a8219340634091409130a16563946094a2746593749296429042a26132402140))).map Grid.toRows)
private def box26365_6_gram25_run0 : Option (Grid 12) := box26365_6_gram25_run0Rows.map Grid.ofRows
private theorem box26365_6_gram25_run0_eq : (box26365_6_gram24_left.bind (run row26365Orientation.signs 32 0xa16565a36593a382a162a352614252a1a861a2618261a2513241a8216321532163402140a310a186a16561942194a064659352936042a8219340634091409130a16563946094a2746593749296429042a26132402140)) = box26365_6_gram25_run0 := by decide +kernel

private def box26365_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram25_run0.bind (run row26365Orientation.signs 11 0xa16565a36593a382a162a352614252a1a861a2618261))).map Grid.toRows)
private def box26365_6_gram25_run32 : Option (Grid 12) := box26365_6_gram25_run32Rows.map Grid.ofRows
private theorem box26365_6_gram25_run32_eq : (box26365_6_gram25_run0.bind (run row26365Orientation.signs 11 0xa16565a36593a382a162a352614252a1a861a2618261)) = box26365_6_gram25_run32 := by decide +kernel

private theorem box26365_6_gram25_run : box26365_6_gram24_left.bind (run row26365Orientation.signs 43 0xa16565a36593a382a162a352614252a1a861a2618261a2513241a8216321532163402140a310a186a16561942194a064659352936042a8219340634091409130a16563946094a2746593749296429042a26132402140) = box26365_6_gram25_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0xa16565a36593a382a162a352614252a1a861a2618261a2513241a8216321532163402140a310a186a16561942194a064659352936042a8219340634091409130a16563946094a2746593749296429042a26132402140 box26365_6_gram25_run0_eq (box26365_6_gram25_run32_eq)

def box26365_6_gram25 : Tree 12 := .close 43 0xa16565a36593a382a162a352614252a1a861a2618261a2513241a8216321532163402140a310a186a16561942194a064659352936042a8219340634091409130a16563946094a2746593749296429042a26132402140
private theorem box26365_6_gram25_checked : box26365_6_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram25_run (by decide +kernel)

private def box26365_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram24_right.bind (run row26365Orientation.signs 32 0xa16565a36593a382a162a3526142a861a2618261a251a821a32163215321634032402140a386a186a16561942194659352936042a82132909340634091409130a16563946094a274a2646593749296429042))).map Grid.toRows)
private def box26365_6_gram26_run0 : Option (Grid 12) := box26365_6_gram26_run0Rows.map Grid.ofRows
private theorem box26365_6_gram26_run0_eq : (box26365_6_gram24_right.bind (run row26365Orientation.signs 32 0xa16565a36593a382a162a3526142a861a2618261a251a821a32163215321634032402140a386a186a16561942194659352936042a82132909340634091409130a16563946094a274a2646593749296429042)) = box26365_6_gram26_run0 := by decide +kernel

private def box26365_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram26_run0.bind (run row26365Orientation.signs 9 0xa16565a36593a382a162a3526142a861a261))).map Grid.toRows)
private def box26365_6_gram26_run32 : Option (Grid 12) := box26365_6_gram26_run32Rows.map Grid.ofRows
private theorem box26365_6_gram26_run32_eq : (box26365_6_gram26_run0.bind (run row26365Orientation.signs 9 0xa16565a36593a382a162a3526142a861a261)) = box26365_6_gram26_run32 := by decide +kernel

private theorem box26365_6_gram26_run : box26365_6_gram24_right.bind (run row26365Orientation.signs 41 0xa16565a36593a382a162a3526142a861a2618261a251a821a32163215321634032402140a386a186a16561942194659352936042a82132909340634091409130a16563946094a274a2646593749296429042) = box26365_6_gram26_run32 :=
  run_from_eq row26365Orientation.signs 32 9 0xa16565a36593a382a162a3526142a861a2618261a251a821a32163215321634032402140a386a186a16561942194659352936042a82132909340634091409130a16563946094a274a2646593749296429042 box26365_6_gram26_run0_eq (box26365_6_gram26_run32_eq)

def box26365_6_gram26 : Tree 12 := .close 41 0xa16565a36593a382a162a3526142a861a2618261a251a821a32163215321634032402140a386a186a16561942194659352936042a82132909340634091409130a16563946094a274a2646593749296429042
private theorem box26365_6_gram26_checked : box26365_6_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram26_run (by decide +kernel)

def box26365_6_gram24 : Tree 12 := .split 6 0xa186a821a165907270427492 2 4 (-118544648406592) box26365_6_gram25 box26365_6_gram26
private theorem box26365_6_gram24_checked : box26365_6_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram24_run box26365_6_gram24_left_eq box26365_6_gram24_right_eq box26365_6_gram25_checked box26365_6_gram26_checked

private def box26365_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram23_right.bind (run row26365Orientation.signs 13 0xa26191409130a18690727042a821a297a165a764659374929642))).map Grid.toRows)
private def box26365_6_gram27_run0 : Option (Grid 12) := box26365_6_gram27_run0Rows.map Grid.ofRows
private theorem box26365_6_gram27_run0_eq : (box26365_6_gram23_right.bind (run row26365Orientation.signs 13 0xa26191409130a18690727042a821a297a165a764659374929642)) = box26365_6_gram27_run0 := by decide +kernel

private theorem box26365_6_gram27_run : box26365_6_gram23_right.bind (run row26365Orientation.signs 13 0xa26191409130a18690727042a821a297a165a764659374929642) = box26365_6_gram27_run0 :=
  box26365_6_gram27_run0_eq

private def box26365_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram27_run0 0 0 2 4 (-118544648406592) false).map Grid.toRows)
private def box26365_6_gram27_left : Option (Grid 12) := box26365_6_gram27_leftRows.map Grid.ofRows
private theorem box26365_6_gram27_left_eq : splitChild? row26365Orientation.signs box26365_6_gram27_run0 0 0 2 4 (-118544648406592) false = box26365_6_gram27_left := by decide +kernel

private def box26365_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram27_run0 0 0 2 4 (-118544648406592) true).map Grid.toRows)
private def box26365_6_gram27_right : Option (Grid 12) := box26365_6_gram27_rightRows.map Grid.ofRows
private theorem box26365_6_gram27_right_eq : splitChild? row26365Orientation.signs box26365_6_gram27_run0 0 0 2 4 (-118544648406592) true = box26365_6_gram27_right := by decide +kernel

private def box26365_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram27_left.bind (run row26365Orientation.signs 22 0x61a56593532193406340a1866194219460949042a8219140a2976394219452939072a7429642704260423240))).map Grid.toRows)
private def box26365_6_gram28_run0 : Option (Grid 12) := box26365_6_gram28_run0Rows.map Grid.ofRows
private theorem box26365_6_gram28_run0_eq : (box26365_6_gram27_left.bind (run row26365Orientation.signs 22 0x61a56593532193406340a1866194219460949042a8219140a2976394219452939072a7429642704260423240)) = box26365_6_gram28_run0 := by decide +kernel

private theorem box26365_6_gram28_run : box26365_6_gram27_left.bind (run row26365Orientation.signs 22 0x61a56593532193406340a1866194219460949042a8219140a2976394219452939072a7429642704260423240) = box26365_6_gram28_run0 :=
  box26365_6_gram28_run0_eq

def box26365_6_gram28 : Tree 12 := .close 22 0x61a56593532193406340a1866194219460949042a8219140a2976394219452939072a7429642704260423240
private theorem box26365_6_gram28_checked : box26365_6_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram28_run (by decide +kernel)

private def box26365_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram27_right.bind (run row26365Orientation.signs 11 0x61a5659393406340a18663946194609496429042a821))).map Grid.toRows)
private def box26365_6_gram29_run0 : Option (Grid 12) := box26365_6_gram29_run0Rows.map Grid.ofRows
private theorem box26365_6_gram29_run0_eq : (box26365_6_gram27_right.bind (run row26365Orientation.signs 11 0x61a5659393406340a18663946194609496429042a821)) = box26365_6_gram29_run0 := by decide +kernel

private theorem box26365_6_gram29_run : box26365_6_gram27_right.bind (run row26365Orientation.signs 11 0x61a5659393406340a18663946194609496429042a821) = box26365_6_gram29_run0 :=
  box26365_6_gram29_run0_eq

def box26365_6_gram29 : Tree 12 := .close 11 0x61a5659393406340a18663946194609496429042a821
private theorem box26365_6_gram29_checked : box26365_6_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram29_run (by decide +kernel)

def box26365_6_gram27 : Tree 12 := .split 13 0xa26191409130a18690727042a821a297a165a764659374929642 2 4 (-118544648406592) box26365_6_gram28 box26365_6_gram29
private theorem box26365_6_gram27_checked : box26365_6_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram27_run box26365_6_gram27_left_eq box26365_6_gram27_right_eq box26365_6_gram28_checked box26365_6_gram29_checked

def box26365_6_gram23 : Tree 12 := .split 0 0x0 2 9 (-171440842036844) box26365_6_gram24 box26365_6_gram27
private theorem box26365_6_gram23_checked : box26365_6_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram23_run box26365_6_gram23_left_eq box26365_6_gram23_right_eq box26365_6_gram24_checked box26365_6_gram27_checked

def box26365_6_gram15 : Tree 12 := .split 0 0x0 2 4 (-127486090070164) box26365_6_gram16 box26365_6_gram23
private theorem box26365_6_gram15_checked : box26365_6_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram15_run box26365_6_gram15_left_eq box26365_6_gram15_right_eq box26365_6_gram16_checked box26365_6_gram23_checked

def box26365_6_gram5 : Tree 12 := .split 0 0x0 2 9 (-183085206186910) box26365_6_gram6 box26365_6_gram15
private theorem box26365_6_gram5_checked : box26365_6_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram5_run box26365_6_gram5_left_eq box26365_6_gram5_right_eq box26365_6_gram6_checked box26365_6_gram15_checked

def box26365_6_gram3 : Tree 12 := .split 0 0x0 2 4 (-145368973397308) box26365_6_gram4 box26365_6_gram5
theorem box26365_6_gram3_checked : box26365_6_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram3_run box26365_6_gram3_left_eq box26365_6_gram3_right_eq box26365_6_gram4_checked box26365_6_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
