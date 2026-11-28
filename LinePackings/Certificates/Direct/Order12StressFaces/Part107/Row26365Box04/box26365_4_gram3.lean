module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.Bounds

/-! # Gram checks for row 26365 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_4_gram3_run : box26365_4_gram2_left.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram2_left :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram2_left

private def box26365_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram2_left 0 0 2 4 (-147453677689374) false).map Grid.toRows)
private def box26365_4_gram3_left : Option (Grid 12) := box26365_4_gram3_leftRows.map Grid.ofRows
private theorem box26365_4_gram3_left_eq : splitChild? row26365Orientation.signs box26365_4_gram2_left 0 0 2 4 (-147453677689374) false = box26365_4_gram3_left := by decide +kernel

private def box26365_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram2_left 0 0 2 4 (-147453677689374) true).map Grid.toRows)
private def box26365_4_gram3_right : Option (Grid 12) := box26365_4_gram3_rightRows.map Grid.ofRows
private theorem box26365_4_gram3_right_eq : splitChild? row26365Orientation.signs box26365_4_gram2_left 0 0 2 4 (-147453677689374) true = box26365_4_gram3_right := by decide +kernel

private def box26365_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram3_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_4_gram4_run0 : Option (Grid 12) := box26365_4_gram4_run0Rows.map Grid.ofRows
private theorem box26365_4_gram4_run0_eq : (box26365_4_gram3_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_4_gram4_run0 := by decide +kernel

private theorem box26365_4_gram4_run : box26365_4_gram3_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_4_gram4_run0 :=
  box26365_4_gram4_run0_eq

def box26365_4_gram4 : Tree 12 := .close 1 0x4120
private theorem box26365_4_gram4_checked : box26365_4_gram4.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram4_run (by decide +kernel)

private theorem box26365_4_gram5_run : box26365_4_gram3_right.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram3_right :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram3_right

private def box26365_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram3_right 0 0 2 9 (-182168797330019) false).map Grid.toRows)
private def box26365_4_gram5_left : Option (Grid 12) := box26365_4_gram5_leftRows.map Grid.ofRows
private theorem box26365_4_gram5_left_eq : splitChild? row26365Orientation.signs box26365_4_gram3_right 0 0 2 9 (-182168797330019) false = box26365_4_gram5_left := by decide +kernel

private def box26365_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram3_right 0 0 2 9 (-182168797330019) true).map Grid.toRows)
private def box26365_4_gram5_right : Option (Grid 12) := box26365_4_gram5_rightRows.map Grid.ofRows
private theorem box26365_4_gram5_right_eq : splitChild? row26365Orientation.signs box26365_4_gram3_right 0 0 2 9 (-182168797330019) true = box26365_4_gram5_right := by decide +kernel

private theorem box26365_4_gram6_run : box26365_4_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram5_left

private def box26365_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram5_left 0 0 2 4 (-128863722256698) false).map Grid.toRows)
private def box26365_4_gram6_left : Option (Grid 12) := box26365_4_gram6_leftRows.map Grid.ofRows
private theorem box26365_4_gram6_left_eq : splitChild? row26365Orientation.signs box26365_4_gram5_left 0 0 2 4 (-128863722256698) false = box26365_4_gram6_left := by decide +kernel

private def box26365_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram5_left 0 0 2 4 (-128863722256698) true).map Grid.toRows)
private def box26365_4_gram6_right : Option (Grid 12) := box26365_4_gram6_rightRows.map Grid.ofRows
private theorem box26365_4_gram6_right_eq : splitChild? row26365Orientation.signs box26365_4_gram5_left 0 0 2 4 (-128863722256698) true = box26365_4_gram6_right := by decide +kernel

private def box26365_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram6_left.bind (run row26365Orientation.signs 22 0xb287a18687b2a261a821b287a1868761a261a821a16576427142704265217120529374926042843232402140))).map Grid.toRows)
private def box26365_4_gram7_run0 : Option (Grid 12) := box26365_4_gram7_run0Rows.map Grid.ofRows
private theorem box26365_4_gram7_run0_eq : (box26365_4_gram6_left.bind (run row26365Orientation.signs 22 0xb287a18687b2a261a821b287a1868761a261a821a16576427142704265217120529374926042843232402140)) = box26365_4_gram7_run0 := by decide +kernel

private theorem box26365_4_gram7_run : box26365_4_gram6_left.bind (run row26365Orientation.signs 22 0xb287a18687b2a261a821b287a1868761a261a821a16576427142704265217120529374926042843232402140) = box26365_4_gram7_run0 :=
  box26365_4_gram7_run0_eq

private def box26365_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram7_run0 0 0 2 9 (-193901930001598) false).map Grid.toRows)
private def box26365_4_gram7_left : Option (Grid 12) := box26365_4_gram7_leftRows.map Grid.ofRows
private theorem box26365_4_gram7_left_eq : splitChild? row26365Orientation.signs box26365_4_gram7_run0 0 0 2 9 (-193901930001598) false = box26365_4_gram7_left := by decide +kernel

private def box26365_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram7_run0 0 0 2 9 (-193901930001598) true).map Grid.toRows)
private def box26365_4_gram7_right : Option (Grid 12) := box26365_4_gram7_rightRows.map Grid.ofRows
private theorem box26365_4_gram7_right_eq : splitChild? row26365Orientation.signs box26365_4_gram7_run0 0 0 2 9 (-193901930001598) true = box26365_4_gram7_right := by decide +kernel

private def box26365_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram7_left.bind (run row26365Orientation.signs 32 0xb483b392b382b972b472b28182b7b287b1a6a186b1a5a1656194219487b29162b53265a1b28187618261a821b32191407120b287b1a6a186b1a5a165619421949072b352764271427042b5328761a821652191409130a2745293769274929072916290629642))).map Grid.toRows)
private def box26365_4_gram8_run0 : Option (Grid 12) := box26365_4_gram8_run0Rows.map Grid.ofRows
private theorem box26365_4_gram8_run0_eq : (box26365_4_gram7_left.bind (run row26365Orientation.signs 32 0xb483b392b382b972b472b28182b7b287b1a6a186b1a5a1656194219487b29162b53265a1b28187618261a821b32191407120b287b1a6a186b1a5a165619421949072b352764271427042b5328761a821652191409130a2745293769274929072916290629642)) = box26365_4_gram8_run0 := by decide +kernel

private def box26365_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram8_run0.bind (run row26365Orientation.signs 19 0xb483b392b382b972b472b28182b7b287b1a6a186b1a5a1656194219487b29162b53265a1b281))).map Grid.toRows)
private def box26365_4_gram8_run32 : Option (Grid 12) := box26365_4_gram8_run32Rows.map Grid.ofRows
private theorem box26365_4_gram8_run32_eq : (box26365_4_gram8_run0.bind (run row26365Orientation.signs 19 0xb483b392b382b972b472b28182b7b287b1a6a186b1a5a1656194219487b29162b53265a1b281)) = box26365_4_gram8_run32 := by decide +kernel

private theorem box26365_4_gram8_run : box26365_4_gram7_left.bind (run row26365Orientation.signs 51 0xb483b392b382b972b472b28182b7b287b1a6a186b1a5a1656194219487b29162b53265a1b28187618261a821b32191407120b287b1a6a186b1a5a165619421949072b352764271427042b5328761a821652191409130a2745293769274929072916290629642) = box26365_4_gram8_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0xb483b392b382b972b472b28182b7b287b1a6a186b1a5a1656194219487b29162b53265a1b28187618261a821b32191407120b287b1a6a186b1a5a165619421949072b352764271427042b5328761a821652191409130a2745293769274929072916290629642 box26365_4_gram8_run0_eq (box26365_4_gram8_run32_eq)

def box26365_4_gram8 : Tree 12 := .close 51 0xb483b392b382b972b472b28182b7b287b1a6a186b1a5a1656194219487b29162b53265a1b28187618261a821b32191407120b287b1a6a186b1a5a165619421949072b352764271427042b5328761a821652191409130a2745293769274929072916290629642
private theorem box26365_4_gram8_checked : box26365_4_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram8_run (by decide +kernel)

private def box26365_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram7_right.bind (run row26365Orientation.signs 32 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b382b53265a1b281a261a8215321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b352b53265a1b281a261a8215321b287b1a6a186b1a5a165529387b2b53265a1b2818761a261a821b1a6a186b1a5a165b352b53265a1a261a8215321b287a186a165719461942194529387b2916265a18761a261a8219140b287a1867194619421949072714270428761a82191409130a274769274929072916290629642))).map Grid.toRows)
private def box26365_4_gram9_run0 : Option (Grid 12) := box26365_4_gram9_run0Rows.map Grid.ofRows
private theorem box26365_4_gram9_run0_eq : (box26365_4_gram7_right.bind (run row26365Orientation.signs 32 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b382b53265a1b281a261a8215321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b352b53265a1b281a261a8215321b287b1a6a186b1a5a165529387b2b53265a1b2818761a261a821b1a6a186b1a5a165b352b53265a1a261a8215321b287a186a165719461942194529387b2916265a18761a261a8219140b287a1867194619421949072714270428761a82191409130a274769274929072916290629642)) = box26365_4_gram9_run0 := by decide +kernel

private def box26365_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram9_run0.bind (run row26365Orientation.signs 32 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b382b53265a1b281a261a8215321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b352b53265a1b281a261a8215321b287b1a6a186b1a5a165529387b2b53265a1b2818761a261a821b1a6a186b1a5a165b352b53265a1a261a8215321b287))).map Grid.toRows)
private def box26365_4_gram9_run32 : Option (Grid 12) := box26365_4_gram9_run32Rows.map Grid.ofRows
private theorem box26365_4_gram9_run32_eq : (box26365_4_gram9_run0.bind (run row26365Orientation.signs 32 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b382b53265a1b281a261a8215321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b352b53265a1b281a261a8215321b287b1a6a186b1a5a165529387b2b53265a1b2818761a261a821b1a6a186b1a5a165b352b53265a1a261a8215321b287)) = box26365_4_gram9_run32 := by decide +kernel

private def box26365_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram9_run32.bind (run row26365Orientation.signs 32 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b382b53265a1b281a261a8215321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a1655293))).map Grid.toRows)
private def box26365_4_gram9_run64 : Option (Grid 12) := box26365_4_gram9_run64Rows.map Grid.ofRows
private theorem box26365_4_gram9_run64_eq : (box26365_4_gram9_run32.bind (run row26365Orientation.signs 32 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b382b53265a1b281a261a8215321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a1655293)) = box26365_4_gram9_run64 := by decide +kernel

private def box26365_4_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram9_run64.bind (run row26365Orientation.signs 32 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287))).map Grid.toRows)
private def box26365_4_gram9_run96 : Option (Grid 12) := box26365_4_gram9_run96Rows.map Grid.ofRows
private theorem box26365_4_gram9_run96_eq : (box26365_4_gram9_run64.bind (run row26365Orientation.signs 32 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287)) = box26365_4_gram9_run96 := by decide +kernel

private def box26365_4_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram9_run96.bind (run row26365Orientation.signs 18 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382))).map Grid.toRows)
private def box26365_4_gram9_run128 : Option (Grid 12) := box26365_4_gram9_run128Rows.map Grid.ofRows
private theorem box26365_4_gram9_run128_eq : (box26365_4_gram9_run96.bind (run row26365Orientation.signs 18 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382)) = box26365_4_gram9_run128 := by decide +kernel

private theorem box26365_4_gram9_run : box26365_4_gram7_right.bind (run row26365Orientation.signs 146 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b382b53265a1b281a261a8215321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b352b53265a1b281a261a8215321b287b1a6a186b1a5a165529387b2b53265a1b2818761a261a821b1a6a186b1a5a165b352b53265a1a261a8215321b287a186a165719461942194529387b2916265a18761a261a8219140b287a1867194619421949072714270428761a82191409130a274769274929072916290629642) = box26365_4_gram9_run128 :=
  run_from_eq row26365Orientation.signs 32 114 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b382b53265a1b281a261a8215321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b352b53265a1b281a261a8215321b287b1a6a186b1a5a165529387b2b53265a1b2818761a261a821b1a6a186b1a5a165b352b53265a1a261a8215321b287a186a165719461942194529387b2916265a18761a261a8219140b287a1867194619421949072714270428761a82191409130a274769274929072916290629642 box26365_4_gram9_run0_eq (run_from_eq row26365Orientation.signs 32 82 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b382b53265a1b281a261a8215321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b352b53265a1b281a261a8215321b287b1a6a186b1a5a165529387b2b53265a1b2818761a261a821b1a6a186b1a5a165b352b53265a1a261a8215321b287 box26365_4_gram9_run32_eq (run_from_eq row26365Orientation.signs 32 50 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b382b53265a1b281a261a8215321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a1655293 box26365_4_gram9_run64_eq (run_from_eq row26365Orientation.signs 32 18 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287 box26365_4_gram9_run96_eq (box26365_4_gram9_run128_eq))))

private def box26365_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram9_run128 0 0 2 4 (-138158699973036) false).map Grid.toRows)
private def box26365_4_gram9_left : Option (Grid 12) := box26365_4_gram9_leftRows.map Grid.ofRows
private theorem box26365_4_gram9_left_eq : splitChild? row26365Orientation.signs box26365_4_gram9_run128 0 0 2 4 (-138158699973036) false = box26365_4_gram9_left := by decide +kernel

private def box26365_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram9_run128 0 0 2 4 (-138158699973036) true).map Grid.toRows)
private def box26365_4_gram9_right : Option (Grid 12) := box26365_4_gram9_rightRows.map Grid.ofRows
private theorem box26365_4_gram9_right_eq : splitChild? row26365Orientation.signs box26365_4_gram9_run128 0 0 2 4 (-138158699973036) true = box26365_4_gram9_right := by decide +kernel

private def box26365_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram9_left.bind (run row26365Orientation.signs 9 0xb483b392b382b972b4728432b28132402140))).map Grid.toRows)
private def box26365_4_gram10_run0 : Option (Grid 12) := box26365_4_gram10_run0Rows.map Grid.ofRows
private theorem box26365_4_gram10_run0_eq : (box26365_4_gram9_left.bind (run row26365Orientation.signs 9 0xb483b392b382b972b4728432b28132402140)) = box26365_4_gram10_run0 := by decide +kernel

private theorem box26365_4_gram10_run : box26365_4_gram9_left.bind (run row26365Orientation.signs 9 0xb483b392b382b972b4728432b28132402140) = box26365_4_gram10_run0 :=
  box26365_4_gram10_run0_eq

def box26365_4_gram10 : Tree 12 := .close 9 0xb483b392b382b972b4728432b28132402140
private theorem box26365_4_gram10_checked : box26365_4_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram10_run (by decide +kernel)

private def box26365_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram9_right.bind (run row26365Orientation.signs 15 0xb186b1a5b1a46194b674b593b4837492b392b382b972b47296427642b281))).map Grid.toRows)
private def box26365_4_gram11_run0 : Option (Grid 12) := box26365_4_gram11_run0Rows.map Grid.ofRows
private theorem box26365_4_gram11_run0_eq : (box26365_4_gram9_right.bind (run row26365Orientation.signs 15 0xb186b1a5b1a46194b674b593b4837492b392b382b972b47296427642b281)) = box26365_4_gram11_run0 := by decide +kernel

private theorem box26365_4_gram11_run : box26365_4_gram9_right.bind (run row26365Orientation.signs 15 0xb186b1a5b1a46194b674b593b4837492b392b382b972b47296427642b281) = box26365_4_gram11_run0 :=
  box26365_4_gram11_run0_eq

def box26365_4_gram11 : Tree 12 := .close 15 0xb186b1a5b1a46194b674b593b4837492b392b382b972b47296427642b281
private theorem box26365_4_gram11_checked : box26365_4_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram11_run (by decide +kernel)

def box26365_4_gram9 : Tree 12 := .split 146 0x82b7b287b1a5b1a4b48387b2b382b532b281b321b287a186b1a5a165b1a4b48387b2b382b53265a1b281a821b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b382b53265a1b281a261a8215321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a261a821b287b1a6a186b1a5a165529387b2b352b53265a1b281a261a8215321b287b1a6a186b1a5a165529387b2b53265a1b2818761a261a821b1a6a186b1a5a165b352b53265a1a261a8215321b287a186a165719461942194529387b2916265a18761a261a8219140b287a1867194619421949072714270428761a82191409130a274769274929072916290629642 2 4 (-138158699973036) box26365_4_gram10 box26365_4_gram11
private theorem box26365_4_gram9_checked : box26365_4_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram9_run box26365_4_gram9_left_eq box26365_4_gram9_right_eq box26365_4_gram10_checked box26365_4_gram11_checked

def box26365_4_gram7 : Tree 12 := .split 22 0xb287a18687b2a261a821b287a1868761a261a821a16576427142704265217120529374926042843232402140 2 9 (-193901930001598) box26365_4_gram8 box26365_4_gram9
private theorem box26365_4_gram7_checked : box26365_4_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram7_run box26365_4_gram7_left_eq box26365_4_gram7_right_eq box26365_4_gram8_checked box26365_4_gram9_checked

private def box26365_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram6_right.bind (run row26365Orientation.signs 11 0xa18687b2a821b2878742a2616340a165659374929642))).map Grid.toRows)
private def box26365_4_gram12_run0 : Option (Grid 12) := box26365_4_gram12_run0Rows.map Grid.ofRows
private theorem box26365_4_gram12_run0_eq : (box26365_4_gram6_right.bind (run row26365Orientation.signs 11 0xa18687b2a821b2878742a2616340a165659374929642)) = box26365_4_gram12_run0 := by decide +kernel

private theorem box26365_4_gram12_run : box26365_4_gram6_right.bind (run row26365Orientation.signs 11 0xa18687b2a821b2878742a2616340a165659374929642) = box26365_4_gram12_run0 :=
  box26365_4_gram12_run0_eq

private def box26365_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram12_run0 0 0 2 9 (-193901930001598) false).map Grid.toRows)
private def box26365_4_gram12_left : Option (Grid 12) := box26365_4_gram12_leftRows.map Grid.ofRows
private theorem box26365_4_gram12_left_eq : splitChild? row26365Orientation.signs box26365_4_gram12_run0 0 0 2 9 (-193901930001598) false = box26365_4_gram12_left := by decide +kernel

private def box26365_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram12_run0 0 0 2 9 (-193901930001598) true).map Grid.toRows)
private def box26365_4_gram12_right : Option (Grid 12) := box26365_4_gram12_rightRows.map Grid.ofRows
private theorem box26365_4_gram12_right_eq : splitChild? row26365Orientation.signs box26365_4_gram12_run0 0 0 2 9 (-193901930001598) true = box26365_4_gram12_right := by decide +kernel

private def box26365_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram12_left.bind (run row26365Orientation.signs 32 0xb281b2718261218071a971b8b1a681a6a186b1a5a1656194b563804387b2b38265a16381876153618261a9518431b6a8b28781a6a18691a5a165619487b2916265a16381a86187618261a821b28781a6a186a16571946194219487b2916265a18761a2618261a821846063409140b287a186a165719461942194659390626042a82163409140913060949042a261a18690728742764271427042a821a165a274659374929642a261))).map Grid.toRows)
private def box26365_4_gram13_run0 : Option (Grid 12) := box26365_4_gram13_run0Rows.map Grid.ofRows
private theorem box26365_4_gram13_run0_eq : (box26365_4_gram12_left.bind (run row26365Orientation.signs 32 0xb281b2718261218071a971b8b1a681a6a186b1a5a1656194b563804387b2b38265a16381876153618261a9518431b6a8b28781a6a18691a5a165619487b2916265a16381a86187618261a821b28781a6a186a16571946194219487b2916265a18761a2618261a821846063409140b287a186a165719461942194659390626042a82163409140913060949042a261a18690728742764271427042a821a165a274659374929642a261)) = box26365_4_gram13_run0 := by decide +kernel

private def box26365_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram13_run0.bind (run row26365Orientation.signs 32 0xb281b2718261218071a971b8b1a681a6a186b1a5a1656194b563804387b2b38265a16381876153618261a9518431b6a8b28781a6a18691a5a165619487b2916265a16381a86187618261a821b28781a6a186a16571946194219487b2916265a18761a2618261a821))).map Grid.toRows)
private def box26365_4_gram13_run32 : Option (Grid 12) := box26365_4_gram13_run32Rows.map Grid.ofRows
private theorem box26365_4_gram13_run32_eq : (box26365_4_gram13_run0.bind (run row26365Orientation.signs 32 0xb281b2718261218071a971b8b1a681a6a186b1a5a1656194b563804387b2b38265a16381876153618261a9518431b6a8b28781a6a18691a5a165619487b2916265a16381a86187618261a821b28781a6a186a16571946194219487b2916265a18761a2618261a821)) = box26365_4_gram13_run32 := by decide +kernel

private def box26365_4_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram13_run32.bind (run row26365Orientation.signs 20 0xb281b2718261218071a971b8b1a681a6a186b1a5a1656194b563804387b2b38265a1638187615361))).map Grid.toRows)
private def box26365_4_gram13_run64 : Option (Grid 12) := box26365_4_gram13_run64Rows.map Grid.ofRows
private theorem box26365_4_gram13_run64_eq : (box26365_4_gram13_run32.bind (run row26365Orientation.signs 20 0xb281b2718261218071a971b8b1a681a6a186b1a5a1656194b563804387b2b38265a1638187615361)) = box26365_4_gram13_run64 := by decide +kernel

private theorem box26365_4_gram13_run : box26365_4_gram12_left.bind (run row26365Orientation.signs 84 0xb281b2718261218071a971b8b1a681a6a186b1a5a1656194b563804387b2b38265a16381876153618261a9518431b6a8b28781a6a18691a5a165619487b2916265a16381a86187618261a821b28781a6a186a16571946194219487b2916265a18761a2618261a821846063409140b287a186a165719461942194659390626042a82163409140913060949042a261a18690728742764271427042a821a165a274659374929642a261) = box26365_4_gram13_run64 :=
  run_from_eq row26365Orientation.signs 32 52 0xb281b2718261218071a971b8b1a681a6a186b1a5a1656194b563804387b2b38265a16381876153618261a9518431b6a8b28781a6a18691a5a165619487b2916265a16381a86187618261a821b28781a6a186a16571946194219487b2916265a18761a2618261a821846063409140b287a186a165719461942194659390626042a82163409140913060949042a261a18690728742764271427042a821a165a274659374929642a261 box26365_4_gram13_run0_eq (run_from_eq row26365Orientation.signs 32 20 0xb281b2718261218071a971b8b1a681a6a186b1a5a1656194b563804387b2b38265a16381876153618261a9518431b6a8b28781a6a18691a5a165619487b2916265a16381a86187618261a821b28781a6a186a16571946194219487b2916265a18761a2618261a821 box26365_4_gram13_run32_eq (box26365_4_gram13_run64_eq))

def box26365_4_gram13 : Tree 12 := .close 84 0xb281b2718261218071a971b8b1a681a6a186b1a5a1656194b563804387b2b38265a16381876153618261a9518431b6a8b28781a6a18691a5a165619487b2916265a16381a86187618261a821b28781a6a186a16571946194219487b2916265a18761a2618261a821846063409140b287a186a165719461942194659390626042a82163409140913060949042a261a18690728742764271427042a821a165a274659374929642a261
private theorem box26365_4_gram13_checked : box26365_4_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram13_run (by decide +kernel)

private def box26365_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram12_right.bind (run row26365Orientation.signs 32 0xb172b132b2818261b3213240b287b1a681a6a186b1a5a16587b2b382a8427142b53265a152a18761a2618261324153212140b287a186a16571946194219487646593529387b2a82184609340634091409130b287a1656094659387b29042a2616340b287a1866094907271427042a821a1656394a2746593769274929642a261))).map Grid.toRows)
private def box26365_4_gram14_run0 : Option (Grid 12) := box26365_4_gram14_run0Rows.map Grid.ofRows
private theorem box26365_4_gram14_run0_eq : (box26365_4_gram12_right.bind (run row26365Orientation.signs 32 0xb172b132b2818261b3213240b287b1a681a6a186b1a5a16587b2b382a8427142b53265a152a18761a2618261324153212140b287a186a16571946194219487646593529387b2a82184609340634091409130b287a1656094659387b29042a2616340b287a1866094907271427042a821a1656394a2746593769274929642a261)) = box26365_4_gram14_run0 := by decide +kernel

private def box26365_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram14_run0.bind (run row26365Orientation.signs 32 0xb172b132b2818261b3213240b287b1a681a6a186b1a5a16587b2b382a8427142b53265a152a18761a2618261324153212140b287a186a1657194619421948764))).map Grid.toRows)
private def box26365_4_gram14_run32 : Option (Grid 12) := box26365_4_gram14_run32Rows.map Grid.ofRows
private theorem box26365_4_gram14_run32_eq : (box26365_4_gram14_run0.bind (run row26365Orientation.signs 32 0xb172b132b2818261b3213240b287b1a681a6a186b1a5a16587b2b382a8427142b53265a152a18761a2618261324153212140b287a186a1657194619421948764)) = box26365_4_gram14_run32 := by decide +kernel

private theorem box26365_4_gram14_run : box26365_4_gram12_right.bind (run row26365Orientation.signs 64 0xb172b132b2818261b3213240b287b1a681a6a186b1a5a16587b2b382a8427142b53265a152a18761a2618261324153212140b287a186a16571946194219487646593529387b2a82184609340634091409130b287a1656094659387b29042a2616340b287a1866094907271427042a821a1656394a2746593769274929642a261) = box26365_4_gram14_run32 :=
  run_from_eq row26365Orientation.signs 32 32 0xb172b132b2818261b3213240b287b1a681a6a186b1a5a16587b2b382a8427142b53265a152a18761a2618261324153212140b287a186a16571946194219487646593529387b2a82184609340634091409130b287a1656094659387b29042a2616340b287a1866094907271427042a821a1656394a2746593769274929642a261 box26365_4_gram14_run0_eq (box26365_4_gram14_run32_eq)

def box26365_4_gram14 : Tree 12 := .close 64 0xb172b132b2818261b3213240b287b1a681a6a186b1a5a16587b2b382a8427142b53265a152a18761a2618261324153212140b287a186a16571946194219487646593529387b2a82184609340634091409130b287a1656094659387b29042a2616340b287a1866094907271427042a821a1656394a2746593769274929642a261
private theorem box26365_4_gram14_checked : box26365_4_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram14_run (by decide +kernel)

def box26365_4_gram12 : Tree 12 := .split 11 0xa18687b2a821b2878742a2616340a165659374929642 2 9 (-193901930001598) box26365_4_gram13 box26365_4_gram14
private theorem box26365_4_gram12_checked : box26365_4_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram12_run box26365_4_gram12_left_eq box26365_4_gram12_right_eq box26365_4_gram13_checked box26365_4_gram14_checked

def box26365_4_gram6 : Tree 12 := .split 0 0x0 2 4 (-128863722256698) box26365_4_gram7 box26365_4_gram12
private theorem box26365_4_gram6_checked : box26365_4_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram6_run box26365_4_gram6_left_eq box26365_4_gram6_right_eq box26365_4_gram7_checked box26365_4_gram12_checked

private def box26365_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram5_right.bind (run row26365Orientation.signs 4 0x7364769274929642))).map Grid.toRows)
private def box26365_4_gram15_run0 : Option (Grid 12) := box26365_4_gram15_run0Rows.map Grid.ofRows
private theorem box26365_4_gram15_run0_eq : (box26365_4_gram5_right.bind (run row26365Orientation.signs 4 0x7364769274929642)) = box26365_4_gram15_run0 := by decide +kernel

private theorem box26365_4_gram15_run : box26365_4_gram5_right.bind (run row26365Orientation.signs 4 0x7364769274929642) = box26365_4_gram15_run0 :=
  box26365_4_gram15_run0_eq

private def box26365_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram15_run0 0 0 2 4 (-128863722256698) false).map Grid.toRows)
private def box26365_4_gram15_left : Option (Grid 12) := box26365_4_gram15_leftRows.map Grid.ofRows
private theorem box26365_4_gram15_left_eq : splitChild? row26365Orientation.signs box26365_4_gram15_run0 0 0 2 4 (-128863722256698) false = box26365_4_gram15_left := by decide +kernel

private def box26365_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram15_run0 0 0 2 4 (-128863722256698) true).map Grid.toRows)
private def box26365_4_gram15_right : Option (Grid 12) := box26365_4_gram15_rightRows.map Grid.ofRows
private theorem box26365_4_gram15_right_eq : splitChild? row26365Orientation.signs box26365_4_gram15_run0 0 0 2 4 (-128863722256698) true = box26365_4_gram15_right := by decide +kernel

private def box26365_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram15_left.bind (run row26365Orientation.signs 32 0xa186a165529387b265a1a251a8215321b287a186a165529387b265a1a251a8215321b287a1868761a8219140a165529376427142904191307120804374929072704232402140))).map Grid.toRows)
private def box26365_4_gram16_run0 : Option (Grid 12) := box26365_4_gram16_run0Rows.map Grid.ofRows
private theorem box26365_4_gram16_run0_eq : (box26365_4_gram15_left.bind (run row26365Orientation.signs 32 0xa186a165529387b265a1a251a8215321b287a186a165529387b265a1a251a8215321b287a1868761a8219140a165529376427142904191307120804374929072704232402140)) = box26365_4_gram16_run0 := by decide +kernel

private def box26365_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram16_run0.bind (run row26365Orientation.signs 3 0xa186a1655293))).map Grid.toRows)
private def box26365_4_gram16_run32 : Option (Grid 12) := box26365_4_gram16_run32Rows.map Grid.ofRows
private theorem box26365_4_gram16_run32_eq : (box26365_4_gram16_run0.bind (run row26365Orientation.signs 3 0xa186a1655293)) = box26365_4_gram16_run32 := by decide +kernel

private theorem box26365_4_gram16_run : box26365_4_gram15_left.bind (run row26365Orientation.signs 35 0xa186a165529387b265a1a251a8215321b287a186a165529387b265a1a251a8215321b287a1868761a8219140a165529376427142904191307120804374929072704232402140) = box26365_4_gram16_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0xa186a165529387b265a1a251a8215321b287a186a165529387b265a1a251a8215321b287a1868761a8219140a165529376427142904191307120804374929072704232402140 box26365_4_gram16_run0_eq (box26365_4_gram16_run32_eq)

private def box26365_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram16_run32 0 0 2 9 (-170435664658440) false).map Grid.toRows)
private def box26365_4_gram16_left : Option (Grid 12) := box26365_4_gram16_leftRows.map Grid.ofRows
private theorem box26365_4_gram16_left_eq : splitChild? row26365Orientation.signs box26365_4_gram16_run32 0 0 2 9 (-170435664658440) false = box26365_4_gram16_left := by decide +kernel

private def box26365_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram16_run32 0 0 2 9 (-170435664658440) true).map Grid.toRows)
private def box26365_4_gram16_right : Option (Grid 12) := box26365_4_gram16_rightRows.map Grid.ofRows
private theorem box26365_4_gram16_right_eq : splitChild? row26365Orientation.signs box26365_4_gram16_run32 0 0 2 9 (-170435664658440) true = box26365_4_gram16_right := by decide +kernel

private def box26365_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram16_left.bind (run row26365Orientation.signs 32 0x85bab532a821a297b287a186a16587b2b352a74265a1a251a821a297b287a186a165529387b2a74265a1a251a8215321b287a186a165529365a18761a251a8215321a186a1657194219452937142a8219140769274929072964265a1a251))).map Grid.toRows)
private def box26365_4_gram17_run0 : Option (Grid 12) := box26365_4_gram17_run0Rows.map Grid.ofRows
private theorem box26365_4_gram17_run0_eq : (box26365_4_gram16_left.bind (run row26365Orientation.signs 32 0x85bab532a821a297b287a186a16587b2b352a74265a1a251a821a297b287a186a165529387b2a74265a1a251a8215321b287a186a165529365a18761a251a8215321a186a1657194219452937142a8219140769274929072964265a1a251)) = box26365_4_gram17_run0 := by decide +kernel

private def box26365_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram17_run0.bind (run row26365Orientation.signs 15 0x85bab532a821a297b287a186a16587b2b352a74265a1a251a821a297b287))).map Grid.toRows)
private def box26365_4_gram17_run32 : Option (Grid 12) := box26365_4_gram17_run32Rows.map Grid.ofRows
private theorem box26365_4_gram17_run32_eq : (box26365_4_gram17_run0.bind (run row26365Orientation.signs 15 0x85bab532a821a297b287a186a16587b2b352a74265a1a251a821a297b287)) = box26365_4_gram17_run32 := by decide +kernel

private theorem box26365_4_gram17_run : box26365_4_gram16_left.bind (run row26365Orientation.signs 47 0x85bab532a821a297b287a186a16587b2b352a74265a1a251a821a297b287a186a165529387b2a74265a1a251a8215321b287a186a165529365a18761a251a8215321a186a1657194219452937142a8219140769274929072964265a1a251) = box26365_4_gram17_run32 :=
  run_from_eq row26365Orientation.signs 32 15 0x85bab532a821a297b287a186a16587b2b352a74265a1a251a821a297b287a186a165529387b2a74265a1a251a8215321b287a186a165529365a18761a251a8215321a186a1657194219452937142a8219140769274929072964265a1a251 box26365_4_gram17_run0_eq (box26365_4_gram17_run32_eq)

private def box26365_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram17_run32 0 0 2 4 (-138158699973036) false).map Grid.toRows)
private def box26365_4_gram17_left : Option (Grid 12) := box26365_4_gram17_leftRows.map Grid.ofRows
private theorem box26365_4_gram17_left_eq : splitChild? row26365Orientation.signs box26365_4_gram17_run32 0 0 2 4 (-138158699973036) false = box26365_4_gram17_left := by decide +kernel

private def box26365_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram17_run32 0 0 2 4 (-138158699973036) true).map Grid.toRows)
private def box26365_4_gram17_right : Option (Grid 12) := box26365_4_gram17_rightRows.map Grid.ofRows
private theorem box26365_4_gram17_right_eq : splitChild? row26365Orientation.signs box26365_4_gram17_run32 0 0 2 4 (-138158699973036) true = box26365_4_gram17_right := by decide +kernel

private def box26365_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram17_left.bind (run row26365Orientation.signs 15 0x218661a56593825353828152964263428132528182616321532132402140))).map Grid.toRows)
private def box26365_4_gram18_run0 : Option (Grid 12) := box26365_4_gram18_run0Rows.map Grid.ofRows
private theorem box26365_4_gram18_run0_eq : (box26365_4_gram17_left.bind (run row26365Orientation.signs 15 0x218661a56593825353828152964263428132528182616321532132402140)) = box26365_4_gram18_run0 := by decide +kernel

private theorem box26365_4_gram18_run : box26365_4_gram17_left.bind (run row26365Orientation.signs 15 0x218661a56593825353828152964263428132528182616321532132402140) = box26365_4_gram18_run0 :=
  box26365_4_gram18_run0_eq

def box26365_4_gram18 : Tree 12 := .close 15 0x218661a56593825353828152964263428132528182616321532132402140
private theorem box26365_4_gram18_checked : box26365_4_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram18_run (by decide +kernel)

private def box26365_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram17_right.bind (run row26365Orientation.signs 11 0x82b7b28187618261b1a67196a186b1a5619476929642))).map Grid.toRows)
private def box26365_4_gram19_run0 : Option (Grid 12) := box26365_4_gram19_run0Rows.map Grid.ofRows
private theorem box26365_4_gram19_run0_eq : (box26365_4_gram17_right.bind (run row26365Orientation.signs 11 0x82b7b28187618261b1a67196a186b1a5619476929642)) = box26365_4_gram19_run0 := by decide +kernel

private theorem box26365_4_gram19_run : box26365_4_gram17_right.bind (run row26365Orientation.signs 11 0x82b7b28187618261b1a67196a186b1a5619476929642) = box26365_4_gram19_run0 :=
  box26365_4_gram19_run0_eq

def box26365_4_gram19 : Tree 12 := .close 11 0x82b7b28187618261b1a67196a186b1a5619476929642
private theorem box26365_4_gram19_checked : box26365_4_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram19_run (by decide +kernel)

def box26365_4_gram17 : Tree 12 := .split 47 0x85bab532a821a297b287a186a16587b2b352a74265a1a251a821a297b287a186a165529387b2a74265a1a251a8215321b287a186a165529365a18761a251a8215321a186a1657194219452937142a8219140769274929072964265a1a251 2 4 (-138158699973036) box26365_4_gram18 box26365_4_gram19
private theorem box26365_4_gram17_checked : box26365_4_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram17_run box26365_4_gram17_left_eq box26365_4_gram17_right_eq box26365_4_gram18_checked box26365_4_gram19_checked

private def box26365_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram16_right.bind (run row26365Orientation.signs 32 0x10838152805252815081803185ba82a652938152b5325281a2515041a821532185baa297b287a186a16554935293509387b2b372a742b53265a18761a251a8215321a297b2877196a186a16521945293b372a742714265a154918761a251a82153219140a2977196a186a16552937692749273929072a742964265a1a251a821))).map Grid.toRows)
private def box26365_4_gram20_run0 : Option (Grid 12) := box26365_4_gram20_run0Rows.map Grid.ofRows
private theorem box26365_4_gram20_run0_eq : (box26365_4_gram16_right.bind (run row26365Orientation.signs 32 0x10838152805252815081803185ba82a652938152b5325281a2515041a821532185baa297b287a186a16554935293509387b2b372a742b53265a18761a251a8215321a297b2877196a186a16521945293b372a742714265a154918761a251a82153219140a2977196a186a16552937692749273929072a742964265a1a251a821)) = box26365_4_gram20_run0 := by decide +kernel

private def box26365_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram20_run0.bind (run row26365Orientation.signs 32 0x10838152805252815081803185ba82a652938152b5325281a2515041a821532185baa297b287a186a16554935293509387b2b372a742b53265a18761a251a821))).map Grid.toRows)
private def box26365_4_gram20_run32 : Option (Grid 12) := box26365_4_gram20_run32Rows.map Grid.ofRows
private theorem box26365_4_gram20_run32_eq : (box26365_4_gram20_run0.bind (run row26365Orientation.signs 32 0x10838152805252815081803185ba82a652938152b5325281a2515041a821532185baa297b287a186a16554935293509387b2b372a742b53265a18761a251a821)) = box26365_4_gram20_run32 := by decide +kernel

private theorem box26365_4_gram20_run : box26365_4_gram16_right.bind (run row26365Orientation.signs 64 0x10838152805252815081803185ba82a652938152b5325281a2515041a821532185baa297b287a186a16554935293509387b2b372a742b53265a18761a251a8215321a297b2877196a186a16521945293b372a742714265a154918761a251a82153219140a2977196a186a16552937692749273929072a742964265a1a251a821) = box26365_4_gram20_run32 :=
  run_from_eq row26365Orientation.signs 32 32 0x10838152805252815081803185ba82a652938152b5325281a2515041a821532185baa297b287a186a16554935293509387b2b372a742b53265a18761a251a8215321a297b2877196a186a16521945293b372a742714265a154918761a251a82153219140a2977196a186a16552937692749273929072a742964265a1a251a821 box26365_4_gram20_run0_eq (box26365_4_gram20_run32_eq)

def box26365_4_gram20 : Tree 12 := .close 64 0x10838152805252815081803185ba82a652938152b5325281a2515041a821532185baa297b287a186a16554935293509387b2b372a742b53265a18761a251a8215321a297b2877196a186a16521945293b372a742714265a154918761a251a82153219140a2977196a186a16552937692749273929072a742964265a1a251a821
private theorem box26365_4_gram20_checked : box26365_4_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram20_run (by decide +kernel)

def box26365_4_gram16 : Tree 12 := .split 35 0xa186a165529387b265a1a251a8215321b287a186a165529387b265a1a251a8215321b287a1868761a8219140a165529376427142904191307120804374929072704232402140 2 9 (-170435664658440) box26365_4_gram17 box26365_4_gram20
private theorem box26365_4_gram16_checked : box26365_4_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram16_run box26365_4_gram16_left_eq box26365_4_gram16_right_eq box26365_4_gram17_checked box26365_4_gram20_checked

private def box26365_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram15_right.bind (run row26365Orientation.signs 2 0x70427492))).map Grid.toRows)
private def box26365_4_gram21_run0 : Option (Grid 12) := box26365_4_gram21_run0Rows.map Grid.ofRows
private theorem box26365_4_gram21_run0_eq : (box26365_4_gram15_right.bind (run row26365Orientation.signs 2 0x70427492)) = box26365_4_gram21_run0 := by decide +kernel

private theorem box26365_4_gram21_run : box26365_4_gram15_right.bind (run row26365Orientation.signs 2 0x70427492) = box26365_4_gram21_run0 :=
  box26365_4_gram21_run0_eq

private def box26365_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram21_run0 0 0 2 9 (-170435664658440) false).map Grid.toRows)
private def box26365_4_gram21_left : Option (Grid 12) := box26365_4_gram21_leftRows.map Grid.ofRows
private theorem box26365_4_gram21_left_eq : splitChild? row26365Orientation.signs box26365_4_gram21_run0 0 0 2 9 (-170435664658440) false = box26365_4_gram21_left := by decide +kernel

private def box26365_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram21_run0 0 0 2 9 (-170435664658440) true).map Grid.toRows)
private def box26365_4_gram21_right : Option (Grid 12) := box26365_4_gram21_rightRows.map Grid.ofRows
private theorem box26365_4_gram21_right_eq : splitChild? row26365Orientation.signs box26365_4_gram21_run0 0 0 2 9 (-170435664658440) true = box26365_4_gram21_right := by decide +kernel

private def box26365_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram21_left.bind (run row26365Orientation.signs 32 0xb172b132b281b3213240b287b1a6a186b1a5b3827142b53252a18761a26182613241a821872153212140b287a18671946194219452938761a82193409140a1657194619421949042a26191409130a1866593907271427042a821a1656394a274769274929642))).map Grid.toRows)
private def box26365_4_gram22_run0 : Option (Grid 12) := box26365_4_gram22_run0Rows.map Grid.ofRows
private theorem box26365_4_gram22_run0_eq : (box26365_4_gram21_left.bind (run row26365Orientation.signs 32 0xb172b132b281b3213240b287b1a6a186b1a5b3827142b53252a18761a26182613241a821872153212140b287a18671946194219452938761a82193409140a1657194619421949042a26191409130a1866593907271427042a821a1656394a274769274929642)) = box26365_4_gram22_run0 := by decide +kernel

private def box26365_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram22_run0.bind (run row26365Orientation.signs 19 0xb172b132b281b3213240b287b1a6a186b1a5b3827142b53252a18761a26182613241a8218721))).map Grid.toRows)
private def box26365_4_gram22_run32 : Option (Grid 12) := box26365_4_gram22_run32Rows.map Grid.ofRows
private theorem box26365_4_gram22_run32_eq : (box26365_4_gram22_run0.bind (run row26365Orientation.signs 19 0xb172b132b281b3213240b287b1a6a186b1a5b3827142b53252a18761a26182613241a8218721)) = box26365_4_gram22_run32 := by decide +kernel

private theorem box26365_4_gram22_run : box26365_4_gram21_left.bind (run row26365Orientation.signs 51 0xb172b132b281b3213240b287b1a6a186b1a5b3827142b53252a18761a26182613241a821872153212140b287a18671946194219452938761a82193409140a1657194619421949042a26191409130a1866593907271427042a821a1656394a274769274929642) = box26365_4_gram22_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0xb172b132b281b3213240b287b1a6a186b1a5b3827142b53252a18761a26182613241a821872153212140b287a18671946194219452938761a82193409140a1657194619421949042a26191409130a1866593907271427042a821a1656394a274769274929642 box26365_4_gram22_run0_eq (box26365_4_gram22_run32_eq)

def box26365_4_gram22 : Tree 12 := .close 51 0xb172b132b281b3213240b287b1a6a186b1a5b3827142b53252a18761a26182613241a821872153212140b287a18671946194219452938761a82193409140a1657194619421949042a26191409130a1866593907271427042a821a1656394a274769274929642
private theorem box26365_4_gram22_checked : box26365_4_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram22_run (by decide +kernel)

private def box26365_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram21_right.bind (run row26365Orientation.signs 32 0xa186a16565a1a261a821a297a186a165a74265a1a261a821a18661942194a261a8219140a1652194659390727042904191409130a2976394a764749290729642))).map Grid.toRows)
private def box26365_4_gram23_run0 : Option (Grid 12) := box26365_4_gram23_run0Rows.map Grid.ofRows
private theorem box26365_4_gram23_run0_eq : (box26365_4_gram21_right.bind (run row26365Orientation.signs 32 0xa186a16565a1a261a821a297a186a165a74265a1a261a821a18661942194a261a8219140a1652194659390727042904191409130a2976394a764749290729642)) = box26365_4_gram23_run0 := by decide +kernel

private theorem box26365_4_gram23_run : box26365_4_gram21_right.bind (run row26365Orientation.signs 32 0xa186a16565a1a261a821a297a186a165a74265a1a261a821a18661942194a261a8219140a1652194659390727042904191409130a2976394a764749290729642) = box26365_4_gram23_run0 :=
  box26365_4_gram23_run0_eq

private def box26365_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram23_run0 0 0 2 4 (-119568744540360) false).map Grid.toRows)
private def box26365_4_gram23_left : Option (Grid 12) := box26365_4_gram23_leftRows.map Grid.ofRows
private theorem box26365_4_gram23_left_eq : splitChild? row26365Orientation.signs box26365_4_gram23_run0 0 0 2 4 (-119568744540360) false = box26365_4_gram23_left := by decide +kernel

private def box26365_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram23_run0 0 0 2 4 (-119568744540360) true).map Grid.toRows)
private def box26365_4_gram23_right : Option (Grid 12) := box26365_4_gram23_rightRows.map Grid.ofRows
private theorem box26365_4_gram23_right_eq : splitChild? row26365Orientation.signs box26365_4_gram23_run0 0 0 2 4 (-119568744540360) true = box26365_4_gram23_right := by decide +kernel

private def box26365_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram23_left.bind (run row26365Orientation.signs 7 0x61a5659393406340609496429042))).map Grid.toRows)
private def box26365_4_gram24_run0 : Option (Grid 12) := box26365_4_gram24_run0Rows.map Grid.ofRows
private theorem box26365_4_gram24_run0_eq : (box26365_4_gram23_left.bind (run row26365Orientation.signs 7 0x61a5659393406340609496429042)) = box26365_4_gram24_run0 := by decide +kernel

private theorem box26365_4_gram24_run : box26365_4_gram23_left.bind (run row26365Orientation.signs 7 0x61a5659393406340609496429042) = box26365_4_gram24_run0 :=
  box26365_4_gram24_run0_eq

def box26365_4_gram24 : Tree 12 := .close 7 0x61a5659393406340609496429042
private theorem box26365_4_gram24_checked : box26365_4_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram24_run (by decide +kernel)

private def box26365_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram23_right.bind (run row26365Orientation.signs 19 0xa165a1946194659365a15391a951934063409140a186a1656394619460949642904265a1a821))).map Grid.toRows)
private def box26365_4_gram25_run0 : Option (Grid 12) := box26365_4_gram25_run0Rows.map Grid.ofRows
private theorem box26365_4_gram25_run0_eq : (box26365_4_gram23_right.bind (run row26365Orientation.signs 19 0xa165a1946194659365a15391a951934063409140a186a1656394619460949642904265a1a821)) = box26365_4_gram25_run0 := by decide +kernel

private theorem box26365_4_gram25_run : box26365_4_gram23_right.bind (run row26365Orientation.signs 19 0xa165a1946194659365a15391a951934063409140a186a1656394619460949642904265a1a821) = box26365_4_gram25_run0 :=
  box26365_4_gram25_run0_eq

def box26365_4_gram25 : Tree 12 := .close 19 0xa165a1946194659365a15391a951934063409140a186a1656394619460949642904265a1a821
private theorem box26365_4_gram25_checked : box26365_4_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram25_run (by decide +kernel)

def box26365_4_gram23 : Tree 12 := .split 32 0xa186a16565a1a261a821a297a186a165a74265a1a261a821a18661942194a261a8219140a1652194659390727042904191409130a2976394a764749290729642 2 4 (-119568744540360) box26365_4_gram24 box26365_4_gram25
private theorem box26365_4_gram23_checked : box26365_4_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram23_run box26365_4_gram23_left_eq box26365_4_gram23_right_eq box26365_4_gram24_checked box26365_4_gram25_checked

def box26365_4_gram21 : Tree 12 := .split 2 0x70427492 2 9 (-170435664658440) box26365_4_gram22 box26365_4_gram23
private theorem box26365_4_gram21_checked : box26365_4_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram21_run box26365_4_gram21_left_eq box26365_4_gram21_right_eq box26365_4_gram22_checked box26365_4_gram23_checked

def box26365_4_gram15 : Tree 12 := .split 4 0x7364769274929642 2 4 (-128863722256698) box26365_4_gram16 box26365_4_gram21
private theorem box26365_4_gram15_checked : box26365_4_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram15_run box26365_4_gram15_left_eq box26365_4_gram15_right_eq box26365_4_gram16_checked box26365_4_gram21_checked

def box26365_4_gram5 : Tree 12 := .split 0 0x0 2 9 (-182168797330019) box26365_4_gram6 box26365_4_gram15
private theorem box26365_4_gram5_checked : box26365_4_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram5_run box26365_4_gram5_left_eq box26365_4_gram5_right_eq box26365_4_gram6_checked box26365_4_gram15_checked

def box26365_4_gram3 : Tree 12 := .split 0 0x0 2 4 (-147453677689374) box26365_4_gram4 box26365_4_gram5
theorem box26365_4_gram3_checked : box26365_4_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram3_run box26365_4_gram3_left_eq box26365_4_gram3_right_eq box26365_4_gram4_checked box26365_4_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
