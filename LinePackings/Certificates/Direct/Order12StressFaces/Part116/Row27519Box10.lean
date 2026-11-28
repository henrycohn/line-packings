module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27519 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27519_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27519Pattern row27519Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27519_10_start : Option (Grid 12) := box27519_10_startRows.map Grid.ofRows
private theorem box27519_10_start_eq : (some (angleStart row27519Pattern row27519Cuts (207482242207841, 207851678114774))) = box27519_10_start := by decide +kernel

private def box27519_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_start.bind (run row27519Orientation.signs 14 0x9174a784a184718498a184a1a184917484a1a184718484a143818641))).map Grid.toRows)
private def box27519_10_gram0_run0 : Option (Grid 12) := box27519_10_gram0_run0Rows.map Grid.ofRows
private theorem box27519_10_gram0_run0_eq : (box27519_10_start.bind (run row27519Orientation.signs 14 0x9174a784a184718498a184a1a184917484a1a184718484a143818641)) = box27519_10_gram0_run0 := by decide +kernel

private theorem box27519_10_gram0_run : box27519_10_start.bind (run row27519Orientation.signs 14 0x9174a784a184718498a184a1a184917484a1a184718484a143818641) = box27519_10_gram0_run0 :=
  box27519_10_gram0_run0_eq

private def box27519_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_10_gram0_run0 0 0 5 9 (-98619066401530) false).map Grid.toRows)
private def box27519_10_gram0_left : Option (Grid 12) := box27519_10_gram0_leftRows.map Grid.ofRows
private theorem box27519_10_gram0_left_eq : splitChild? row27519Orientation.signs box27519_10_gram0_run0 0 0 5 9 (-98619066401530) false = box27519_10_gram0_left := by decide +kernel

private def box27519_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_10_gram0_run0 0 0 5 9 (-98619066401530) true).map Grid.toRows)
private def box27519_10_gram0_right : Option (Grid 12) := box27519_10_gram0_rightRows.map Grid.ofRows
private theorem box27519_10_gram0_right_eq : splitChild? row27519Orientation.signs box27519_10_gram0_run0 0 0 5 9 (-98619066401530) true = box27519_10_gram0_right := by decide +kernel

private def box27519_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram0_left.bind (run row27519Orientation.signs 6 0x609496714031439571949153))).map Grid.toRows)
private def box27519_10_gram1_run0 : Option (Grid 12) := box27519_10_gram1_run0Rows.map Grid.ofRows
private theorem box27519_10_gram1_run0_eq : (box27519_10_gram0_left.bind (run row27519Orientation.signs 6 0x609496714031439571949153)) = box27519_10_gram1_run0 := by decide +kernel

private theorem box27519_10_gram1_run : box27519_10_gram0_left.bind (run row27519Orientation.signs 6 0x609496714031439571949153) = box27519_10_gram1_run0 :=
  box27519_10_gram1_run0_eq

private def box27519_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_10_gram1_run0 0 0 1 9 (108001702510379) false).map Grid.toRows)
private def box27519_10_gram1_left : Option (Grid 12) := box27519_10_gram1_leftRows.map Grid.ofRows
private theorem box27519_10_gram1_left_eq : splitChild? row27519Orientation.signs box27519_10_gram1_run0 0 0 1 9 (108001702510379) false = box27519_10_gram1_left := by decide +kernel

private def box27519_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_10_gram1_run0 0 0 1 9 (108001702510379) true).map Grid.toRows)
private def box27519_10_gram1_right : Option (Grid 12) := box27519_10_gram1_rightRows.map Grid.ofRows
private theorem box27519_10_gram1_right_eq : splitChild? row27519Orientation.signs box27519_10_gram1_run0 0 0 1 9 (108001702510379) true = box27519_10_gram1_right := by decide +kernel

private def box27519_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram1_left.bind (run row27519Orientation.signs 20 0x971071848193706284a176919841762071946094a184718481936072706276917091967198419031))).map Grid.toRows)
private def box27519_10_gram2_run0 : Option (Grid 12) := box27519_10_gram2_run0Rows.map Grid.ofRows
private theorem box27519_10_gram2_run0_eq : (box27519_10_gram1_left.bind (run row27519Orientation.signs 20 0x971071848193706284a176919841762071946094a184718481936072706276917091967198419031)) = box27519_10_gram2_run0 := by decide +kernel

private theorem box27519_10_gram2_run : box27519_10_gram1_left.bind (run row27519Orientation.signs 20 0x971071848193706284a176919841762071946094a184718481936072706276917091967198419031) = box27519_10_gram2_run0 :=
  box27519_10_gram2_run0_eq

def box27519_10_gram2 : Tree 12 := .close 20 0x971071848193706284a176919841762071946094a184718481936072706276917091967198419031
private theorem box27519_10_gram2_checked : box27519_10_gram2.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27519_10_gram2_run (by decide +kernel)

private def box27519_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram1_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_10_gram3_run0 : Option (Grid 12) := box27519_10_gram3_run0Rows.map Grid.ofRows
private theorem box27519_10_gram3_run0_eq : (box27519_10_gram1_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_10_gram3_run0 := by decide +kernel

private theorem box27519_10_gram3_run : box27519_10_gram1_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_10_gram3_run0 :=
  box27519_10_gram3_run0_eq

def box27519_10_gram3 : Tree 12 := .close 1 0x9051
private theorem box27519_10_gram3_checked : box27519_10_gram3.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27519_10_gram3_run (by decide +kernel)

def box27519_10_gram1 : Tree 12 := .split 6 0x609496714031439571949153 1 9 (108001702510379) box27519_10_gram2 box27519_10_gram3
private theorem box27519_10_gram1_checked : box27519_10_gram1.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27519_10_gram1_run box27519_10_gram1_left_eq box27519_10_gram1_right_eq box27519_10_gram2_checked box27519_10_gram3_checked

private theorem box27519_10_gram4_run : box27519_10_gram0_right.bind (run row27519Orientation.signs 0 0x0) = box27519_10_gram0_right :=
  run_from_zero row27519Orientation.signs 0 box27519_10_gram0_right

private def box27519_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_10_gram0_right 0 0 1 9 (136965550115617) false).map Grid.toRows)
private def box27519_10_gram4_left : Option (Grid 12) := box27519_10_gram4_leftRows.map Grid.ofRows
private theorem box27519_10_gram4_left_eq : splitChild? row27519Orientation.signs box27519_10_gram0_right 0 0 1 9 (136965550115617) false = box27519_10_gram4_left := by decide +kernel

private def box27519_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_10_gram0_right 0 0 1 9 (136965550115617) true).map Grid.toRows)
private def box27519_10_gram4_right : Option (Grid 12) := box27519_10_gram4_rightRows.map Grid.ofRows
private theorem box27519_10_gram4_right_eq : splitChild? row27519Orientation.signs box27519_10_gram0_right 0 0 1 9 (136965550115617) true = box27519_10_gram4_right := by decide +kernel

private def box27519_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram4_left.bind (run row27519Orientation.signs 4 0x7194609496719841))).map Grid.toRows)
private def box27519_10_gram5_run0 : Option (Grid 12) := box27519_10_gram5_run0Rows.map Grid.ofRows
private theorem box27519_10_gram5_run0_eq : (box27519_10_gram4_left.bind (run row27519Orientation.signs 4 0x7194609496719841)) = box27519_10_gram5_run0 := by decide +kernel

private theorem box27519_10_gram5_run : box27519_10_gram4_left.bind (run row27519Orientation.signs 4 0x7194609496719841) = box27519_10_gram5_run0 :=
  box27519_10_gram5_run0_eq

private def box27519_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_10_gram5_run0 0 0 5 9 (-61512392632890) false).map Grid.toRows)
private def box27519_10_gram5_left : Option (Grid 12) := box27519_10_gram5_leftRows.map Grid.ofRows
private theorem box27519_10_gram5_left_eq : splitChild? row27519Orientation.signs box27519_10_gram5_run0 0 0 5 9 (-61512392632890) false = box27519_10_gram5_left := by decide +kernel

private def box27519_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_10_gram5_run0 0 0 5 9 (-61512392632890) true).map Grid.toRows)
private def box27519_10_gram5_right : Option (Grid 12) := box27519_10_gram5_rightRows.map Grid.ofRows
private theorem box27519_10_gram5_right_eq : splitChild? row27519Orientation.signs box27519_10_gram5_run0 0 0 5 9 (-61512392632890) true = box27519_10_gram5_right := by decide +kernel

private def box27519_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram5_left.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_10_gram6_run0 : Option (Grid 12) := box27519_10_gram6_run0Rows.map Grid.ofRows
private theorem box27519_10_gram6_run0_eq : (box27519_10_gram5_left.bind (run row27519Orientation.signs 1 0xba95)) = box27519_10_gram6_run0 := by decide +kernel

private theorem box27519_10_gram6_run : box27519_10_gram5_left.bind (run row27519Orientation.signs 1 0xba95) = box27519_10_gram6_run0 :=
  box27519_10_gram6_run0_eq

private def box27519_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_10_gram6_run0 0 0 1 9 (102686001663538) false).map Grid.toRows)
private def box27519_10_gram6_left : Option (Grid 12) := box27519_10_gram6_leftRows.map Grid.ofRows
private theorem box27519_10_gram6_left_eq : splitChild? row27519Orientation.signs box27519_10_gram6_run0 0 0 1 9 (102686001663538) false = box27519_10_gram6_left := by decide +kernel

private def box27519_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_10_gram6_run0 0 0 1 9 (102686001663538) true).map Grid.toRows)
private def box27519_10_gram6_right : Option (Grid 12) := box27519_10_gram6_rightRows.map Grid.ofRows
private theorem box27519_10_gram6_right_eq : splitChild? row27519Orientation.signs box27519_10_gram6_run0 0 0 1 9 (102686001663538) true = box27519_10_gram6_right := by decide +kernel

private def box27519_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram6_left.bind (run row27519Orientation.signs 19 0x7062769170919760762071946094718484938193607270627691439170919671984198319031))).map Grid.toRows)
private def box27519_10_gram7_run0 : Option (Grid 12) := box27519_10_gram7_run0Rows.map Grid.ofRows
private theorem box27519_10_gram7_run0_eq : (box27519_10_gram6_left.bind (run row27519Orientation.signs 19 0x7062769170919760762071946094718484938193607270627691439170919671984198319031)) = box27519_10_gram7_run0 := by decide +kernel

private theorem box27519_10_gram7_run : box27519_10_gram6_left.bind (run row27519Orientation.signs 19 0x7062769170919760762071946094718484938193607270627691439170919671984198319031) = box27519_10_gram7_run0 :=
  box27519_10_gram7_run0_eq

def box27519_10_gram7 : Tree 12 := .close 19 0x7062769170919760762071946094718484938193607270627691439170919671984198319031
private theorem box27519_10_gram7_checked : box27519_10_gram7.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27519_10_gram7_run (by decide +kernel)

private def box27519_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram6_right.bind (run row27519Orientation.signs 32 0x428784a6a48686a4a68486a1a68182614231862121303210a6b986a182619631327021303210a6b986726372706286a176a196718271734171903270216061203210a6b960947062403121606394609486917691439196719031))).map Grid.toRows)
private def box27519_10_gram8_run0 : Option (Grid 12) := box27519_10_gram8_run0Rows.map Grid.ofRows
private theorem box27519_10_gram8_run0_eq : (box27519_10_gram6_right.bind (run row27519Orientation.signs 32 0x428784a6a48686a4a68486a1a68182614231862121303210a6b986a182619631327021303210a6b986726372706286a176a196718271734171903270216061203210a6b960947062403121606394609486917691439196719031)) = box27519_10_gram8_run0 := by decide +kernel

private def box27519_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram8_run0.bind (run row27519Orientation.signs 13 0x428784a6a48686a4a68486a1a68182614231862121303210a6b9))).map Grid.toRows)
private def box27519_10_gram8_run32 : Option (Grid 12) := box27519_10_gram8_run32Rows.map Grid.ofRows
private theorem box27519_10_gram8_run32_eq : (box27519_10_gram8_run0.bind (run row27519Orientation.signs 13 0x428784a6a48686a4a68486a1a68182614231862121303210a6b9)) = box27519_10_gram8_run32 := by decide +kernel

private theorem box27519_10_gram8_run : box27519_10_gram6_right.bind (run row27519Orientation.signs 45 0x428784a6a48686a4a68486a1a68182614231862121303210a6b986a182619631327021303210a6b986726372706286a176a196718271734171903270216061203210a6b960947062403121606394609486917691439196719031) = box27519_10_gram8_run32 :=
  run_from_eq row27519Orientation.signs 32 13 0x428784a6a48686a4a68486a1a68182614231862121303210a6b986a182619631327021303210a6b986726372706286a176a196718271734171903270216061203210a6b960947062403121606394609486917691439196719031 box27519_10_gram8_run0_eq (box27519_10_gram8_run32_eq)

def box27519_10_gram8 : Tree 12 := .close 45 0x428784a6a48686a4a68486a1a68182614231862121303210a6b986a182619631327021303210a6b986726372706286a176a196718271734171903270216061203210a6b960947062403121606394609486917691439196719031
private theorem box27519_10_gram8_checked : box27519_10_gram8.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27519_10_gram8_run (by decide +kernel)

def box27519_10_gram6 : Tree 12 := .split 1 0xba95 1 9 (102686001663538) box27519_10_gram7 box27519_10_gram8
private theorem box27519_10_gram6_checked : box27519_10_gram6.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box27519_10_gram6_run box27519_10_gram6_left_eq box27519_10_gram6_right_eq box27519_10_gram7_checked box27519_10_gram8_checked

private def box27519_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram5_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_10_gram9_run0 : Option (Grid 12) := box27519_10_gram9_run0Rows.map Grid.ofRows
private theorem box27519_10_gram9_run0_eq : (box27519_10_gram5_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_10_gram9_run0 := by decide +kernel

private theorem box27519_10_gram9_run : box27519_10_gram5_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_10_gram9_run0 :=
  box27519_10_gram9_run0_eq

def box27519_10_gram9 : Tree 12 := .close 1 0xba95
private theorem box27519_10_gram9_checked : box27519_10_gram9.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27519_10_gram9_run (by decide +kernel)

def box27519_10_gram5 : Tree 12 := .split 4 0x7194609496719841 5 9 (-61512392632890) box27519_10_gram6 box27519_10_gram9
private theorem box27519_10_gram5_checked : box27519_10_gram5.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27519_10_gram5_run box27519_10_gram5_left_eq box27519_10_gram5_right_eq box27519_10_gram6_checked box27519_10_gram9_checked

private def box27519_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram4_right.bind (run row27519Orientation.signs 9 0x32102160a6b9b8a9a3b5609496b198a1ba91))).map Grid.toRows)
private def box27519_10_gram10_run0 : Option (Grid 12) := box27519_10_gram10_run0Rows.map Grid.ofRows
private theorem box27519_10_gram10_run0_eq : (box27519_10_gram4_right.bind (run row27519Orientation.signs 9 0x32102160a6b9b8a9a3b5609496b198a1ba91)) = box27519_10_gram10_run0 := by decide +kernel

private theorem box27519_10_gram10_run : box27519_10_gram4_right.bind (run row27519Orientation.signs 9 0x32102160a6b9b8a9a3b5609496b198a1ba91) = box27519_10_gram10_run0 :=
  box27519_10_gram10_run0_eq

private def box27519_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_10_gram10_run0 0 0 5 9 (-61512392632890) false).map Grid.toRows)
private def box27519_10_gram10_left : Option (Grid 12) := box27519_10_gram10_leftRows.map Grid.ofRows
private theorem box27519_10_gram10_left_eq : splitChild? row27519Orientation.signs box27519_10_gram10_run0 0 0 5 9 (-61512392632890) false = box27519_10_gram10_left := by decide +kernel

private def box27519_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_10_gram10_run0 0 0 5 9 (-61512392632890) true).map Grid.toRows)
private def box27519_10_gram10_right : Option (Grid 12) := box27519_10_gram10_rightRows.map Grid.ofRows
private theorem box27519_10_gram10_right_eq : splitChild? row27519Orientation.signs box27519_10_gram10_run0 0 0 5 9 (-61512392632890) true = box27519_10_gram10_right := by decide +kernel

private def box27519_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram10_left.bind (run row27519Orientation.signs 32 0xa48686b1b8a1a68186212130321032b663a4819363726381b281a671b26182619841a3413270216073a86094a784a764819386727062a6b186b182b1b8a186a176a184a14391a671b261984190316021b195a195619481939153))).map Grid.toRows)
private def box27519_10_gram11_run0 : Option (Grid 12) := box27519_10_gram11_run0Rows.map Grid.ofRows
private theorem box27519_10_gram11_run0_eq : (box27519_10_gram10_left.bind (run row27519Orientation.signs 32 0xa48686b1b8a1a68186212130321032b663a4819363726381b281a671b26182619841a3413270216073a86094a784a764819386727062a6b186b182b1b8a186a176a184a14391a671b261984190316021b195a195619481939153)) = box27519_10_gram11_run0 := by decide +kernel

private def box27519_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram11_run0.bind (run row27519Orientation.signs 13 0xa48686b1b8a1a68186212130321032b663a4819363726381b281))).map Grid.toRows)
private def box27519_10_gram11_run32 : Option (Grid 12) := box27519_10_gram11_run32Rows.map Grid.ofRows
private theorem box27519_10_gram11_run32_eq : (box27519_10_gram11_run0.bind (run row27519Orientation.signs 13 0xa48686b1b8a1a68186212130321032b663a4819363726381b281)) = box27519_10_gram11_run32 := by decide +kernel

private theorem box27519_10_gram11_run : box27519_10_gram10_left.bind (run row27519Orientation.signs 45 0xa48686b1b8a1a68186212130321032b663a4819363726381b281a671b26182619841a3413270216073a86094a784a764819386727062a6b186b182b1b8a186a176a184a14391a671b261984190316021b195a195619481939153) = box27519_10_gram11_run32 :=
  run_from_eq row27519Orientation.signs 32 13 0xa48686b1b8a1a68186212130321032b663a4819363726381b281a671b26182619841a3413270216073a86094a784a764819386727062a6b186b182b1b8a186a176a184a14391a671b261984190316021b195a195619481939153 box27519_10_gram11_run0_eq (box27519_10_gram11_run32_eq)

def box27519_10_gram11 : Tree 12 := .close 45 0xa48686b1b8a1a68186212130321032b663a4819363726381b281a671b26182619841a3413270216073a86094a784a764819386727062a6b186b182b1b8a186a176a184a14391a671b261984190316021b195a195619481939153
private theorem box27519_10_gram11_checked : box27519_10_gram11.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27519_10_gram11_run (by decide +kernel)

private def box27519_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_10_gram10_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_10_gram12_run0 : Option (Grid 12) := box27519_10_gram12_run0Rows.map Grid.ofRows
private theorem box27519_10_gram12_run0_eq : (box27519_10_gram10_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_10_gram12_run0 := by decide +kernel

private theorem box27519_10_gram12_run : box27519_10_gram10_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_10_gram12_run0 :=
  box27519_10_gram12_run0_eq

def box27519_10_gram12 : Tree 12 := .close 1 0xba95
private theorem box27519_10_gram12_checked : box27519_10_gram12.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27519_10_gram12_run (by decide +kernel)

def box27519_10_gram10 : Tree 12 := .split 9 0x32102160a6b9b8a9a3b5609496b198a1ba91 5 9 (-61512392632890) box27519_10_gram11 box27519_10_gram12
private theorem box27519_10_gram10_checked : box27519_10_gram10.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27519_10_gram10_run box27519_10_gram10_left_eq box27519_10_gram10_right_eq box27519_10_gram11_checked box27519_10_gram12_checked

def box27519_10_gram4 : Tree 12 := .split 0 0x0 1 9 (136965550115617) box27519_10_gram5 box27519_10_gram10
private theorem box27519_10_gram4_checked : box27519_10_gram4.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27519_10_gram4_run box27519_10_gram4_left_eq box27519_10_gram4_right_eq box27519_10_gram5_checked box27519_10_gram10_checked

def box27519_10_gram0 : Tree 12 := .split 14 0x9174a784a184718498a184a1a184917484a1a184718484a143818641 5 9 (-98619066401530) box27519_10_gram1 box27519_10_gram4
private theorem box27519_10_gram0_checked : box27519_10_gram0.checkToFrom row27519Orientation.signs (fun _ => false) box27519_10_start = true :=
  Tree.checkToFrom_split_eq box27519_10_gram0_run box27519_10_gram0_left_eq box27519_10_gram0_right_eq box27519_10_gram1_checked box27519_10_gram4_checked

def box27519_10 : CoherenceTree 12 := .box box27519_10_gram0

theorem box27519_10_checked : box27519_10.withAngles row27519Pattern row27519Orientation.signs row27519Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27519Pattern) (s := row27519Orientation.signs) (cuts := row27519Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27519_10_gram0)
    box27519_10_start_eq box27519_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
