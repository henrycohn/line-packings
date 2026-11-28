module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram3_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_0_gram4_run0 : Option (Grid 11) := box36647_0_gram4_run0Rows.map Grid.ofRows
private theorem box36647_0_gram4_run0_eq : (box36647_0_gram3_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_0_gram4_run0 := by decide +kernel

private theorem box36647_0_gram4_run : box36647_0_gram3_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_0_gram4_run0 :=
  box36647_0_gram4_run0_eq

private def box36647_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram4_run0 0 0 4 6 (-142622073275568) false).map Grid.toRows)
private def box36647_0_gram4_left : Option (Grid 11) := box36647_0_gram4_leftRows.map Grid.ofRows
private theorem box36647_0_gram4_left_eq : splitChild? row36647Orientation.signs box36647_0_gram4_run0 0 0 4 6 (-142622073275568) false = box36647_0_gram4_left := by decide +kernel

private def box36647_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram4_run0 0 0 4 6 (-142622073275568) true).map Grid.toRows)
private def box36647_0_gram4_right : Option (Grid 11) := box36647_0_gram4_rightRows.map Grid.ofRows
private theorem box36647_0_gram4_right_eq : splitChild? row36647Orientation.signs box36647_0_gram4_run0 0 0 4 6 (-142622073275568) true = box36647_0_gram4_right := by decide +kernel

private def box36647_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram4_left.bind (run row36647Orientation.signs 6 0x6194915442a6a49686949564))).map Grid.toRows)
private def box36647_0_gram5_run0 : Option (Grid 11) := box36647_0_gram5_run0Rows.map Grid.ofRows
private theorem box36647_0_gram5_run0_eq : (box36647_0_gram4_left.bind (run row36647Orientation.signs 6 0x6194915442a6a49686949564)) = box36647_0_gram5_run0 := by decide +kernel

private theorem box36647_0_gram5_run : box36647_0_gram4_left.bind (run row36647Orientation.signs 6 0x6194915442a6a49686949564) = box36647_0_gram5_run0 :=
  box36647_0_gram5_run0_eq

private def box36647_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram5_run0 0 0 5 6 (38571021834007) false).map Grid.toRows)
private def box36647_0_gram5_left : Option (Grid 11) := box36647_0_gram5_leftRows.map Grid.ofRows
private theorem box36647_0_gram5_left_eq : splitChild? row36647Orientation.signs box36647_0_gram5_run0 0 0 5 6 (38571021834007) false = box36647_0_gram5_left := by decide +kernel

private def box36647_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram5_run0 0 0 5 6 (38571021834007) true).map Grid.toRows)
private def box36647_0_gram5_right : Option (Grid 11) := box36647_0_gram5_rightRows.map Grid.ofRows
private theorem box36647_0_gram5_right_eq : splitChild? row36647Orientation.signs box36647_0_gram5_run0 0 0 5 6 (38571021834007) true = box36647_0_gram5_right := by decide +kernel

private def box36647_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram5_left.bind (run row36647Orientation.signs 8 0x65a232103120321043a8a465a265216565a2a4523120a2654265216565a221a661a5a265))).map Grid.toRows)
private def box36647_0_gram6_run0 : Option (Grid 11) := box36647_0_gram6_run0Rows.map Grid.ofRows
private theorem box36647_0_gram6_run0_eq : (box36647_0_gram5_left.bind (run row36647Orientation.signs 8 0x65a232103120321043a8a465a265216565a2a4523120a2654265216565a221a661a5a265)) = box36647_0_gram6_run0 := by decide +kernel

private def box36647_0_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram6_run0.bind (run row36647Orientation.signs 8 0x65a232103120321043a8a465a265216565a2a452))).map Grid.toRows)
private def box36647_0_gram6_run8 : Option (Grid 11) := box36647_0_gram6_run8Rows.map Grid.ofRows
private theorem box36647_0_gram6_run8_eq : (box36647_0_gram6_run0.bind (run row36647Orientation.signs 8 0x65a232103120321043a8a465a265216565a2a452)) = box36647_0_gram6_run8 := by decide +kernel

private def box36647_0_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram6_run8.bind (run row36647Orientation.signs 2 0x65a23210))).map Grid.toRows)
private def box36647_0_gram6_run16 : Option (Grid 11) := box36647_0_gram6_run16Rows.map Grid.ofRows
private theorem box36647_0_gram6_run16_eq : (box36647_0_gram6_run8.bind (run row36647Orientation.signs 2 0x65a23210)) = box36647_0_gram6_run16 := by decide +kernel

private theorem box36647_0_gram6_run : box36647_0_gram5_left.bind (run row36647Orientation.signs 18 0x65a232103120321043a8a465a265216565a2a4523120a2654265216565a221a661a5a265) = box36647_0_gram6_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x65a232103120321043a8a465a265216565a2a4523120a2654265216565a221a661a5a265 box36647_0_gram6_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x65a232103120321043a8a465a265216565a2a452 box36647_0_gram6_run8_eq (box36647_0_gram6_run16_eq))

private def box36647_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram6_run16 0 0 4 5 (12558258973617) false).map Grid.toRows)
private def box36647_0_gram6_left : Option (Grid 11) := box36647_0_gram6_leftRows.map Grid.ofRows
private theorem box36647_0_gram6_left_eq : splitChild? row36647Orientation.signs box36647_0_gram6_run16 0 0 4 5 (12558258973617) false = box36647_0_gram6_left := by decide +kernel

private def box36647_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram6_run16 0 0 4 5 (12558258973617) true).map Grid.toRows)
private def box36647_0_gram6_right : Option (Grid 11) := box36647_0_gram6_rightRows.map Grid.ofRows
private theorem box36647_0_gram6_right_eq : splitChild? row36647Orientation.signs box36647_0_gram6_run16 0 0 4 5 (12558258973617) true = box36647_0_gram6_right := by decide +kernel

private def box36647_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram6_left.bind (run row36647Orientation.signs 8 0x3165537474926372312043a892767694a38432747654725474924392937292a6a984a964a465426561949154))).map Grid.toRows)
private def box36647_0_gram7_run0 : Option (Grid 11) := box36647_0_gram7_run0Rows.map Grid.ofRows
private theorem box36647_0_gram7_run0_eq : (box36647_0_gram6_left.bind (run row36647Orientation.signs 8 0x3165537474926372312043a892767694a38432747654725474924392937292a6a984a964a465426561949154)) = box36647_0_gram7_run0 := by decide +kernel

private def box36647_0_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram7_run0.bind (run row36647Orientation.signs 8 0x3165537474926372312043a892767694a38432747654725474924392))).map Grid.toRows)
private def box36647_0_gram7_run8 : Option (Grid 11) := box36647_0_gram7_run8Rows.map Grid.ofRows
private theorem box36647_0_gram7_run8_eq : (box36647_0_gram7_run0.bind (run row36647Orientation.signs 8 0x3165537474926372312043a892767694a38432747654725474924392)) = box36647_0_gram7_run8 := by decide +kernel

private def box36647_0_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram7_run8.bind (run row36647Orientation.signs 6 0x3165537474926372312043a8))).map Grid.toRows)
private def box36647_0_gram7_run16 : Option (Grid 11) := box36647_0_gram7_run16Rows.map Grid.ofRows
private theorem box36647_0_gram7_run16_eq : (box36647_0_gram7_run8.bind (run row36647Orientation.signs 6 0x3165537474926372312043a8)) = box36647_0_gram7_run16 := by decide +kernel

private theorem box36647_0_gram7_run : box36647_0_gram6_left.bind (run row36647Orientation.signs 22 0x3165537474926372312043a892767694a38432747654725474924392937292a6a984a964a465426561949154) = box36647_0_gram7_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x3165537474926372312043a892767694a38432747654725474924392937292a6a984a964a465426561949154 box36647_0_gram7_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x3165537474926372312043a892767694a38432747654725474924392 box36647_0_gram7_run8_eq (box36647_0_gram7_run16_eq))

def box36647_0_gram7 : Tree 11 := .close 22 0x3165537474926372312043a892767694a38432747654725474924392937292a6a984a964a465426561949154
private theorem box36647_0_gram7_checked : box36647_0_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram7_run (by decide +kernel)

private def box36647_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram6_right.bind (run row36647Orientation.signs 8 0xa06260524051502121656194915495644251))).map Grid.toRows)
private def box36647_0_gram8_run0 : Option (Grid 11) := box36647_0_gram8_run0Rows.map Grid.ofRows
private theorem box36647_0_gram8_run0_eq : (box36647_0_gram6_right.bind (run row36647Orientation.signs 8 0xa06260524051502121656194915495644251)) = box36647_0_gram8_run0 := by decide +kernel

private def box36647_0_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram8_run0.bind (run row36647Orientation.signs 1 0xa062))).map Grid.toRows)
private def box36647_0_gram8_run8 : Option (Grid 11) := box36647_0_gram8_run8Rows.map Grid.ofRows
private theorem box36647_0_gram8_run8_eq : (box36647_0_gram8_run0.bind (run row36647Orientation.signs 1 0xa062)) = box36647_0_gram8_run8 := by decide +kernel

private theorem box36647_0_gram8_run : box36647_0_gram6_right.bind (run row36647Orientation.signs 9 0xa06260524051502121656194915495644251) = box36647_0_gram8_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa06260524051502121656194915495644251 box36647_0_gram8_run0_eq (box36647_0_gram8_run8_eq)

private def box36647_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram8_run8 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram8_left : Option (Grid 11) := box36647_0_gram8_leftRows.map Grid.ofRows
private theorem box36647_0_gram8_left_eq : splitChild? row36647Orientation.signs box36647_0_gram8_run8 0 0 4 6 (-168634836135958) false = box36647_0_gram8_left := by decide +kernel

private def box36647_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram8_run8 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram8_right : Option (Grid 11) := box36647_0_gram8_rightRows.map Grid.ofRows
private theorem box36647_0_gram8_right_eq : splitChild? row36647Orientation.signs box36647_0_gram8_run8 0 0 4 6 (-168634836135958) true = box36647_0_gram8_right := by decide +kernel

private def box36647_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram8_left.bind (run row36647Orientation.signs 8 0x80738792809270929072984290a182a992a6a984a96498648654725470837492a0626052874290418041502185a692a682a681a67495a4654265216586a486946194a9649564))).map Grid.toRows)
private def box36647_0_gram9_run0 : Option (Grid 11) := box36647_0_gram9_run0Rows.map Grid.ofRows
private theorem box36647_0_gram9_run0_eq : (box36647_0_gram8_left.bind (run row36647Orientation.signs 8 0x80738792809270929072984290a182a992a6a984a96498648654725470837492a0626052874290418041502185a692a682a681a67495a4654265216586a486946194a9649564)) = box36647_0_gram9_run0 := by decide +kernel

private def box36647_0_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram9_run0.bind (run row36647Orientation.signs 8 0x80738792809270929072984290a182a992a6a984a96498648654725470837492a0626052874290418041502185a692a682a681a67495))).map Grid.toRows)
private def box36647_0_gram9_run8 : Option (Grid 11) := box36647_0_gram9_run8Rows.map Grid.ofRows
private theorem box36647_0_gram9_run8_eq : (box36647_0_gram9_run0.bind (run row36647Orientation.signs 8 0x80738792809270929072984290a182a992a6a984a96498648654725470837492a0626052874290418041502185a692a682a681a67495)) = box36647_0_gram9_run8 := by decide +kernel

private def box36647_0_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram9_run8.bind (run row36647Orientation.signs 8 0x80738792809270929072984290a182a992a6a984a96498648654725470837492a06260528742))).map Grid.toRows)
private def box36647_0_gram9_run16 : Option (Grid 11) := box36647_0_gram9_run16Rows.map Grid.ofRows
private theorem box36647_0_gram9_run16_eq : (box36647_0_gram9_run8.bind (run row36647Orientation.signs 8 0x80738792809270929072984290a182a992a6a984a96498648654725470837492a06260528742)) = box36647_0_gram9_run16 := by decide +kernel

private def box36647_0_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram9_run16.bind (run row36647Orientation.signs 8 0x80738792809270929072984290a182a992a6a984a964))).map Grid.toRows)
private def box36647_0_gram9_run24 : Option (Grid 11) := box36647_0_gram9_run24Rows.map Grid.ofRows
private theorem box36647_0_gram9_run24_eq : (box36647_0_gram9_run16.bind (run row36647Orientation.signs 8 0x80738792809270929072984290a182a992a6a984a964)) = box36647_0_gram9_run24 := by decide +kernel

private def box36647_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram9_run24.bind (run row36647Orientation.signs 3 0x807387928092))).map Grid.toRows)
private def box36647_0_gram9_run32 : Option (Grid 11) := box36647_0_gram9_run32Rows.map Grid.ofRows
private theorem box36647_0_gram9_run32_eq : (box36647_0_gram9_run24.bind (run row36647Orientation.signs 3 0x807387928092)) = box36647_0_gram9_run32 := by decide +kernel

private theorem box36647_0_gram9_run : box36647_0_gram8_left.bind (run row36647Orientation.signs 35 0x80738792809270929072984290a182a992a6a984a96498648654725470837492a0626052874290418041502185a692a682a681a67495a4654265216586a486946194a9649564) = box36647_0_gram9_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x80738792809270929072984290a182a992a6a984a96498648654725470837492a0626052874290418041502185a692a682a681a67495a4654265216586a486946194a9649564 box36647_0_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x80738792809270929072984290a182a992a6a984a96498648654725470837492a0626052874290418041502185a692a682a681a67495 box36647_0_gram9_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x80738792809270929072984290a182a992a6a984a96498648654725470837492a06260528742 box36647_0_gram9_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x80738792809270929072984290a182a992a6a984a964 box36647_0_gram9_run24_eq (box36647_0_gram9_run32_eq))))

def box36647_0_gram9 : Tree 11 := .close 35 0x80738792809270929072984290a182a992a6a984a96498648654725470837492a0626052874290418041502185a692a682a681a67495a4654265216586a486946194a9649564
private theorem box36647_0_gram9_checked : box36647_0_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram9_run (by decide +kernel)

private def box36647_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram8_right.bind (run row36647Orientation.signs 8 0x52105097957470547083879274928092984290a1a96192519041502182a54265a16521656194a964956485649164))).map Grid.toRows)
private def box36647_0_gram10_run0 : Option (Grid 11) := box36647_0_gram10_run0Rows.map Grid.ofRows
private theorem box36647_0_gram10_run0_eq : (box36647_0_gram8_right.bind (run row36647Orientation.signs 8 0x52105097957470547083879274928092984290a1a96192519041502182a54265a16521656194a964956485649164)) = box36647_0_gram10_run0 := by decide +kernel

private def box36647_0_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram10_run0.bind (run row36647Orientation.signs 8 0x52105097957470547083879274928092984290a1a96192519041502182a5))).map Grid.toRows)
private def box36647_0_gram10_run8 : Option (Grid 11) := box36647_0_gram10_run8Rows.map Grid.ofRows
private theorem box36647_0_gram10_run8_eq : (box36647_0_gram10_run0.bind (run row36647Orientation.signs 8 0x52105097957470547083879274928092984290a1a96192519041502182a5)) = box36647_0_gram10_run8 := by decide +kernel

private def box36647_0_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram10_run8.bind (run row36647Orientation.signs 7 0x5210509795747054708387927492))).map Grid.toRows)
private def box36647_0_gram10_run16 : Option (Grid 11) := box36647_0_gram10_run16Rows.map Grid.ofRows
private theorem box36647_0_gram10_run16_eq : (box36647_0_gram10_run8.bind (run row36647Orientation.signs 7 0x5210509795747054708387927492)) = box36647_0_gram10_run16 := by decide +kernel

private theorem box36647_0_gram10_run : box36647_0_gram8_right.bind (run row36647Orientation.signs 23 0x52105097957470547083879274928092984290a1a96192519041502182a54265a16521656194a964956485649164) = box36647_0_gram10_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x52105097957470547083879274928092984290a1a96192519041502182a54265a16521656194a964956485649164 box36647_0_gram10_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x52105097957470547083879274928092984290a1a96192519041502182a5 box36647_0_gram10_run8_eq (box36647_0_gram10_run16_eq))

def box36647_0_gram10 : Tree 11 := .close 23 0x52105097957470547083879274928092984290a1a96192519041502182a54265a16521656194a964956485649164
private theorem box36647_0_gram10_checked : box36647_0_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram10_run (by decide +kernel)

def box36647_0_gram8 : Tree 11 := .split 9 0xa06260524051502121656194915495644251 4 6 (-168634836135958) box36647_0_gram9 box36647_0_gram10
private theorem box36647_0_gram8_checked : box36647_0_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram8_run box36647_0_gram8_left_eq box36647_0_gram8_right_eq box36647_0_gram9_checked box36647_0_gram10_checked

def box36647_0_gram6 : Tree 11 := .split 18 0x65a232103120321043a8a465a265216565a2a4523120a2654265216565a221a661a5a265 4 5 (12558258973617) box36647_0_gram7 box36647_0_gram8
private theorem box36647_0_gram6_checked : box36647_0_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram6_run box36647_0_gram6_left_eq box36647_0_gram6_right_eq box36647_0_gram7_checked box36647_0_gram8_checked

private def box36647_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram5_right.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_0_gram11_run0 : Option (Grid 11) := box36647_0_gram11_run0Rows.map Grid.ofRows
private theorem box36647_0_gram11_run0_eq : (box36647_0_gram5_right.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_0_gram11_run0 := by decide +kernel

private theorem box36647_0_gram11_run : box36647_0_gram5_right.bind (run row36647Orientation.signs 1 0x21a6) = box36647_0_gram11_run0 :=
  box36647_0_gram11_run0_eq

private def box36647_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram11_run0 0 0 5 6 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram11_left : Option (Grid 11) := box36647_0_gram11_leftRows.map Grid.ofRows
private theorem box36647_0_gram11_left_eq : splitChild? row36647Orientation.signs box36647_0_gram11_run0 0 0 5 6 (64583784694397) false = box36647_0_gram11_left := by decide +kernel

private def box36647_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram11_run0 0 0 5 6 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram11_right : Option (Grid 11) := box36647_0_gram11_rightRows.map Grid.ofRows
private theorem box36647_0_gram11_right_eq : splitChild? row36647Orientation.signs box36647_0_gram11_run0 0 0 5 6 (64583784694397) true = box36647_0_gram11_right := by decide +kernel

private def box36647_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram11_left.bind (run row36647Orientation.signs 6 0x426542a6a452a26542656152))).map Grid.toRows)
private def box36647_0_gram12_run0 : Option (Grid 11) := box36647_0_gram12_run0Rows.map Grid.ofRows
private theorem box36647_0_gram12_run0_eq : (box36647_0_gram11_left.bind (run row36647Orientation.signs 6 0x426542a6a452a26542656152)) = box36647_0_gram12_run0 := by decide +kernel

private theorem box36647_0_gram12_run : box36647_0_gram11_left.bind (run row36647Orientation.signs 6 0x426542a6a452a26542656152) = box36647_0_gram12_run0 :=
  box36647_0_gram12_run0_eq

private def box36647_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram12_run0 0 0 4 5 (12558258973617) false).map Grid.toRows)
private def box36647_0_gram12_left : Option (Grid 11) := box36647_0_gram12_leftRows.map Grid.ofRows
private theorem box36647_0_gram12_left_eq : splitChild? row36647Orientation.signs box36647_0_gram12_run0 0 0 4 5 (12558258973617) false = box36647_0_gram12_left := by decide +kernel

private def box36647_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram12_run0 0 0 4 5 (12558258973617) true).map Grid.toRows)
private def box36647_0_gram12_right : Option (Grid 11) := box36647_0_gram12_rightRows.map Grid.ofRows
private theorem box36647_0_gram12_right_eq : splitChild? row36647Orientation.signs box36647_0_gram12_run0 0 0 4 5 (12558258973617) true = box36647_0_gram12_right := by decide +kernel

private def box36647_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram12_left.bind (run row36647Orientation.signs 8 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a3847254749243723120321043a8a38472547492437231203210725474923120321092a6a984a9643120321043a8a46542652165619495649154a452))).map Grid.toRows)
private def box36647_0_gram13_run0 : Option (Grid 11) := box36647_0_gram13_run0Rows.map Grid.ofRows
private theorem box36647_0_gram13_run0_eq : (box36647_0_gram12_left.bind (run row36647Orientation.signs 8 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a3847254749243723120321043a8a38472547492437231203210725474923120321092a6a984a9643120321043a8a46542652165619495649154a452)) = box36647_0_gram13_run0 := by decide +kernel

private def box36647_0_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram13_run0.bind (run row36647Orientation.signs 8 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a3847254749243723120321043a8a38472547492437231203210725474923120321092a6a984a96431203210))).map Grid.toRows)
private def box36647_0_gram13_run8 : Option (Grid 11) := box36647_0_gram13_run8Rows.map Grid.ofRows
private theorem box36647_0_gram13_run8_eq : (box36647_0_gram13_run0.bind (run row36647Orientation.signs 8 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a3847254749243723120321043a8a38472547492437231203210725474923120321092a6a984a96431203210)) = box36647_0_gram13_run8 := by decide +kernel

private def box36647_0_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram13_run8.bind (run row36647Orientation.signs 8 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a3847254749243723120321043a8a384725474924372312032107254))).map Grid.toRows)
private def box36647_0_gram13_run16 : Option (Grid 11) := box36647_0_gram13_run16Rows.map Grid.ofRows
private theorem box36647_0_gram13_run16_eq : (box36647_0_gram13_run8.bind (run row36647Orientation.signs 8 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a3847254749243723120321043a8a384725474924372312032107254)) = box36647_0_gram13_run16 := by decide +kernel

private def box36647_0_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram13_run16.bind (run row36647Orientation.signs 8 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a38472547492437231203210))).map Grid.toRows)
private def box36647_0_gram13_run24 : Option (Grid 11) := box36647_0_gram13_run24Rows.map Grid.ofRows
private theorem box36647_0_gram13_run24_eq : (box36647_0_gram13_run16.bind (run row36647Orientation.signs 8 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a38472547492437231203210)) = box36647_0_gram13_run24 := by decide +kernel

private def box36647_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram13_run24.bind (run row36647Orientation.signs 8 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372))).map Grid.toRows)
private def box36647_0_gram13_run32 : Option (Grid 11) := box36647_0_gram13_run32Rows.map Grid.ofRows
private theorem box36647_0_gram13_run32_eq : (box36647_0_gram13_run24.bind (run row36647Orientation.signs 8 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372)) = box36647_0_gram13_run32 := by decide +kernel

private def box36647_0_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram13_run32.bind (run row36647Orientation.signs 8 0x953131205374327472547492937292a6534293a1a9313120))).map Grid.toRows)
private def box36647_0_gram13_run40 : Option (Grid 11) := box36647_0_gram13_run40Rows.map Grid.ofRows
private theorem box36647_0_gram13_run40_eq : (box36647_0_gram13_run32.bind (run row36647Orientation.signs 8 0x953131205374327472547492937292a6534293a1a9313120)) = box36647_0_gram13_run40 := by decide +kernel

private def box36647_0_gram13_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram13_run40.bind (run row36647Orientation.signs 4 0x9531312053743274))).map Grid.toRows)
private def box36647_0_gram13_run48 : Option (Grid 11) := box36647_0_gram13_run48Rows.map Grid.ofRows
private theorem box36647_0_gram13_run48_eq : (box36647_0_gram13_run40.bind (run row36647Orientation.signs 4 0x9531312053743274)) = box36647_0_gram13_run48 := by decide +kernel

private theorem box36647_0_gram13_run : box36647_0_gram12_left.bind (run row36647Orientation.signs 52 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a3847254749243723120321043a8a38472547492437231203210725474923120321092a6a984a9643120321043a8a46542652165619495649154a452) = box36647_0_gram13_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a3847254749243723120321043a8a38472547492437231203210725474923120321092a6a984a9643120321043a8a46542652165619495649154a452 box36647_0_gram13_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a3847254749243723120321043a8a38472547492437231203210725474923120321092a6a984a96431203210 box36647_0_gram13_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a3847254749243723120321043a8a384725474924372312032107254 box36647_0_gram13_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a38472547492437231203210 box36647_0_gram13_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372 box36647_0_gram13_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x953131205374327472547492937292a6534293a1a9313120 box36647_0_gram13_run40_eq (box36647_0_gram13_run48_eq))))))

def box36647_0_gram13 : Tree 11 := .close 52 0x953131205374327472547492937292a6534293a1a931312043a8a384957432747254749293724372321043a8a3847254749243723120321043a8a38472547492437231203210725474923120321092a6a984a9643120321043a8a46542652165619495649154a452
private theorem box36647_0_gram13_checked : box36647_0_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram13_run (by decide +kernel)

private def box36647_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram12_right.bind (run row36647Orientation.signs 8 0x321031203210a46542652165a4524251))).map Grid.toRows)
private def box36647_0_gram14_run0 : Option (Grid 11) := box36647_0_gram14_run0Rows.map Grid.ofRows
private theorem box36647_0_gram14_run0_eq : (box36647_0_gram12_right.bind (run row36647Orientation.signs 8 0x321031203210a46542652165a4524251)) = box36647_0_gram14_run0 := by decide +kernel

private theorem box36647_0_gram14_run : box36647_0_gram12_right.bind (run row36647Orientation.signs 8 0x321031203210a46542652165a4524251) = box36647_0_gram14_run0 :=
  box36647_0_gram14_run0_eq

private def box36647_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram14_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram14_left : Option (Grid 11) := box36647_0_gram14_leftRows.map Grid.ofRows
private theorem box36647_0_gram14_left_eq : splitChild? row36647Orientation.signs box36647_0_gram14_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram14_left := by decide +kernel

private def box36647_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram14_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram14_right : Option (Grid 11) := box36647_0_gram14_rightRows.map Grid.ofRows
private theorem box36647_0_gram14_right_eq : splitChild? row36647Orientation.signs box36647_0_gram14_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram14_right := by decide +kernel

private def box36647_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram14_left.bind (run row36647Orientation.signs 8 0x8732321082a63184875486547254827374924372874285a682a681a686547254749285a692a66194a984a96485648654915485a67495a465216586a4869461949564))).map Grid.toRows)
private def box36647_0_gram15_run0 : Option (Grid 11) := box36647_0_gram15_run0Rows.map Grid.ofRows
private theorem box36647_0_gram15_run0_eq : (box36647_0_gram14_left.bind (run row36647Orientation.signs 8 0x8732321082a63184875486547254827374924372874285a682a681a686547254749285a692a66194a984a96485648654915485a67495a465216586a4869461949564)) = box36647_0_gram15_run0 := by decide +kernel

private def box36647_0_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram15_run0.bind (run row36647Orientation.signs 8 0x8732321082a63184875486547254827374924372874285a682a681a686547254749285a692a66194a984a964856486549154))).map Grid.toRows)
private def box36647_0_gram15_run8 : Option (Grid 11) := box36647_0_gram15_run8Rows.map Grid.ofRows
private theorem box36647_0_gram15_run8_eq : (box36647_0_gram15_run0.bind (run row36647Orientation.signs 8 0x8732321082a63184875486547254827374924372874285a682a681a686547254749285a692a66194a984a964856486549154)) = box36647_0_gram15_run8 := by decide +kernel

private def box36647_0_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram15_run8.bind (run row36647Orientation.signs 8 0x8732321082a63184875486547254827374924372874285a682a681a6865472547492))).map Grid.toRows)
private def box36647_0_gram15_run16 : Option (Grid 11) := box36647_0_gram15_run16Rows.map Grid.ofRows
private theorem box36647_0_gram15_run16_eq : (box36647_0_gram15_run8.bind (run row36647Orientation.signs 8 0x8732321082a63184875486547254827374924372874285a682a681a6865472547492)) = box36647_0_gram15_run16 := by decide +kernel

private def box36647_0_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram15_run16.bind (run row36647Orientation.signs 8 0x8732321082a6318487548654725482737492))).map Grid.toRows)
private def box36647_0_gram15_run24 : Option (Grid 11) := box36647_0_gram15_run24Rows.map Grid.ofRows
private theorem box36647_0_gram15_run24_eq : (box36647_0_gram15_run16.bind (run row36647Orientation.signs 8 0x8732321082a6318487548654725482737492)) = box36647_0_gram15_run24 := by decide +kernel

private def box36647_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram15_run24.bind (run row36647Orientation.signs 1 0x8732))).map Grid.toRows)
private def box36647_0_gram15_run32 : Option (Grid 11) := box36647_0_gram15_run32Rows.map Grid.ofRows
private theorem box36647_0_gram15_run32_eq : (box36647_0_gram15_run24.bind (run row36647Orientation.signs 1 0x8732)) = box36647_0_gram15_run32 := by decide +kernel

private theorem box36647_0_gram15_run : box36647_0_gram14_left.bind (run row36647Orientation.signs 33 0x8732321082a63184875486547254827374924372874285a682a681a686547254749285a692a66194a984a96485648654915485a67495a465216586a4869461949564) = box36647_0_gram15_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x8732321082a63184875486547254827374924372874285a682a681a686547254749285a692a66194a984a96485648654915485a67495a465216586a4869461949564 box36647_0_gram15_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x8732321082a63184875486547254827374924372874285a682a681a686547254749285a692a66194a984a964856486549154 box36647_0_gram15_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x8732321082a63184875486547254827374924372874285a682a681a6865472547492 box36647_0_gram15_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x8732321082a6318487548654725482737492 box36647_0_gram15_run24_eq (box36647_0_gram15_run32_eq))))

def box36647_0_gram15 : Tree 11 := .close 33 0x8732321082a63184875486547254827374924372874285a682a681a686547254749285a692a66194a984a96485648654915485a67495a465216586a4869461949564
private theorem box36647_0_gram15_checked : box36647_0_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram15_run (by decide +kernel)

private def box36647_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram14_right.bind (run row36647Orientation.signs 8 0x7231329071203120329892867254715470547083827374929372874286a1904182a680658194986492547254749286a19251605140515021426521658194619498649564856491646154))).map Grid.toRows)
private def box36647_0_gram16_run0 : Option (Grid 11) := box36647_0_gram16_run0Rows.map Grid.ofRows
private theorem box36647_0_gram16_run0_eq : (box36647_0_gram14_right.bind (run row36647Orientation.signs 8 0x7231329071203120329892867254715470547083827374929372874286a1904182a680658194986492547254749286a19251605140515021426521658194619498649564856491646154)) = box36647_0_gram16_run0 := by decide +kernel

private def box36647_0_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram16_run0.bind (run row36647Orientation.signs 8 0x7231329071203120329892867254715470547083827374929372874286a1904182a680658194986492547254749286a192516051405150214265))).map Grid.toRows)
private def box36647_0_gram16_run8 : Option (Grid 11) := box36647_0_gram16_run8Rows.map Grid.ofRows
private theorem box36647_0_gram16_run8_eq : (box36647_0_gram16_run0.bind (run row36647Orientation.signs 8 0x7231329071203120329892867254715470547083827374929372874286a1904182a680658194986492547254749286a192516051405150214265)) = box36647_0_gram16_run8 := by decide +kernel

private def box36647_0_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram16_run8.bind (run row36647Orientation.signs 8 0x7231329071203120329892867254715470547083827374929372874286a1904182a68065819498649254))).map Grid.toRows)
private def box36647_0_gram16_run16 : Option (Grid 11) := box36647_0_gram16_run16Rows.map Grid.ofRows
private theorem box36647_0_gram16_run16_eq : (box36647_0_gram16_run8.bind (run row36647Orientation.signs 8 0x7231329071203120329892867254715470547083827374929372874286a1904182a68065819498649254)) = box36647_0_gram16_run16 := by decide +kernel

private def box36647_0_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram16_run16.bind (run row36647Orientation.signs 8 0x7231329071203120329892867254715470547083827374929372))).map Grid.toRows)
private def box36647_0_gram16_run24 : Option (Grid 11) := box36647_0_gram16_run24Rows.map Grid.ofRows
private theorem box36647_0_gram16_run24_eq : (box36647_0_gram16_run16.bind (run row36647Orientation.signs 8 0x7231329071203120329892867254715470547083827374929372)) = box36647_0_gram16_run24 := by decide +kernel

private def box36647_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram16_run24.bind (run row36647Orientation.signs 5 0x72313290712031203298))).map Grid.toRows)
private def box36647_0_gram16_run32 : Option (Grid 11) := box36647_0_gram16_run32Rows.map Grid.ofRows
private theorem box36647_0_gram16_run32_eq : (box36647_0_gram16_run24.bind (run row36647Orientation.signs 5 0x72313290712031203298)) = box36647_0_gram16_run32 := by decide +kernel

private theorem box36647_0_gram16_run : box36647_0_gram14_right.bind (run row36647Orientation.signs 37 0x7231329071203120329892867254715470547083827374929372874286a1904182a680658194986492547254749286a19251605140515021426521658194619498649564856491646154) = box36647_0_gram16_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x7231329071203120329892867254715470547083827374929372874286a1904182a680658194986492547254749286a19251605140515021426521658194619498649564856491646154 box36647_0_gram16_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x7231329071203120329892867254715470547083827374929372874286a1904182a680658194986492547254749286a192516051405150214265 box36647_0_gram16_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x7231329071203120329892867254715470547083827374929372874286a1904182a68065819498649254 box36647_0_gram16_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x7231329071203120329892867254715470547083827374929372 box36647_0_gram16_run24_eq (box36647_0_gram16_run32_eq))))

def box36647_0_gram16 : Tree 11 := .close 37 0x7231329071203120329892867254715470547083827374929372874286a1904182a680658194986492547254749286a19251605140515021426521658194619498649564856491646154
private theorem box36647_0_gram16_checked : box36647_0_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram16_run (by decide +kernel)

def box36647_0_gram14 : Tree 11 := .split 8 0x321031203210a46542652165a4524251 4 6 (-168634836135958) box36647_0_gram15 box36647_0_gram16
private theorem box36647_0_gram14_checked : box36647_0_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram14_run box36647_0_gram14_left_eq box36647_0_gram14_right_eq box36647_0_gram15_checked box36647_0_gram16_checked

def box36647_0_gram12 : Tree 11 := .split 6 0x426542a6a452a26542656152 4 5 (12558258973617) box36647_0_gram13 box36647_0_gram14
private theorem box36647_0_gram12_checked : box36647_0_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram12_run box36647_0_gram12_left_eq box36647_0_gram12_right_eq box36647_0_gram13_checked box36647_0_gram14_checked

private def box36647_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram11_right.bind (run row36647Orientation.signs 7 0x43a8a465a452426542a6a2656152))).map Grid.toRows)
private def box36647_0_gram17_run0 : Option (Grid 11) := box36647_0_gram17_run0Rows.map Grid.ofRows
private theorem box36647_0_gram17_run0_eq : (box36647_0_gram11_right.bind (run row36647Orientation.signs 7 0x43a8a465a452426542a6a2656152)) = box36647_0_gram17_run0 := by decide +kernel

private theorem box36647_0_gram17_run : box36647_0_gram11_right.bind (run row36647Orientation.signs 7 0x43a8a465a452426542a6a2656152) = box36647_0_gram17_run0 :=
  box36647_0_gram17_run0_eq

private def box36647_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram17_run0 0 0 4 5 (12558258973617) false).map Grid.toRows)
private def box36647_0_gram17_left : Option (Grid 11) := box36647_0_gram17_leftRows.map Grid.ofRows
private theorem box36647_0_gram17_left_eq : splitChild? row36647Orientation.signs box36647_0_gram17_run0 0 0 4 5 (12558258973617) false = box36647_0_gram17_left := by decide +kernel

private def box36647_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram17_run0 0 0 4 5 (12558258973617) true).map Grid.toRows)
private def box36647_0_gram17_right : Option (Grid 11) := box36647_0_gram17_rightRows.map Grid.ofRows
private theorem box36647_0_gram17_right_eq : splitChild? row36647Orientation.signs box36647_0_gram17_run0 0 0 4 5 (12558258973617) true = box36647_0_gram17_right := by decide +kernel

private def box36647_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram17_left.bind (run row36647Orientation.signs 8 0x749292a6a98440515021a46542652165619491547451))).map Grid.toRows)
private def box36647_0_gram18_run0 : Option (Grid 11) := box36647_0_gram18_run0Rows.map Grid.ofRows
private theorem box36647_0_gram18_run0_eq : (box36647_0_gram17_left.bind (run row36647Orientation.signs 8 0x749292a6a98440515021a46542652165619491547451)) = box36647_0_gram18_run0 := by decide +kernel

private def box36647_0_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram18_run0.bind (run row36647Orientation.signs 3 0x749292a6a984))).map Grid.toRows)
private def box36647_0_gram18_run8 : Option (Grid 11) := box36647_0_gram18_run8Rows.map Grid.ofRows
private theorem box36647_0_gram18_run8_eq : (box36647_0_gram18_run0.bind (run row36647Orientation.signs 3 0x749292a6a984)) = box36647_0_gram18_run8 := by decide +kernel

private theorem box36647_0_gram18_run : box36647_0_gram17_left.bind (run row36647Orientation.signs 11 0x749292a6a98440515021a46542652165619491547451) = box36647_0_gram18_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x749292a6a98440515021a46542652165619491547451 box36647_0_gram18_run0_eq (box36647_0_gram18_run8_eq)

private def box36647_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram18_run8 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram18_left : Option (Grid 11) := box36647_0_gram18_leftRows.map Grid.ofRows
private theorem box36647_0_gram18_left_eq : splitChild? row36647Orientation.signs box36647_0_gram18_run8 0 0 4 6 (-168634836135958) false = box36647_0_gram18_left := by decide +kernel

private def box36647_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram18_run8 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram18_right : Option (Grid 11) := box36647_0_gram18_rightRows.map Grid.ofRows
private theorem box36647_0_gram18_right_eq : splitChild? row36647Orientation.signs box36647_0_gram18_run8 0 0 4 6 (-168634836135958) true = box36647_0_gram18_right := by decide +kernel

private def box36647_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram18_left.bind (run row36647Orientation.signs 8 0x807387928092709290729041821092a682a68194a98498648654915480547083874280415021821085a682a642a681a6a4654265216586a4869481946194986495649164))).map Grid.toRows)
private def box36647_0_gram19_run0 : Option (Grid 11) := box36647_0_gram19_run0Rows.map Grid.ofRows
private theorem box36647_0_gram19_run0_eq : (box36647_0_gram18_left.bind (run row36647Orientation.signs 8 0x807387928092709290729041821092a682a68194a98498648654915480547083874280415021821085a682a642a681a6a4654265216586a4869481946194986495649164)) = box36647_0_gram19_run0 := by decide +kernel

private def box36647_0_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram19_run0.bind (run row36647Orientation.signs 8 0x807387928092709290729041821092a682a68194a98498648654915480547083874280415021821085a682a642a681a6a4654265))).map Grid.toRows)
private def box36647_0_gram19_run8 : Option (Grid 11) := box36647_0_gram19_run8Rows.map Grid.ofRows
private theorem box36647_0_gram19_run8_eq : (box36647_0_gram19_run0.bind (run row36647Orientation.signs 8 0x807387928092709290729041821092a682a68194a98498648654915480547083874280415021821085a682a642a681a6a4654265)) = box36647_0_gram19_run8 := by decide +kernel

private def box36647_0_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram19_run8.bind (run row36647Orientation.signs 8 0x807387928092709290729041821092a682a68194a9849864865491548054708387428041))).map Grid.toRows)
private def box36647_0_gram19_run16 : Option (Grid 11) := box36647_0_gram19_run16Rows.map Grid.ofRows
private theorem box36647_0_gram19_run16_eq : (box36647_0_gram19_run8.bind (run row36647Orientation.signs 8 0x807387928092709290729041821092a682a68194a9849864865491548054708387428041)) = box36647_0_gram19_run16 := by decide +kernel

private def box36647_0_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram19_run16.bind (run row36647Orientation.signs 8 0x807387928092709290729041821092a682a68194))).map Grid.toRows)
private def box36647_0_gram19_run24 : Option (Grid 11) := box36647_0_gram19_run24Rows.map Grid.ofRows
private theorem box36647_0_gram19_run24_eq : (box36647_0_gram19_run16.bind (run row36647Orientation.signs 8 0x807387928092709290729041821092a682a68194)) = box36647_0_gram19_run24 := by decide +kernel

private def box36647_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram19_run24.bind (run row36647Orientation.signs 2 0x80738792))).map Grid.toRows)
private def box36647_0_gram19_run32 : Option (Grid 11) := box36647_0_gram19_run32Rows.map Grid.ofRows
private theorem box36647_0_gram19_run32_eq : (box36647_0_gram19_run24.bind (run row36647Orientation.signs 2 0x80738792)) = box36647_0_gram19_run32 := by decide +kernel

private theorem box36647_0_gram19_run : box36647_0_gram18_left.bind (run row36647Orientation.signs 34 0x807387928092709290729041821092a682a68194a98498648654915480547083874280415021821085a682a642a681a6a4654265216586a4869481946194986495649164) = box36647_0_gram19_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x807387928092709290729041821092a682a68194a98498648654915480547083874280415021821085a682a642a681a6a4654265216586a4869481946194986495649164 box36647_0_gram19_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x807387928092709290729041821092a682a68194a98498648654915480547083874280415021821085a682a642a681a6a4654265 box36647_0_gram19_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x807387928092709290729041821092a682a68194a9849864865491548054708387428041 box36647_0_gram19_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x807387928092709290729041821092a682a68194 box36647_0_gram19_run24_eq (box36647_0_gram19_run32_eq))))

def box36647_0_gram19 : Tree 11 := .close 34 0x807387928092709290729041821092a682a68194a98498648654915480547083874280415021821085a682a642a681a6a4654265216586a4869481946194986495649164
private theorem box36647_0_gram19_checked : box36647_0_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram19_run (by decide +kernel)

private def box36647_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram18_right.bind (run row36647Orientation.signs 8 0x80738792809270929041821082a992a682a680658194a984a9649864605286a14051502185a681a6a465a165216586a481946194986485649164))).map Grid.toRows)
private def box36647_0_gram20_run0 : Option (Grid 11) := box36647_0_gram20_run0Rows.map Grid.ofRows
private theorem box36647_0_gram20_run0_eq : (box36647_0_gram18_right.bind (run row36647Orientation.signs 8 0x80738792809270929041821082a992a682a680658194a984a9649864605286a14051502185a681a6a465a165216586a481946194986485649164)) = box36647_0_gram20_run0 := by decide +kernel

private def box36647_0_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram20_run0.bind (run row36647Orientation.signs 8 0x80738792809270929041821082a992a682a680658194a984a9649864605286a14051502185a681a6a465))).map Grid.toRows)
private def box36647_0_gram20_run8 : Option (Grid 11) := box36647_0_gram20_run8Rows.map Grid.ofRows
private theorem box36647_0_gram20_run8_eq : (box36647_0_gram20_run0.bind (run row36647Orientation.signs 8 0x80738792809270929041821082a992a682a680658194a984a9649864605286a14051502185a681a6a465)) = box36647_0_gram20_run8 := by decide +kernel

private def box36647_0_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram20_run8.bind (run row36647Orientation.signs 8 0x80738792809270929041821082a992a682a680658194a984a964))).map Grid.toRows)
private def box36647_0_gram20_run16 : Option (Grid 11) := box36647_0_gram20_run16Rows.map Grid.ofRows
private theorem box36647_0_gram20_run16_eq : (box36647_0_gram20_run8.bind (run row36647Orientation.signs 8 0x80738792809270929041821082a992a682a680658194a984a964)) = box36647_0_gram20_run16 := by decide +kernel

private def box36647_0_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram20_run16.bind (run row36647Orientation.signs 5 0x80738792809270929041))).map Grid.toRows)
private def box36647_0_gram20_run24 : Option (Grid 11) := box36647_0_gram20_run24Rows.map Grid.ofRows
private theorem box36647_0_gram20_run24_eq : (box36647_0_gram20_run16.bind (run row36647Orientation.signs 5 0x80738792809270929041)) = box36647_0_gram20_run24 := by decide +kernel

private theorem box36647_0_gram20_run : box36647_0_gram18_right.bind (run row36647Orientation.signs 29 0x80738792809270929041821082a992a682a680658194a984a9649864605286a14051502185a681a6a465a165216586a481946194986485649164) = box36647_0_gram20_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x80738792809270929041821082a992a682a680658194a984a9649864605286a14051502185a681a6a465a165216586a481946194986485649164 box36647_0_gram20_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x80738792809270929041821082a992a682a680658194a984a9649864605286a14051502185a681a6a465 box36647_0_gram20_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x80738792809270929041821082a992a682a680658194a984a964 box36647_0_gram20_run16_eq (box36647_0_gram20_run24_eq)))

def box36647_0_gram20 : Tree 11 := .close 29 0x80738792809270929041821082a992a682a680658194a984a9649864605286a14051502185a681a6a465a165216586a481946194986485649164
private theorem box36647_0_gram20_checked : box36647_0_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram20_run (by decide +kernel)

def box36647_0_gram18 : Tree 11 := .split 11 0x749292a6a98440515021a46542652165619491547451 4 6 (-168634836135958) box36647_0_gram19 box36647_0_gram20
private theorem box36647_0_gram18_checked : box36647_0_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram18_run box36647_0_gram18_left_eq box36647_0_gram18_right_eq box36647_0_gram19_checked box36647_0_gram20_checked

private def box36647_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram17_right.bind (run row36647Orientation.signs 8 0x3210312032103120321031203210312040515021216586a486946154a452645242654251))).map Grid.toRows)
private def box36647_0_gram21_run0 : Option (Grid 11) := box36647_0_gram21_run0Rows.map Grid.ofRows
private theorem box36647_0_gram21_run0_eq : (box36647_0_gram17_right.bind (run row36647Orientation.signs 8 0x3210312032103120321031203210312040515021216586a486946154a452645242654251)) = box36647_0_gram21_run0 := by decide +kernel

private def box36647_0_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram21_run0.bind (run row36647Orientation.signs 8 0x3210312032103120321031203210312040515021))).map Grid.toRows)
private def box36647_0_gram21_run8 : Option (Grid 11) := box36647_0_gram21_run8Rows.map Grid.ofRows
private theorem box36647_0_gram21_run8_eq : (box36647_0_gram21_run0.bind (run row36647Orientation.signs 8 0x3210312032103120321031203210312040515021)) = box36647_0_gram21_run8 := by decide +kernel

private def box36647_0_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram21_run8.bind (run row36647Orientation.signs 2 0x32103120))).map Grid.toRows)
private def box36647_0_gram21_run16 : Option (Grid 11) := box36647_0_gram21_run16Rows.map Grid.ofRows
private theorem box36647_0_gram21_run16_eq : (box36647_0_gram21_run8.bind (run row36647Orientation.signs 2 0x32103120)) = box36647_0_gram21_run16 := by decide +kernel

private theorem box36647_0_gram21_run : box36647_0_gram17_right.bind (run row36647Orientation.signs 18 0x3210312032103120321031203210312040515021216586a486946154a452645242654251) = box36647_0_gram21_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x3210312032103120321031203210312040515021216586a486946154a452645242654251 box36647_0_gram21_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x3210312032103120321031203210312040515021 box36647_0_gram21_run8_eq (box36647_0_gram21_run16_eq))

private def box36647_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram21_run16 0 0 4 6 (-172884666103784) false).map Grid.toRows)
private def box36647_0_gram21_left : Option (Grid 11) := box36647_0_gram21_leftRows.map Grid.ofRows
private theorem box36647_0_gram21_left_eq : splitChild? row36647Orientation.signs box36647_0_gram21_run16 0 0 4 6 (-172884666103784) false = box36647_0_gram21_left := by decide +kernel

private def box36647_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram21_run16 0 0 4 6 (-172884666103784) true).map Grid.toRows)
private def box36647_0_gram21_right : Option (Grid 11) := box36647_0_gram21_rightRows.map Grid.ofRows
private theorem box36647_0_gram21_right_eq : splitChild? row36647Orientation.signs box36647_0_gram21_run16 0 0 4 6 (-172884666103784) true = box36647_0_gram21_right := by decide +kernel

private def box36647_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram21_left.bind (run row36647Orientation.signs 8 0x5341312053979586438586543254938243828210539785a682a69864865493828041821085a682a681a68194619498648564916486549254915440518041502185a642a681a6216586a4869495646154))).map Grid.toRows)
private def box36647_0_gram22_run0 : Option (Grid 11) := box36647_0_gram22_run0Rows.map Grid.ofRows
private theorem box36647_0_gram22_run0_eq : (box36647_0_gram21_left.bind (run row36647Orientation.signs 8 0x5341312053979586438586543254938243828210539785a682a69864865493828041821085a682a681a68194619498648564916486549254915440518041502185a642a681a6216586a4869495646154)) = box36647_0_gram22_run0 := by decide +kernel

private def box36647_0_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram22_run0.bind (run row36647Orientation.signs 8 0x5341312053979586438586543254938243828210539785a682a69864865493828041821085a682a681a681946194986485649164865492549154405180415021))).map Grid.toRows)
private def box36647_0_gram22_run8 : Option (Grid 11) := box36647_0_gram22_run8Rows.map Grid.ofRows
private theorem box36647_0_gram22_run8_eq : (box36647_0_gram22_run0.bind (run row36647Orientation.signs 8 0x5341312053979586438586543254938243828210539785a682a69864865493828041821085a682a681a681946194986485649164865492549154405180415021)) = box36647_0_gram22_run8 := by decide +kernel

private def box36647_0_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram22_run8.bind (run row36647Orientation.signs 8 0x5341312053979586438586543254938243828210539785a682a69864865493828041821085a682a681a6819461949864))).map Grid.toRows)
private def box36647_0_gram22_run16 : Option (Grid 11) := box36647_0_gram22_run16Rows.map Grid.ofRows
private theorem box36647_0_gram22_run16_eq : (box36647_0_gram22_run8.bind (run row36647Orientation.signs 8 0x5341312053979586438586543254938243828210539785a682a69864865493828041821085a682a681a6819461949864)) = box36647_0_gram22_run16 := by decide +kernel

private def box36647_0_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram22_run16.bind (run row36647Orientation.signs 8 0x5341312053979586438586543254938243828210539785a682a6986486549382))).map Grid.toRows)
private def box36647_0_gram22_run24 : Option (Grid 11) := box36647_0_gram22_run24Rows.map Grid.ofRows
private theorem box36647_0_gram22_run24_eq : (box36647_0_gram22_run16.bind (run row36647Orientation.signs 8 0x5341312053979586438586543254938243828210539785a682a6986486549382)) = box36647_0_gram22_run24 := by decide +kernel

private def box36647_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram22_run24.bind (run row36647Orientation.signs 8 0x53413120539795864385865432549382))).map Grid.toRows)
private def box36647_0_gram22_run32 : Option (Grid 11) := box36647_0_gram22_run32Rows.map Grid.ofRows
private theorem box36647_0_gram22_run32_eq : (box36647_0_gram22_run24.bind (run row36647Orientation.signs 8 0x53413120539795864385865432549382)) = box36647_0_gram22_run32 := by decide +kernel

private theorem box36647_0_gram22_run : box36647_0_gram21_left.bind (run row36647Orientation.signs 40 0x5341312053979586438586543254938243828210539785a682a69864865493828041821085a682a681a68194619498648564916486549254915440518041502185a642a681a6216586a4869495646154) = box36647_0_gram22_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x5341312053979586438586543254938243828210539785a682a69864865493828041821085a682a681a68194619498648564916486549254915440518041502185a642a681a6216586a4869495646154 box36647_0_gram22_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x5341312053979586438586543254938243828210539785a682a69864865493828041821085a682a681a681946194986485649164865492549154405180415021 box36647_0_gram22_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x5341312053979586438586543254938243828210539785a682a69864865493828041821085a682a681a6819461949864 box36647_0_gram22_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x5341312053979586438586543254938243828210539785a682a6986486549382 box36647_0_gram22_run24_eq (box36647_0_gram22_run32_eq))))

def box36647_0_gram22 : Tree 11 := .close 40 0x5341312053979586438586543254938243828210539785a682a69864865493828041821085a682a681a68194619498648564916486549254915440518041502185a642a681a6216586a4869495646154
private theorem box36647_0_gram22_checked : box36647_0_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram22_run (by decide +kernel)

private def box36647_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram21_right.bind (run row36647Orientation.signs 8 0x4075507470838792749298428061925160518641954180415021821082a681a621a6a2654265a16586a48194986491646154a462546261526541))).map Grid.toRows)
private def box36647_0_gram23_run0 : Option (Grid 11) := box36647_0_gram23_run0Rows.map Grid.ofRows
private theorem box36647_0_gram23_run0_eq : (box36647_0_gram21_right.bind (run row36647Orientation.signs 8 0x4075507470838792749298428061925160518641954180415021821082a681a621a6a2654265a16586a48194986491646154a462546261526541)) = box36647_0_gram23_run0 := by decide +kernel

private def box36647_0_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram23_run0.bind (run row36647Orientation.signs 8 0x4075507470838792749298428061925160518641954180415021821082a681a621a6a2654265a16586a4))).map Grid.toRows)
private def box36647_0_gram23_run8 : Option (Grid 11) := box36647_0_gram23_run8Rows.map Grid.ofRows
private theorem box36647_0_gram23_run8_eq : (box36647_0_gram23_run0.bind (run row36647Orientation.signs 8 0x4075507470838792749298428061925160518641954180415021821082a681a621a6a2654265a16586a4)) = box36647_0_gram23_run8 := by decide +kernel

private def box36647_0_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram23_run8.bind (run row36647Orientation.signs 8 0x4075507470838792749298428061925160518641954180415021))).map Grid.toRows)
private def box36647_0_gram23_run16 : Option (Grid 11) := box36647_0_gram23_run16Rows.map Grid.ofRows
private theorem box36647_0_gram23_run16_eq : (box36647_0_gram23_run8.bind (run row36647Orientation.signs 8 0x4075507470838792749298428061925160518641954180415021)) = box36647_0_gram23_run16 := by decide +kernel

private def box36647_0_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram23_run16.bind (run row36647Orientation.signs 5 0x40755074708387927492))).map Grid.toRows)
private def box36647_0_gram23_run24 : Option (Grid 11) := box36647_0_gram23_run24Rows.map Grid.ofRows
private theorem box36647_0_gram23_run24_eq : (box36647_0_gram23_run16.bind (run row36647Orientation.signs 5 0x40755074708387927492)) = box36647_0_gram23_run24 := by decide +kernel

private theorem box36647_0_gram23_run : box36647_0_gram21_right.bind (run row36647Orientation.signs 29 0x4075507470838792749298428061925160518641954180415021821082a681a621a6a2654265a16586a48194986491646154a462546261526541) = box36647_0_gram23_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x4075507470838792749298428061925160518641954180415021821082a681a621a6a2654265a16586a48194986491646154a462546261526541 box36647_0_gram23_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x4075507470838792749298428061925160518641954180415021821082a681a621a6a2654265a16586a4 box36647_0_gram23_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x4075507470838792749298428061925160518641954180415021 box36647_0_gram23_run16_eq (box36647_0_gram23_run24_eq)))

def box36647_0_gram23 : Tree 11 := .close 29 0x4075507470838792749298428061925160518641954180415021821082a681a621a6a2654265a16586a48194986491646154a462546261526541
private theorem box36647_0_gram23_checked : box36647_0_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram23_run (by decide +kernel)

def box36647_0_gram21 : Tree 11 := .split 18 0x3210312032103120321031203210312040515021216586a486946154a452645242654251 4 6 (-172884666103784) box36647_0_gram22 box36647_0_gram23
private theorem box36647_0_gram21_checked : box36647_0_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram21_run box36647_0_gram21_left_eq box36647_0_gram21_right_eq box36647_0_gram22_checked box36647_0_gram23_checked

def box36647_0_gram17 : Tree 11 := .split 7 0x43a8a465a452426542a6a2656152 4 5 (12558258973617) box36647_0_gram18 box36647_0_gram21
private theorem box36647_0_gram17_checked : box36647_0_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram17_run box36647_0_gram17_left_eq box36647_0_gram17_right_eq box36647_0_gram18_checked box36647_0_gram21_checked

def box36647_0_gram11 : Tree 11 := .split 1 0x21a6 5 6 (64583784694397) box36647_0_gram12 box36647_0_gram17
private theorem box36647_0_gram11_checked : box36647_0_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram11_run box36647_0_gram11_left_eq box36647_0_gram11_right_eq box36647_0_gram12_checked box36647_0_gram17_checked

def box36647_0_gram5 : Tree 11 := .split 6 0x6194915442a6a49686949564 5 6 (38571021834007) box36647_0_gram6 box36647_0_gram11
private theorem box36647_0_gram5_checked : box36647_0_gram5.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram5_run box36647_0_gram5_left_eq box36647_0_gram5_right_eq box36647_0_gram6_checked box36647_0_gram11_checked

private def box36647_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram4_right.bind (run row36647Orientation.signs 8 0x65a1615265a121a661949154a45242a69564))).map Grid.toRows)
private def box36647_0_gram24_run0 : Option (Grid 11) := box36647_0_gram24_run0Rows.map Grid.ofRows
private theorem box36647_0_gram24_run0_eq : (box36647_0_gram4_right.bind (run row36647Orientation.signs 8 0x65a1615265a121a661949154a45242a69564)) = box36647_0_gram24_run0 := by decide +kernel

private def box36647_0_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram24_run0.bind (run row36647Orientation.signs 1 0x65a1))).map Grid.toRows)
private def box36647_0_gram24_run8 : Option (Grid 11) := box36647_0_gram24_run8Rows.map Grid.ofRows
private theorem box36647_0_gram24_run8_eq : (box36647_0_gram24_run0.bind (run row36647Orientation.signs 1 0x65a1)) = box36647_0_gram24_run8 := by decide +kernel

private theorem box36647_0_gram24_run : box36647_0_gram4_right.bind (run row36647Orientation.signs 9 0x65a1615265a121a661949154a45242a69564) = box36647_0_gram24_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x65a1615265a121a661949154a45242a69564 box36647_0_gram24_run0_eq (box36647_0_gram24_run8_eq)

private def box36647_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram24_run8 0 0 5 6 (46671560955828) false).map Grid.toRows)
private def box36647_0_gram24_left : Option (Grid 11) := box36647_0_gram24_leftRows.map Grid.ofRows
private theorem box36647_0_gram24_left_eq : splitChild? row36647Orientation.signs box36647_0_gram24_run8 0 0 5 6 (46671560955828) false = box36647_0_gram24_left := by decide +kernel

private def box36647_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram24_run8 0 0 5 6 (46671560955828) true).map Grid.toRows)
private def box36647_0_gram24_right : Option (Grid 11) := box36647_0_gram24_rightRows.map Grid.ofRows
private theorem box36647_0_gram24_right_eq : splitChild? row36647Orientation.signs box36647_0_gram24_run8 0 0 5 6 (46671560955828) true = box36647_0_gram24_right := by decide +kernel

private def box36647_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram24_left.bind (run row36647Orientation.signs 8 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265986486a18561405150213120321021a6a165816486a165a1312021a68194619498649164915486a561a5a26595648564))).map Grid.toRows)
private def box36647_0_gram25_run0 : Option (Grid 11) := box36647_0_gram25_run0Rows.map Grid.ofRows
private theorem box36647_0_gram25_run0_eq : (box36647_0_gram24_left.bind (run row36647Orientation.signs 8 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265986486a18561405150213120321021a6a165816486a165a1312021a68194619498649164915486a561a5a26595648564)) = box36647_0_gram25_run0 := by decide +kernel

private def box36647_0_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram25_run0.bind (run row36647Orientation.signs 8 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265986486a18561405150213120321021a6a165816486a165a1312021a681946194))).map Grid.toRows)
private def box36647_0_gram25_run8 : Option (Grid 11) := box36647_0_gram25_run8Rows.map Grid.ofRows
private theorem box36647_0_gram25_run8_eq : (box36647_0_gram25_run0.bind (run row36647Orientation.signs 8 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265986486a18561405150213120321021a6a165816486a165a1312021a681946194)) = box36647_0_gram25_run8 := by decide +kernel

private def box36647_0_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram25_run8.bind (run row36647Orientation.signs 8 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265986486a18561405150213120321021a6))).map Grid.toRows)
private def box36647_0_gram25_run16 : Option (Grid 11) := box36647_0_gram25_run16Rows.map Grid.ofRows
private theorem box36647_0_gram25_run16_eq : (box36647_0_gram25_run8.bind (run row36647Orientation.signs 8 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265986486a18561405150213120321021a6)) = box36647_0_gram25_run16 := by decide +kernel

private def box36647_0_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram25_run16.bind (run row36647Orientation.signs 8 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265))).map Grid.toRows)
private def box36647_0_gram25_run24 : Option (Grid 11) := box36647_0_gram25_run24Rows.map Grid.ofRows
private theorem box36647_0_gram25_run24_eq : (box36647_0_gram25_run16.bind (run row36647Orientation.signs 8 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265)) = box36647_0_gram25_run24 := by decide +kernel

private def box36647_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram25_run24.bind (run row36647Orientation.signs 8 0x81308120312032103298928682a582738073879280927092))).map Grid.toRows)
private def box36647_0_gram25_run32 : Option (Grid 11) := box36647_0_gram25_run32Rows.map Grid.ofRows
private theorem box36647_0_gram25_run32_eq : (box36647_0_gram25_run24.bind (run row36647Orientation.signs 8 0x81308120312032103298928682a582738073879280927092)) = box36647_0_gram25_run32 := by decide +kernel

private def box36647_0_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram25_run32.bind (run row36647Orientation.signs 4 0x8130812031203210))).map Grid.toRows)
private def box36647_0_gram25_run40 : Option (Grid 11) := box36647_0_gram25_run40Rows.map Grid.ofRows
private theorem box36647_0_gram25_run40_eq : (box36647_0_gram25_run32.bind (run row36647Orientation.signs 4 0x8130812031203210)) = box36647_0_gram25_run40 := by decide +kernel

private theorem box36647_0_gram25_run : box36647_0_gram24_left.bind (run row36647Orientation.signs 44 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265986486a18561405150213120321021a6a165816486a165a1312021a68194619498649164915486a561a5a26595648564) = box36647_0_gram25_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265986486a18561405150213120321021a6a165816486a165a1312021a68194619498649164915486a561a5a26595648564 box36647_0_gram25_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265986486a18561405150213120321021a6a165816486a165a1312021a681946194 box36647_0_gram25_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265986486a18561405150213120321021a6 box36647_0_gram25_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265 box36647_0_gram25_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x81308120312032103298928682a582738073879280927092 box36647_0_gram25_run32_eq (box36647_0_gram25_run40_eq)))))

def box36647_0_gram25 : Tree 11 := .close 44 0x81308120312032103298928682a58273807387928092709293728561904131203210928682a5a265986486a18561405150213120321021a6a165816486a165a1312021a68194619498649164915486a561a5a26595648564
private theorem box36647_0_gram25_checked : box36647_0_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram25_run (by decide +kernel)

private def box36647_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram24_right.bind (run row36647Orientation.signs 8 0x321031203210312086a4a46121656152))).map Grid.toRows)
private def box36647_0_gram26_run0 : Option (Grid 11) := box36647_0_gram26_run0Rows.map Grid.ofRows
private theorem box36647_0_gram26_run0_eq : (box36647_0_gram24_right.bind (run row36647Orientation.signs 8 0x321031203210312086a4a46121656152)) = box36647_0_gram26_run0 := by decide +kernel

private theorem box36647_0_gram26_run : box36647_0_gram24_right.bind (run row36647Orientation.signs 8 0x321031203210312086a4a46121656152) = box36647_0_gram26_run0 :=
  box36647_0_gram26_run0_eq

private def box36647_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram26_run0 0 0 4 6 (-116609310415178) false).map Grid.toRows)
private def box36647_0_gram26_left : Option (Grid 11) := box36647_0_gram26_leftRows.map Grid.ofRows
private theorem box36647_0_gram26_left_eq : splitChild? row36647Orientation.signs box36647_0_gram26_run0 0 0 4 6 (-116609310415178) false = box36647_0_gram26_left := by decide +kernel

private def box36647_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram26_run0 0 0 4 6 (-116609310415178) true).map Grid.toRows)
private def box36647_0_gram26_right : Option (Grid 11) := box36647_0_gram26_rightRows.map Grid.ofRows
private theorem box36647_0_gram26_right_eq : splitChild? row36647Orientation.signs box36647_0_gram26_run0 0 0 4 6 (-116609310415178) true = box36647_0_gram26_right := by decide +kernel

private def box36647_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram26_left.bind (run row36647Orientation.signs 8 0x807387928092709292868273879286a19041823082a992a6a9649864816486a1a4614051502121a682a581946194986485649164))).map Grid.toRows)
private def box36647_0_gram27_run0 : Option (Grid 11) := box36647_0_gram27_run0Rows.map Grid.ofRows
private theorem box36647_0_gram27_run0_eq : (box36647_0_gram26_left.bind (run row36647Orientation.signs 8 0x807387928092709292868273879286a19041823082a992a6a9649864816486a1a4614051502121a682a581946194986485649164)) = box36647_0_gram27_run0 := by decide +kernel

private def box36647_0_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram27_run0.bind (run row36647Orientation.signs 8 0x807387928092709292868273879286a19041823082a992a6a9649864816486a1a4614051))).map Grid.toRows)
private def box36647_0_gram27_run8 : Option (Grid 11) := box36647_0_gram27_run8Rows.map Grid.ofRows
private theorem box36647_0_gram27_run8_eq : (box36647_0_gram27_run0.bind (run row36647Orientation.signs 8 0x807387928092709292868273879286a19041823082a992a6a9649864816486a1a4614051)) = box36647_0_gram27_run8 := by decide +kernel

private def box36647_0_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram27_run8.bind (run row36647Orientation.signs 8 0x807387928092709292868273879286a190418230))).map Grid.toRows)
private def box36647_0_gram27_run16 : Option (Grid 11) := box36647_0_gram27_run16Rows.map Grid.ofRows
private theorem box36647_0_gram27_run16_eq : (box36647_0_gram27_run8.bind (run row36647Orientation.signs 8 0x807387928092709292868273879286a190418230)) = box36647_0_gram27_run16 := by decide +kernel

private def box36647_0_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram27_run16.bind (run row36647Orientation.signs 2 0x80738792))).map Grid.toRows)
private def box36647_0_gram27_run24 : Option (Grid 11) := box36647_0_gram27_run24Rows.map Grid.ofRows
private theorem box36647_0_gram27_run24_eq : (box36647_0_gram27_run16.bind (run row36647Orientation.signs 2 0x80738792)) = box36647_0_gram27_run24 := by decide +kernel

private theorem box36647_0_gram27_run : box36647_0_gram26_left.bind (run row36647Orientation.signs 26 0x807387928092709292868273879286a19041823082a992a6a9649864816486a1a4614051502121a682a581946194986485649164) = box36647_0_gram27_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x807387928092709292868273879286a19041823082a992a6a9649864816486a1a4614051502121a682a581946194986485649164 box36647_0_gram27_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x807387928092709292868273879286a19041823082a992a6a9649864816486a1a4614051 box36647_0_gram27_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x807387928092709292868273879286a190418230 box36647_0_gram27_run16_eq (box36647_0_gram27_run24_eq)))

def box36647_0_gram27 : Tree 11 := .close 26 0x807387928092709292868273879286a19041823082a992a6a9649864816486a1a4614051502121a682a581946194986485649164
private theorem box36647_0_gram27_checked : box36647_0_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram27_run (by decide +kernel)

private def box36647_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram26_right.bind (run row36647Orientation.signs 8 0x3210329831988296928682a598648164937286a1856192a66194a96491648164a461))).map Grid.toRows)
private def box36647_0_gram28_run0 : Option (Grid 11) := box36647_0_gram28_run0Rows.map Grid.ofRows
private theorem box36647_0_gram28_run0_eq : (box36647_0_gram26_right.bind (run row36647Orientation.signs 8 0x3210329831988296928682a598648164937286a1856192a66194a96491648164a461)) = box36647_0_gram28_run0 := by decide +kernel

private def box36647_0_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram28_run0.bind (run row36647Orientation.signs 8 0x3210329831988296928682a5986481649372))).map Grid.toRows)
private def box36647_0_gram28_run8 : Option (Grid 11) := box36647_0_gram28_run8Rows.map Grid.ofRows
private theorem box36647_0_gram28_run8_eq : (box36647_0_gram28_run0.bind (run row36647Orientation.signs 8 0x3210329831988296928682a5986481649372)) = box36647_0_gram28_run8 := by decide +kernel

private def box36647_0_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram28_run8.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_0_gram28_run16 : Option (Grid 11) := box36647_0_gram28_run16Rows.map Grid.ofRows
private theorem box36647_0_gram28_run16_eq : (box36647_0_gram28_run8.bind (run row36647Orientation.signs 1 0x3210)) = box36647_0_gram28_run16 := by decide +kernel

private theorem box36647_0_gram28_run : box36647_0_gram26_right.bind (run row36647Orientation.signs 17 0x3210329831988296928682a598648164937286a1856192a66194a96491648164a461) = box36647_0_gram28_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x3210329831988296928682a598648164937286a1856192a66194a96491648164a461 box36647_0_gram28_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x3210329831988296928682a5986481649372 box36647_0_gram28_run8_eq (box36647_0_gram28_run16_eq))

def box36647_0_gram28 : Tree 11 := .close 17 0x3210329831988296928682a598648164937286a1856192a66194a96491648164a461
private theorem box36647_0_gram28_checked : box36647_0_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram28_run (by decide +kernel)

def box36647_0_gram26 : Tree 11 := .split 8 0x321031203210312086a4a46121656152 4 6 (-116609310415178) box36647_0_gram27 box36647_0_gram28
private theorem box36647_0_gram26_checked : box36647_0_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram26_run box36647_0_gram26_left_eq box36647_0_gram26_right_eq box36647_0_gram27_checked box36647_0_gram28_checked

def box36647_0_gram24 : Tree 11 := .split 9 0x65a1615265a121a661949154a45242a69564 5 6 (46671560955828) box36647_0_gram25 box36647_0_gram26
private theorem box36647_0_gram24_checked : box36647_0_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram24_run box36647_0_gram24_left_eq box36647_0_gram24_right_eq box36647_0_gram25_checked box36647_0_gram26_checked

def box36647_0_gram4 : Tree 11 := .split 1 0x4251 4 6 (-142622073275568) box36647_0_gram5 box36647_0_gram24
theorem box36647_0_gram4_checked : box36647_0_gram4.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram4_run box36647_0_gram4_left_eq box36647_0_gram4_right_eq box36647_0_gram5_checked box36647_0_gram24_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
