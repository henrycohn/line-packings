module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box12.Bounds

/-! # Gram checks for row 30327 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30327_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram0_left.bind (run row30327Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30327_12_gram1_run0 : Option (Grid 12) := box30327_12_gram1_run0Rows.map Grid.ofRows
private theorem box30327_12_gram1_run0_eq : (box30327_12_gram0_left.bind (run row30327Orientation.signs 2 0x31202150)) = box30327_12_gram1_run0 := by decide +kernel

private theorem box30327_12_gram1_run : box30327_12_gram0_left.bind (run row30327Orientation.signs 2 0x31202150) = box30327_12_gram1_run0 :=
  box30327_12_gram1_run0_eq

private def box30327_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram1_run0 0 0 0 8 (117589355706549) false).map Grid.toRows)
private def box30327_12_gram1_left : Option (Grid 12) := box30327_12_gram1_leftRows.map Grid.ofRows
private theorem box30327_12_gram1_left_eq : splitChild? row30327Orientation.signs box30327_12_gram1_run0 0 0 0 8 (117589355706549) false = box30327_12_gram1_left := by decide +kernel

private def box30327_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram1_run0 0 0 0 8 (117589355706549) true).map Grid.toRows)
private def box30327_12_gram1_right : Option (Grid 12) := box30327_12_gram1_rightRows.map Grid.ofRows
private theorem box30327_12_gram1_right_eq : splitChild? row30327Orientation.signs box30327_12_gram1_run0 0 0 0 8 (117589355706549) true = box30327_12_gram1_right := by decide +kernel

private def box30327_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram1_left.bind (run row30327Orientation.signs 31 0x521050b8b0a880535082b0518230532032105082318081208210b083a083805353203210a05121503120321050822150821081baa1855082318081208210))).map Grid.toRows)
private def box30327_12_gram2_run0 : Option (Grid 12) := box30327_12_gram2_run0Rows.map Grid.ofRows
private theorem box30327_12_gram2_run0_eq : (box30327_12_gram1_left.bind (run row30327Orientation.signs 31 0x521050b8b0a880535082b0518230532032105082318081208210b083a083805353203210a05121503120321050822150821081baa1855082318081208210)) = box30327_12_gram2_run0 := by decide +kernel

private theorem box30327_12_gram2_run : box30327_12_gram1_left.bind (run row30327Orientation.signs 31 0x521050b8b0a880535082b0518230532032105082318081208210b083a083805353203210a05121503120321050822150821081baa1855082318081208210) = box30327_12_gram2_run0 :=
  box30327_12_gram2_run0_eq

def box30327_12_gram2 : Tree 12 := .close 31 0x521050b8b0a880535082b0518230532032105082318081208210b083a083805353203210a05121503120321050822150821081baa1855082318081208210
private theorem box30327_12_gram2_checked : box30327_12_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram2_run (by decide +kernel)

private theorem box30327_12_gram3_run : box30327_12_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_12_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_12_gram1_right

private def box30327_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram1_right 0 0 0 5 (72088758595503) false).map Grid.toRows)
private def box30327_12_gram3_left : Option (Grid 12) := box30327_12_gram3_leftRows.map Grid.ofRows
private theorem box30327_12_gram3_left_eq : splitChild? row30327Orientation.signs box30327_12_gram1_right 0 0 0 5 (72088758595503) false = box30327_12_gram3_left := by decide +kernel

private def box30327_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram1_right 0 0 0 5 (72088758595503) true).map Grid.toRows)
private def box30327_12_gram3_right : Option (Grid 12) := box30327_12_gram3_rightRows.map Grid.ofRows
private theorem box30327_12_gram3_right_eq : splitChild? row30327Orientation.signs box30327_12_gram1_right 0 0 0 5 (72088758595503) true = box30327_12_gram3_right := by decide +kernel

private def box30327_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram3_left.bind (run row30327Orientation.signs 8 0x80535380532032108053502121505310))).map Grid.toRows)
private def box30327_12_gram4_run0 : Option (Grid 12) := box30327_12_gram4_run0Rows.map Grid.ofRows
private theorem box30327_12_gram4_run0_eq : (box30327_12_gram3_left.bind (run row30327Orientation.signs 8 0x80535380532032108053502121505310)) = box30327_12_gram4_run0 := by decide +kernel

private theorem box30327_12_gram4_run : box30327_12_gram3_left.bind (run row30327Orientation.signs 8 0x80535380532032108053502121505310) = box30327_12_gram4_run0 :=
  box30327_12_gram4_run0_eq

def box30327_12_gram4 : Tree 12 := .close 8 0x80535380532032108053502121505310
private theorem box30327_12_gram4_checked : box30327_12_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram4_run (by decide +kernel)

private def box30327_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram3_right.bind (run row30327Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30327_12_gram5_run0 : Option (Grid 12) := box30327_12_gram5_run0Rows.map Grid.ofRows
private theorem box30327_12_gram5_run0_eq : (box30327_12_gram3_right.bind (run row30327Orientation.signs 1 0x6052)) = box30327_12_gram5_run0 := by decide +kernel

private theorem box30327_12_gram5_run : box30327_12_gram3_right.bind (run row30327Orientation.signs 1 0x6052) = box30327_12_gram5_run0 :=
  box30327_12_gram5_run0_eq

private def box30327_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram5_run0 0 0 0 8 (163089952817594) false).map Grid.toRows)
private def box30327_12_gram5_left : Option (Grid 12) := box30327_12_gram5_leftRows.map Grid.ofRows
private theorem box30327_12_gram5_left_eq : splitChild? row30327Orientation.signs box30327_12_gram5_run0 0 0 0 8 (163089952817594) false = box30327_12_gram5_left := by decide +kernel

private def box30327_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram5_run0 0 0 0 8 (163089952817594) true).map Grid.toRows)
private def box30327_12_gram5_right : Option (Grid 12) := box30327_12_gram5_rightRows.map Grid.ofRows
private theorem box30327_12_gram5_right_eq : splitChild? row30327Orientation.signs box30327_12_gram5_run0 0 0 0 8 (163089952817594) true = box30327_12_gram5_right := by decide +kernel

private def box30327_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram5_left.bind (run row30327Orientation.signs 24 0x80a5a085a065a083508365b2a3b131b05310b285a18560a2b052318082508150b285a083508380535310b2a831808210))).map Grid.toRows)
private def box30327_12_gram6_run0 : Option (Grid 12) := box30327_12_gram6_run0Rows.map Grid.ofRows
private theorem box30327_12_gram6_run0_eq : (box30327_12_gram5_left.bind (run row30327Orientation.signs 24 0x80a5a085a065a083508365b2a3b131b05310b285a18560a2b052318082508150b285a083508380535310b2a831808210)) = box30327_12_gram6_run0 := by decide +kernel

private theorem box30327_12_gram6_run : box30327_12_gram5_left.bind (run row30327Orientation.signs 24 0x80a5a085a065a083508365b2a3b131b05310b285a18560a2b052318082508150b285a083508380535310b2a831808210) = box30327_12_gram6_run0 :=
  box30327_12_gram6_run0_eq

def box30327_12_gram6 : Tree 12 := .close 24 0x80a5a085a065a083508365b2a3b131b05310b285a18560a2b052318082508150b285a083508380535310b2a831808210
private theorem box30327_12_gram6_checked : box30327_12_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram6_run (by decide +kernel)

private theorem box30327_12_gram7_run : box30327_12_gram5_right.bind (run row30327Orientation.signs 0 0x0) = box30327_12_gram5_right :=
  run_from_zero row30327Orientation.signs 0 box30327_12_gram5_right

private def box30327_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram5_right 0 0 0 5 (94839057151026) false).map Grid.toRows)
private def box30327_12_gram7_left : Option (Grid 12) := box30327_12_gram7_leftRows.map Grid.ofRows
private theorem box30327_12_gram7_left_eq : splitChild? row30327Orientation.signs box30327_12_gram5_right 0 0 0 5 (94839057151026) false = box30327_12_gram7_left := by decide +kernel

private def box30327_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram5_right 0 0 0 5 (94839057151026) true).map Grid.toRows)
private def box30327_12_gram7_right : Option (Grid 12) := box30327_12_gram7_rightRows.map Grid.ofRows
private theorem box30327_12_gram7_right_eq : splitChild? row30327Orientation.signs box30327_12_gram5_right 0 0 0 5 (94839057151026) true = box30327_12_gram7_right := by decide +kernel

private def box30327_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram7_left.bind (run row30327Orientation.signs 5 0x53203210312032102150))).map Grid.toRows)
private def box30327_12_gram8_run0 : Option (Grid 12) := box30327_12_gram8_run0Rows.map Grid.ofRows
private theorem box30327_12_gram8_run0_eq : (box30327_12_gram7_left.bind (run row30327Orientation.signs 5 0x53203210312032102150)) = box30327_12_gram8_run0 := by decide +kernel

private theorem box30327_12_gram8_run : box30327_12_gram7_left.bind (run row30327Orientation.signs 5 0x53203210312032102150) = box30327_12_gram8_run0 :=
  box30327_12_gram8_run0_eq

private def box30327_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram8_run0 0 0 0 8 (186458320310015) false).map Grid.toRows)
private def box30327_12_gram8_left : Option (Grid 12) := box30327_12_gram8_leftRows.map Grid.ofRows
private theorem box30327_12_gram8_left_eq : splitChild? row30327Orientation.signs box30327_12_gram8_run0 0 0 0 8 (186458320310015) false = box30327_12_gram8_left := by decide +kernel

private def box30327_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram8_run0 0 0 0 8 (186458320310015) true).map Grid.toRows)
private def box30327_12_gram8_right : Option (Grid 12) := box30327_12_gram8_rightRows.map Grid.ofRows
private theorem box30327_12_gram8_right_eq : splitChild? row30327Orientation.signs box30327_12_gram8_run0 0 0 0 8 (186458320310015) true = box30327_12_gram8_right := by decide +kernel

private def box30327_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram8_left.bind (run row30327Orientation.signs 1 0x5380))).map Grid.toRows)
private def box30327_12_gram9_run0 : Option (Grid 12) := box30327_12_gram9_run0Rows.map Grid.ofRows
private theorem box30327_12_gram9_run0_eq : (box30327_12_gram8_left.bind (run row30327Orientation.signs 1 0x5380)) = box30327_12_gram9_run0 := by decide +kernel

private theorem box30327_12_gram9_run : box30327_12_gram8_left.bind (run row30327Orientation.signs 1 0x5380) = box30327_12_gram9_run0 :=
  box30327_12_gram9_run0_eq

def box30327_12_gram9 : Tree 12 := .close 1 0x5380
private theorem box30327_12_gram9_checked : box30327_12_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram9_run (by decide +kernel)

private def box30327_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram8_right.bind (run row30327Orientation.signs 5 0x32515380318081508130))).map Grid.toRows)
private def box30327_12_gram10_run0 : Option (Grid 12) := box30327_12_gram10_run0Rows.map Grid.ofRows
private theorem box30327_12_gram10_run0_eq : (box30327_12_gram8_right.bind (run row30327Orientation.signs 5 0x32515380318081508130)) = box30327_12_gram10_run0 := by decide +kernel

private theorem box30327_12_gram10_run : box30327_12_gram8_right.bind (run row30327Orientation.signs 5 0x32515380318081508130) = box30327_12_gram10_run0 :=
  box30327_12_gram10_run0_eq

def box30327_12_gram10 : Tree 12 := .close 5 0x32515380318081508130
private theorem box30327_12_gram10_checked : box30327_12_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram10_run (by decide +kernel)

def box30327_12_gram8 : Tree 12 := .split 5 0x53203210312032102150 0 8 (186458320310015) box30327_12_gram9 box30327_12_gram10
private theorem box30327_12_gram8_checked : box30327_12_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram8_run box30327_12_gram8_left_eq box30327_12_gram8_right_eq box30327_12_gram9_checked box30327_12_gram10_checked

private theorem box30327_12_gram11_run : box30327_12_gram7_right.bind (run row30327Orientation.signs 0 0x0) = box30327_12_gram7_right :=
  run_from_zero row30327Orientation.signs 0 box30327_12_gram7_right

private def box30327_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram7_right 0 0 0 8 (185840251373117) false).map Grid.toRows)
private def box30327_12_gram11_left : Option (Grid 12) := box30327_12_gram11_leftRows.map Grid.ofRows
private theorem box30327_12_gram11_left_eq : splitChild? row30327Orientation.signs box30327_12_gram7_right 0 0 0 8 (185840251373117) false = box30327_12_gram11_left := by decide +kernel

private def box30327_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram7_right 0 0 0 8 (185840251373117) true).map Grid.toRows)
private def box30327_12_gram11_right : Option (Grid 12) := box30327_12_gram11_rightRows.map Grid.ofRows
private theorem box30327_12_gram11_right_eq : splitChild? row30327Orientation.signs box30327_12_gram7_right 0 0 0 8 (185840251373117) true = box30327_12_gram11_right := by decide +kernel

private def box30327_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram11_left.bind (run row30327Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box30327_12_gram12_run0 : Option (Grid 12) := box30327_12_gram12_run0Rows.map Grid.ofRows
private theorem box30327_12_gram12_run0_eq : (box30327_12_gram11_left.bind (run row30327Orientation.signs 4 0x8053538053103180)) = box30327_12_gram12_run0 := by decide +kernel

private theorem box30327_12_gram12_run : box30327_12_gram11_left.bind (run row30327Orientation.signs 4 0x8053538053103180) = box30327_12_gram12_run0 :=
  box30327_12_gram12_run0_eq

def box30327_12_gram12 : Tree 12 := .close 4 0x8053538053103180
private theorem box30327_12_gram12_checked : box30327_12_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram12_run (by decide +kernel)

private def box30327_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram11_right.bind (run row30327Orientation.signs 10 0x8350508380535380531031505310318081508130))).map Grid.toRows)
private def box30327_12_gram13_run0 : Option (Grid 12) := box30327_12_gram13_run0Rows.map Grid.ofRows
private theorem box30327_12_gram13_run0_eq : (box30327_12_gram11_right.bind (run row30327Orientation.signs 10 0x8350508380535380531031505310318081508130)) = box30327_12_gram13_run0 := by decide +kernel

private theorem box30327_12_gram13_run : box30327_12_gram11_right.bind (run row30327Orientation.signs 10 0x8350508380535380531031505310318081508130) = box30327_12_gram13_run0 :=
  box30327_12_gram13_run0_eq

def box30327_12_gram13 : Tree 12 := .close 10 0x8350508380535380531031505310318081508130
private theorem box30327_12_gram13_checked : box30327_12_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram13_run (by decide +kernel)

def box30327_12_gram11 : Tree 12 := .split 0 0x0 0 8 (185840251373117) box30327_12_gram12 box30327_12_gram13
private theorem box30327_12_gram11_checked : box30327_12_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram11_run box30327_12_gram11_left_eq box30327_12_gram11_right_eq box30327_12_gram12_checked box30327_12_gram13_checked

def box30327_12_gram7 : Tree 12 := .split 0 0x0 0 5 (94839057151026) box30327_12_gram8 box30327_12_gram11
private theorem box30327_12_gram7_checked : box30327_12_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram7_run box30327_12_gram7_left_eq box30327_12_gram7_right_eq box30327_12_gram8_checked box30327_12_gram11_checked

def box30327_12_gram5 : Tree 12 := .split 1 0x6052 0 8 (163089952817594) box30327_12_gram6 box30327_12_gram7
private theorem box30327_12_gram5_checked : box30327_12_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram5_run box30327_12_gram5_left_eq box30327_12_gram5_right_eq box30327_12_gram6_checked box30327_12_gram7_checked

def box30327_12_gram3 : Tree 12 := .split 0 0x0 0 5 (72088758595503) box30327_12_gram4 box30327_12_gram5
private theorem box30327_12_gram3_checked : box30327_12_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram3_run box30327_12_gram3_left_eq box30327_12_gram3_right_eq box30327_12_gram4_checked box30327_12_gram5_checked

def box30327_12_gram1 : Tree 12 := .split 2 0x31202150 0 8 (117589355706549) box30327_12_gram2 box30327_12_gram3
theorem box30327_12_gram1_checked : box30327_12_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram1_run box30327_12_gram1_left_eq box30327_12_gram1_right_eq box30327_12_gram2_checked box30327_12_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
