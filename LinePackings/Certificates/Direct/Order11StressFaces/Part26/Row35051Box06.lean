module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (196796924326324, 197226789392319)))).map Grid.toRows)
private def box35051_6_start : Option (Grid 11) := box35051_6_startRows.map Grid.ofRows
private theorem box35051_6_start_eq : (some (angleStart row35051Pattern row35051Cuts (196796924326324, 197226789392319))) = box35051_6_start := by decide +kernel

private def box35051_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_start.bind (run row35051Orientation.signs 8 0x52633210213032102130321021303210a39891849563615321303210))).map Grid.toRows)
private def box35051_6_gram0_run0 : Option (Grid 11) := box35051_6_gram0_run0Rows.map Grid.ofRows
private theorem box35051_6_gram0_run0_eq : (box35051_6_start.bind (run row35051Orientation.signs 8 0x52633210213032102130321021303210a39891849563615321303210)) = box35051_6_gram0_run0 := by decide +kernel

private def box35051_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram0_run0.bind (run row35051Orientation.signs 6 0x526332102130321021303210))).map Grid.toRows)
private def box35051_6_gram0_run8 : Option (Grid 11) := box35051_6_gram0_run8Rows.map Grid.ofRows
private theorem box35051_6_gram0_run8_eq : (box35051_6_gram0_run0.bind (run row35051Orientation.signs 6 0x526332102130321021303210)) = box35051_6_gram0_run8 := by decide +kernel

private theorem box35051_6_gram0_run : box35051_6_start.bind (run row35051Orientation.signs 14 0x52633210213032102130321021303210a39891849563615321303210) = box35051_6_gram0_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x52633210213032102130321021303210a39891849563615321303210 box35051_6_gram0_run0_eq (box35051_6_gram0_run8_eq)

private def box35051_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram0_run8 0 0 5 9 (-100667809781159) false).map Grid.toRows)
private def box35051_6_gram0_left : Option (Grid 11) := box35051_6_gram0_leftRows.map Grid.ofRows
private theorem box35051_6_gram0_left_eq : splitChild? row35051Orientation.signs box35051_6_gram0_run8 0 0 5 9 (-100667809781159) false = box35051_6_gram0_left := by decide +kernel

private def box35051_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram0_run8 0 0 5 9 (-100667809781159) true).map Grid.toRows)
private def box35051_6_gram0_right : Option (Grid 11) := box35051_6_gram0_rightRows.map Grid.ofRows
private theorem box35051_6_gram0_right_eq : splitChild? row35051Orientation.signs box35051_6_gram0_run8 0 0 5 9 (-100667809781159) true = box35051_6_gram0_right := by decide +kernel

private theorem box35051_6_gram1_run : box35051_6_gram0_left.bind (run row35051Orientation.signs 0 0x0) = box35051_6_gram0_left :=
  run_from_zero row35051Orientation.signs 0 box35051_6_gram0_left

private def box35051_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram0_left 0 0 1 9 (90198691938074) false).map Grid.toRows)
private def box35051_6_gram1_left : Option (Grid 11) := box35051_6_gram1_leftRows.map Grid.ofRows
private theorem box35051_6_gram1_left_eq : splitChild? row35051Orientation.signs box35051_6_gram0_left 0 0 1 9 (90198691938074) false = box35051_6_gram1_left := by decide +kernel

private def box35051_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram0_left 0 0 1 9 (90198691938074) true).map Grid.toRows)
private def box35051_6_gram1_right : Option (Grid 11) := box35051_6_gram1_rightRows.map Grid.ofRows
private theorem box35051_6_gram1_right_eq : splitChild? row35051Orientation.signs box35051_6_gram0_left 0 0 1 9 (90198691938074) true = box35051_6_gram1_right := by decide +kernel

private def box35051_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram1_left.bind (run row35051Orientation.signs 2 0x85318193))).map Grid.toRows)
private def box35051_6_gram2_run0 : Option (Grid 11) := box35051_6_gram2_run0Rows.map Grid.ofRows
private theorem box35051_6_gram2_run0_eq : (box35051_6_gram1_left.bind (run row35051Orientation.signs 2 0x85318193)) = box35051_6_gram2_run0 := by decide +kernel

private theorem box35051_6_gram2_run : box35051_6_gram1_left.bind (run row35051Orientation.signs 2 0x85318193) = box35051_6_gram2_run0 :=
  box35051_6_gram2_run0_eq

private def box35051_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram2_run0 0 0 5 9 (-148947299586739) false).map Grid.toRows)
private def box35051_6_gram2_left : Option (Grid 11) := box35051_6_gram2_leftRows.map Grid.ofRows
private theorem box35051_6_gram2_left_eq : splitChild? row35051Orientation.signs box35051_6_gram2_run0 0 0 5 9 (-148947299586739) false = box35051_6_gram2_left := by decide +kernel

private def box35051_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram2_run0 0 0 5 9 (-148947299586739) true).map Grid.toRows)
private def box35051_6_gram2_right : Option (Grid 11) := box35051_6_gram2_rightRows.map Grid.ofRows
private theorem box35051_6_gram2_right_eq : splitChild? row35051Orientation.signs box35051_6_gram2_run0 0 0 5 9 (-148947299586739) true = box35051_6_gram2_right := by decide +kernel

private def box35051_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram2_left.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a983a398a965))).map Grid.toRows)
private def box35051_6_gram3_run0 : Option (Grid 11) := box35051_6_gram3_run0Rows.map Grid.ofRows
private theorem box35051_6_gram3_run0_eq : (box35051_6_gram2_left.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a983a398a965)) = box35051_6_gram3_run0 := by decide +kernel

private theorem box35051_6_gram3_run : box35051_6_gram2_left.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a983a398a965) = box35051_6_gram3_run0 :=
  box35051_6_gram3_run0_eq

private def box35051_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram3_run0 0 0 1 9 (58869018247457) false).map Grid.toRows)
private def box35051_6_gram3_left : Option (Grid 11) := box35051_6_gram3_leftRows.map Grid.ofRows
private theorem box35051_6_gram3_left_eq : splitChild? row35051Orientation.signs box35051_6_gram3_run0 0 0 1 9 (58869018247457) false = box35051_6_gram3_left := by decide +kernel

private def box35051_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram3_run0 0 0 1 9 (58869018247457) true).map Grid.toRows)
private def box35051_6_gram3_right : Option (Grid 11) := box35051_6_gram3_rightRows.map Grid.ofRows
private theorem box35051_6_gram3_right_eq : splitChild? row35051Orientation.signs box35051_6_gram3_run0 0 0 1 9 (58869018247457) true = box35051_6_gram3_right := by decide +kernel

private def box35051_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram3_left.bind (run row35051Orientation.signs 8 0x9083809190838091918481939083a263a653849180414031a398a19842a791848193a983a263a653a4538491549143918230a398918484938193a98343918091))).map Grid.toRows)
private def box35051_6_gram4_run0 : Option (Grid 11) := box35051_6_gram4_run0Rows.map Grid.ofRows
private theorem box35051_6_gram4_run0_eq : (box35051_6_gram3_left.bind (run row35051Orientation.signs 8 0x9083809190838091918481939083a263a653849180414031a398a19842a791848193a983a263a653a4538491549143918230a398918484938193a98343918091)) = box35051_6_gram4_run0 := by decide +kernel

private def box35051_6_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram4_run0.bind (run row35051Orientation.signs 8 0x9083809190838091918481939083a263a653849180414031a398a19842a791848193a983a263a653a453849154914391))).map Grid.toRows)
private def box35051_6_gram4_run8 : Option (Grid 11) := box35051_6_gram4_run8Rows.map Grid.ofRows
private theorem box35051_6_gram4_run8_eq : (box35051_6_gram4_run0.bind (run row35051Orientation.signs 8 0x9083809190838091918481939083a263a653849180414031a398a19842a791848193a983a263a653a453849154914391)) = box35051_6_gram4_run8 := by decide +kernel

private def box35051_6_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram4_run8.bind (run row35051Orientation.signs 8 0x9083809190838091918481939083a263a653849180414031a398a19842a79184))).map Grid.toRows)
private def box35051_6_gram4_run16 : Option (Grid 11) := box35051_6_gram4_run16Rows.map Grid.ofRows
private theorem box35051_6_gram4_run16_eq : (box35051_6_gram4_run8.bind (run row35051Orientation.signs 8 0x9083809190838091918481939083a263a653849180414031a398a19842a79184)) = box35051_6_gram4_run16 := by decide +kernel

private def box35051_6_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram4_run16.bind (run row35051Orientation.signs 8 0x9083809190838091918481939083a263))).map Grid.toRows)
private def box35051_6_gram4_run24 : Option (Grid 11) := box35051_6_gram4_run24Rows.map Grid.ofRows
private theorem box35051_6_gram4_run24_eq : (box35051_6_gram4_run16.bind (run row35051Orientation.signs 8 0x9083809190838091918481939083a263)) = box35051_6_gram4_run24 := by decide +kernel

private theorem box35051_6_gram4_run : box35051_6_gram3_left.bind (run row35051Orientation.signs 32 0x9083809190838091918481939083a263a653849180414031a398a19842a791848193a983a263a653a4538491549143918230a398918484938193a98343918091) = box35051_6_gram4_run24 :=
  run_from_eq row35051Orientation.signs 8 24 0x9083809190838091918481939083a263a653849180414031a398a19842a791848193a983a263a653a4538491549143918230a398918484938193a98343918091 box35051_6_gram4_run0_eq (run_from_eq row35051Orientation.signs 8 16 0x9083809190838091918481939083a263a653849180414031a398a19842a791848193a983a263a653a453849154914391 box35051_6_gram4_run8_eq (run_from_eq row35051Orientation.signs 8 8 0x9083809190838091918481939083a263a653849180414031a398a19842a79184 box35051_6_gram4_run16_eq (box35051_6_gram4_run24_eq)))

private def box35051_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram4_run24 0 0 5 9 (-173087044489529) false).map Grid.toRows)
private def box35051_6_gram4_left : Option (Grid 11) := box35051_6_gram4_leftRows.map Grid.ofRows
private theorem box35051_6_gram4_left_eq : splitChild? row35051Orientation.signs box35051_6_gram4_run24 0 0 5 9 (-173087044489529) false = box35051_6_gram4_left := by decide +kernel

private def box35051_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram4_run24 0 0 5 9 (-173087044489529) true).map Grid.toRows)
private def box35051_6_gram4_right : Option (Grid 11) := box35051_6_gram4_rightRows.map Grid.ofRows
private theorem box35051_6_gram4_right_eq : splitChild? row35051Orientation.signs box35051_6_gram4_run24 0 0 5 9 (-173087044489529) true = box35051_6_gram4_right := by decide +kernel

private def box35051_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram4_left.bind (run row35051Orientation.signs 8 0x842042a78254a453a2535240a39842a7a965a45354915091))).map Grid.toRows)
private def box35051_6_gram5_run0 : Option (Grid 11) := box35051_6_gram5_run0Rows.map Grid.ofRows
private theorem box35051_6_gram5_run0_eq : (box35051_6_gram4_left.bind (run row35051Orientation.signs 8 0x842042a78254a453a2535240a39842a7a965a45354915091)) = box35051_6_gram5_run0 := by decide +kernel

private def box35051_6_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram5_run0.bind (run row35051Orientation.signs 4 0x842042a78254a453))).map Grid.toRows)
private def box35051_6_gram5_run8 : Option (Grid 11) := box35051_6_gram5_run8Rows.map Grid.ofRows
private theorem box35051_6_gram5_run8_eq : (box35051_6_gram5_run0.bind (run row35051Orientation.signs 4 0x842042a78254a453)) = box35051_6_gram5_run8 := by decide +kernel

private theorem box35051_6_gram5_run : box35051_6_gram4_left.bind (run row35051Orientation.signs 12 0x842042a78254a453a2535240a39842a7a965a45354915091) = box35051_6_gram5_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x842042a78254a453a2535240a39842a7a965a45354915091 box35051_6_gram5_run0_eq (box35051_6_gram5_run8_eq)

def box35051_6_gram5 : Tree 11 := .close 12 0x842042a78254a453a2535240a39842a7a965a45354915091
private theorem box35051_6_gram5_checked : box35051_6_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box35051_6_gram5_run (by decide +kernel)

private theorem box35051_6_gram6_run : box35051_6_gram4_right.bind (run row35051Orientation.signs 0 0x0) = box35051_6_gram4_right :=
  run_from_zero row35051Orientation.signs 0 box35051_6_gram4_right

private def box35051_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram4_right 0 0 1 9 (44257223280432) false).map Grid.toRows)
private def box35051_6_gram6_left : Option (Grid 11) := box35051_6_gram6_leftRows.map Grid.ofRows
private theorem box35051_6_gram6_left_eq : splitChild? row35051Orientation.signs box35051_6_gram4_right 0 0 1 9 (44257223280432) false = box35051_6_gram6_left := by decide +kernel

private def box35051_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram4_right 0 0 1 9 (44257223280432) true).map Grid.toRows)
private def box35051_6_gram6_right : Option (Grid 11) := box35051_6_gram6_rightRows.map Grid.ofRows
private theorem box35051_6_gram6_right_eq : splitChild? row35051Orientation.signs box35051_6_gram4_right 0 0 1 9 (44257223280432) true = box35051_6_gram6_right := by decide +kernel

private def box35051_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram6_left.bind (run row35051Orientation.signs 8 0xa074a083706276424031a48042806420a09842a7825454914391a091809180414031a4804280a19842a78194609491848254849381938093a083a4536453914354914391a091809140919041))).map Grid.toRows)
private def box35051_6_gram7_run0 : Option (Grid 11) := box35051_6_gram7_run0Rows.map Grid.ofRows
private theorem box35051_6_gram7_run0_eq : (box35051_6_gram6_left.bind (run row35051Orientation.signs 8 0xa074a083706276424031a48042806420a09842a7825454914391a091809180414031a4804280a19842a78194609491848254849381938093a083a4536453914354914391a091809140919041)) = box35051_6_gram7_run0 := by decide +kernel

private def box35051_6_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram7_run0.bind (run row35051Orientation.signs 8 0xa074a083706276424031a48042806420a09842a7825454914391a091809180414031a4804280a19842a78194609491848254849381938093a083a453))).map Grid.toRows)
private def box35051_6_gram7_run8 : Option (Grid 11) := box35051_6_gram7_run8Rows.map Grid.ofRows
private theorem box35051_6_gram7_run8_eq : (box35051_6_gram7_run0.bind (run row35051Orientation.signs 8 0xa074a083706276424031a48042806420a09842a7825454914391a091809180414031a4804280a19842a78194609491848254849381938093a083a453)) = box35051_6_gram7_run8 := by decide +kernel

private def box35051_6_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram7_run8.bind (run row35051Orientation.signs 8 0xa074a083706276424031a48042806420a09842a7825454914391a091809180414031a4804280a19842a78194))).map Grid.toRows)
private def box35051_6_gram7_run16 : Option (Grid 11) := box35051_6_gram7_run16Rows.map Grid.ofRows
private theorem box35051_6_gram7_run16_eq : (box35051_6_gram7_run8.bind (run row35051Orientation.signs 8 0xa074a083706276424031a48042806420a09842a7825454914391a091809180414031a4804280a19842a78194)) = box35051_6_gram7_run16 := by decide +kernel

private def box35051_6_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram7_run16.bind (run row35051Orientation.signs 8 0xa074a083706276424031a48042806420a09842a7825454914391a091))).map Grid.toRows)
private def box35051_6_gram7_run24 : Option (Grid 11) := box35051_6_gram7_run24Rows.map Grid.ofRows
private theorem box35051_6_gram7_run24_eq : (box35051_6_gram7_run16.bind (run row35051Orientation.signs 8 0xa074a083706276424031a48042806420a09842a7825454914391a091)) = box35051_6_gram7_run24 := by decide +kernel

private def box35051_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram7_run24.bind (run row35051Orientation.signs 6 0xa074a083706276424031a480))).map Grid.toRows)
private def box35051_6_gram7_run32 : Option (Grid 11) := box35051_6_gram7_run32Rows.map Grid.ofRows
private theorem box35051_6_gram7_run32_eq : (box35051_6_gram7_run24.bind (run row35051Orientation.signs 6 0xa074a083706276424031a480)) = box35051_6_gram7_run32 := by decide +kernel

private theorem box35051_6_gram7_run : box35051_6_gram6_left.bind (run row35051Orientation.signs 38 0xa074a083706276424031a48042806420a09842a7825454914391a091809180414031a4804280a19842a78194609491848254849381938093a083a4536453914354914391a091809140919041) = box35051_6_gram7_run32 :=
  run_from_eq row35051Orientation.signs 8 30 0xa074a083706276424031a48042806420a09842a7825454914391a091809180414031a4804280a19842a78194609491848254849381938093a083a4536453914354914391a091809140919041 box35051_6_gram7_run0_eq (run_from_eq row35051Orientation.signs 8 22 0xa074a083706276424031a48042806420a09842a7825454914391a091809180414031a4804280a19842a78194609491848254849381938093a083a453 box35051_6_gram7_run8_eq (run_from_eq row35051Orientation.signs 8 14 0xa074a083706276424031a48042806420a09842a7825454914391a091809180414031a4804280a19842a78194 box35051_6_gram7_run16_eq (run_from_eq row35051Orientation.signs 8 6 0xa074a083706276424031a48042806420a09842a7825454914391a091 box35051_6_gram7_run24_eq (box35051_6_gram7_run32_eq))))

def box35051_6_gram7 : Tree 11 := .close 38 0xa074a083706276424031a48042806420a09842a7825454914391a091809180414031a4804280a19842a78194609491848254849381938093a083a4536453914354914391a091809140919041
private theorem box35051_6_gram7_checked : box35051_6_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box35051_6_gram7_run (by decide +kernel)

private def box35051_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram6_right.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7a2632180321060948261428021808695825484918091a05185314031a19842a761958193a45364535491439150919031))).map Grid.toRows)
private def box35051_6_gram8_run0 : Option (Grid 11) := box35051_6_gram8_run0Rows.map Grid.ofRows
private theorem box35051_6_gram8_run0_eq : (box35051_6_gram6_right.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7a2632180321060948261428021808695825484918091a05185314031a19842a761958193a45364535491439150919031)) = box35051_6_gram8_run0 := by decide +kernel

private def box35051_6_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram8_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7a2632180321060948261428021808695825484918091a05185314031a19842a7))).map Grid.toRows)
private def box35051_6_gram8_run8 : Option (Grid 11) := box35051_6_gram8_run8Rows.map Grid.ofRows
private theorem box35051_6_gram8_run8_eq : (box35051_6_gram8_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7a2632180321060948261428021808695825484918091a05185314031a19842a7)) = box35051_6_gram8_run8 := by decide +kernel

private def box35051_6_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram8_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7a2632180321060948261428021808695))).map Grid.toRows)
private def box35051_6_gram8_run16 : Option (Grid 11) := box35051_6_gram8_run16Rows.map Grid.ofRows
private theorem box35051_6_gram8_run16_eq : (box35051_6_gram8_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7a2632180321060948261428021808695)) = box35051_6_gram8_run16 := by decide +kernel

private def box35051_6_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram8_run16.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7))).map Grid.toRows)
private def box35051_6_gram8_run24 : Option (Grid 11) := box35051_6_gram8_run24Rows.map Grid.ofRows
private theorem box35051_6_gram8_run24_eq : (box35051_6_gram8_run16.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7)) = box35051_6_gram8_run24 := by decide +kernel

private def box35051_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram8_run24.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a3868694))).map Grid.toRows)
private def box35051_6_gram8_run32 : Option (Grid 11) := box35051_6_gram8_run32Rows.map Grid.ofRows
private theorem box35051_6_gram8_run32_eq : (box35051_6_gram8_run24.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a3868694)) = box35051_6_gram8_run32 := by decide +kernel

private def box35051_6_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram8_run32.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a47292814281a251502121909280))).map Grid.toRows)
private def box35051_6_gram8_run40 : Option (Grid 11) := box35051_6_gram8_run40Rows.map Grid.ofRows
private theorem box35051_6_gram8_run40_eq : (box35051_6_gram8_run32.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a47292814281a251502121909280)) = box35051_6_gram8_run40 := by decide +kernel

private def box35051_6_gram8_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram8_run40.bind (run row35051Orientation.signs 4 0xa074a054a4537092))).map Grid.toRows)
private def box35051_6_gram8_run48 : Option (Grid 11) := box35051_6_gram8_run48Rows.map Grid.ofRows
private theorem box35051_6_gram8_run48_eq : (box35051_6_gram8_run40.bind (run row35051Orientation.signs 4 0xa074a054a4537092)) = box35051_6_gram8_run48 := by decide +kernel

private theorem box35051_6_gram8_run : box35051_6_gram6_right.bind (run row35051Orientation.signs 52 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7a2632180321060948261428021808695825484918091a05185314031a19842a761958193a45364535491439150919031) = box35051_6_gram8_run48 :=
  run_from_eq row35051Orientation.signs 8 44 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7a2632180321060948261428021808695825484918091a05185314031a19842a761958193a45364535491439150919031 box35051_6_gram8_run0_eq (run_from_eq row35051Orientation.signs 8 36 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7a2632180321060948261428021808695825484918091a05185314031a19842a7 box35051_6_gram8_run8_eq (run_from_eq row35051Orientation.signs 8 28 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7a2632180321060948261428021808695 box35051_6_gram8_run16_eq (run_from_eq row35051Orientation.signs 8 20 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7 box35051_6_gram8_run24_eq (run_from_eq row35051Orientation.signs 8 12 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a3868694 box35051_6_gram8_run32_eq (run_from_eq row35051Orientation.signs 8 4 0xa074a054a4537092a082a47292814281a251502121909280 box35051_6_gram8_run40_eq (box35051_6_gram8_run48_eq))))))

def box35051_6_gram8 : Tree 11 := .close 52 0xa074a054a4537092a082a47292814281a251502121909280974082405240823042a75496a38686943254a2635263706276426420321042a7a2632180321060948261428021808695825484918091a05185314031a19842a761958193a45364535491439150919031
private theorem box35051_6_gram8_checked : box35051_6_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram8_run (by decide +kernel)

def box35051_6_gram6 : Tree 11 := .split 0 0x0 1 9 (44257223280432) box35051_6_gram7 box35051_6_gram8
private theorem box35051_6_gram6_checked : box35051_6_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_6_gram6_run box35051_6_gram6_left_eq box35051_6_gram6_right_eq box35051_6_gram7_checked box35051_6_gram8_checked

def box35051_6_gram4 : Tree 11 := .split 32 0x9083809190838091918481939083a263a653849180414031a398a19842a791848193a983a263a653a4538491549143918230a398918484938193a98343918091 5 9 (-173087044489529) box35051_6_gram5 box35051_6_gram6
private theorem box35051_6_gram4_checked : box35051_6_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram4_run box35051_6_gram4_left_eq box35051_6_gram4_right_eq box35051_6_gram5_checked box35051_6_gram6_checked

private def box35051_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram3_right.bind (run row35051Orientation.signs 8 0x4290928092408240823042a73254a25342538091524042a78193a263a653a4535491439150919031))).map Grid.toRows)
private def box35051_6_gram9_run0 : Option (Grid 11) := box35051_6_gram9_run0Rows.map Grid.ofRows
private theorem box35051_6_gram9_run0_eq : (box35051_6_gram3_right.bind (run row35051Orientation.signs 8 0x4290928092408240823042a73254a25342538091524042a78193a263a653a4535491439150919031)) = box35051_6_gram9_run0 := by decide +kernel

private def box35051_6_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram9_run0.bind (run row35051Orientation.signs 8 0x4290928092408240823042a73254a25342538091524042a7))).map Grid.toRows)
private def box35051_6_gram9_run8 : Option (Grid 11) := box35051_6_gram9_run8Rows.map Grid.ofRows
private theorem box35051_6_gram9_run8_eq : (box35051_6_gram9_run0.bind (run row35051Orientation.signs 8 0x4290928092408240823042a73254a25342538091524042a7)) = box35051_6_gram9_run8 := by decide +kernel

private def box35051_6_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram9_run8.bind (run row35051Orientation.signs 4 0x4290928092408240))).map Grid.toRows)
private def box35051_6_gram9_run16 : Option (Grid 11) := box35051_6_gram9_run16Rows.map Grid.ofRows
private theorem box35051_6_gram9_run16_eq : (box35051_6_gram9_run8.bind (run row35051Orientation.signs 4 0x4290928092408240)) = box35051_6_gram9_run16 := by decide +kernel

private theorem box35051_6_gram9_run : box35051_6_gram3_right.bind (run row35051Orientation.signs 20 0x4290928092408240823042a73254a25342538091524042a78193a263a653a4535491439150919031) = box35051_6_gram9_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x4290928092408240823042a73254a25342538091524042a78193a263a653a4535491439150919031 box35051_6_gram9_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x4290928092408240823042a73254a25342538091524042a7 box35051_6_gram9_run8_eq (box35051_6_gram9_run16_eq))

def box35051_6_gram9 : Tree 11 := .close 20 0x4290928092408240823042a73254a25342538091524042a78193a263a653a4535491439150919031
private theorem box35051_6_gram9_checked : box35051_6_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram9_run (by decide +kernel)

def box35051_6_gram3 : Tree 11 := .split 8 0xa398a983a398a983a398a983a398a965 1 9 (58869018247457) box35051_6_gram4 box35051_6_gram9
private theorem box35051_6_gram3_checked : box35051_6_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram3_run box35051_6_gram3_left_eq box35051_6_gram3_right_eq box35051_6_gram4_checked box35051_6_gram9_checked

private def box35051_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram2_right.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_6_gram10_run0 : Option (Grid 11) := box35051_6_gram10_run0Rows.map Grid.ofRows
private theorem box35051_6_gram10_run0_eq : (box35051_6_gram2_right.bind (run row35051Orientation.signs 1 0x8593)) = box35051_6_gram10_run0 := by decide +kernel

private theorem box35051_6_gram10_run : box35051_6_gram2_right.bind (run row35051Orientation.signs 1 0x8593) = box35051_6_gram10_run0 :=
  box35051_6_gram10_run0_eq

private def box35051_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram10_run0 0 0 1 9 (58869018247457) false).map Grid.toRows)
private def box35051_6_gram10_left : Option (Grid 11) := box35051_6_gram10_leftRows.map Grid.ofRows
private theorem box35051_6_gram10_left_eq : splitChild? row35051Orientation.signs box35051_6_gram10_run0 0 0 1 9 (58869018247457) false = box35051_6_gram10_left := by decide +kernel

private def box35051_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram10_run0 0 0 1 9 (58869018247457) true).map Grid.toRows)
private def box35051_6_gram10_right : Option (Grid 11) := box35051_6_gram10_rightRows.map Grid.ofRows
private theorem box35051_6_gram10_right_eq : splitChild? row35051Orientation.signs box35051_6_gram10_run0 0 0 1 9 (58869018247457) true = box35051_6_gram10_right := by decide +kernel

private def box35051_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram10_left.bind (run row35051Orientation.signs 7 0x9083809150418193918484915491))).map Grid.toRows)
private def box35051_6_gram11_run0 : Option (Grid 11) := box35051_6_gram11_run0Rows.map Grid.ofRows
private theorem box35051_6_gram11_run0_eq : (box35051_6_gram10_left.bind (run row35051Orientation.signs 7 0x9083809150418193918484915491)) = box35051_6_gram11_run0 := by decide +kernel

private theorem box35051_6_gram11_run : box35051_6_gram10_left.bind (run row35051Orientation.signs 7 0x9083809150418193918484915491) = box35051_6_gram11_run0 :=
  box35051_6_gram11_run0_eq

private def box35051_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram11_run0 0 0 5 9 (-124807554683949) false).map Grid.toRows)
private def box35051_6_gram11_left : Option (Grid 11) := box35051_6_gram11_leftRows.map Grid.ofRows
private theorem box35051_6_gram11_left_eq : splitChild? row35051Orientation.signs box35051_6_gram11_run0 0 0 5 9 (-124807554683949) false = box35051_6_gram11_left := by decide +kernel

private def box35051_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram11_run0 0 0 5 9 (-124807554683949) true).map Grid.toRows)
private def box35051_6_gram11_right : Option (Grid 11) := box35051_6_gram11_rightRows.map Grid.ofRows
private theorem box35051_6_gram11_right_eq : splitChild? row35051Orientation.signs box35051_6_gram11_run0 0 0 5 9 (-124807554683949) true = box35051_6_gram11_right := by decide +kernel

private theorem box35051_6_gram12_run : box35051_6_gram11_left.bind (run row35051Orientation.signs 0 0x0) = box35051_6_gram11_left :=
  run_from_zero row35051Orientation.signs 0 box35051_6_gram11_left

private def box35051_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram11_left 0 0 1 9 (44257223280432) false).map Grid.toRows)
private def box35051_6_gram12_left : Option (Grid 11) := box35051_6_gram12_leftRows.map Grid.ofRows
private theorem box35051_6_gram12_left_eq : splitChild? row35051Orientation.signs box35051_6_gram11_left 0 0 1 9 (44257223280432) false = box35051_6_gram12_left := by decide +kernel

private def box35051_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram11_left 0 0 1 9 (44257223280432) true).map Grid.toRows)
private def box35051_6_gram12_right : Option (Grid 11) := box35051_6_gram12_rightRows.map Grid.ofRows
private theorem box35051_6_gram12_right_eq : splitChild? row35051Orientation.signs box35051_6_gram11_left 0 0 1 9 (44257223280432) true = box35051_6_gram12_right := by decide +kernel

private def box35051_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram12_left.bind (run row35051Orientation.signs 8 0x32a6a38632a58695a2745263a65385915391a480425032505410a386a6958695a095a98581948093a0835263914385915491539143918091509140919041))).map Grid.toRows)
private def box35051_6_gram13_run0 : Option (Grid 11) := box35051_6_gram13_run0Rows.map Grid.ofRows
private theorem box35051_6_gram13_run0_eq : (box35051_6_gram12_left.bind (run row35051Orientation.signs 8 0x32a6a38632a58695a2745263a65385915391a480425032505410a386a6958695a095a98581948093a0835263914385915491539143918091509140919041)) = box35051_6_gram13_run0 := by decide +kernel

private def box35051_6_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram13_run0.bind (run row35051Orientation.signs 8 0x32a6a38632a58695a2745263a65385915391a480425032505410a386a6958695a095a98581948093a08352639143))).map Grid.toRows)
private def box35051_6_gram13_run8 : Option (Grid 11) := box35051_6_gram13_run8Rows.map Grid.ofRows
private theorem box35051_6_gram13_run8_eq : (box35051_6_gram13_run0.bind (run row35051Orientation.signs 8 0x32a6a38632a58695a2745263a65385915391a480425032505410a386a6958695a095a98581948093a08352639143)) = box35051_6_gram13_run8 := by decide +kernel

private def box35051_6_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram13_run8.bind (run row35051Orientation.signs 8 0x32a6a38632a58695a2745263a65385915391a480425032505410a386a695))).map Grid.toRows)
private def box35051_6_gram13_run16 : Option (Grid 11) := box35051_6_gram13_run16Rows.map Grid.ofRows
private theorem box35051_6_gram13_run16_eq : (box35051_6_gram13_run8.bind (run row35051Orientation.signs 8 0x32a6a38632a58695a2745263a65385915391a480425032505410a386a695)) = box35051_6_gram13_run16 := by decide +kernel

private def box35051_6_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram13_run16.bind (run row35051Orientation.signs 7 0x32a6a38632a58695a2745263a653))).map Grid.toRows)
private def box35051_6_gram13_run24 : Option (Grid 11) := box35051_6_gram13_run24Rows.map Grid.ofRows
private theorem box35051_6_gram13_run24_eq : (box35051_6_gram13_run16.bind (run row35051Orientation.signs 7 0x32a6a38632a58695a2745263a653)) = box35051_6_gram13_run24 := by decide +kernel

private theorem box35051_6_gram13_run : box35051_6_gram12_left.bind (run row35051Orientation.signs 31 0x32a6a38632a58695a2745263a65385915391a480425032505410a386a6958695a095a98581948093a0835263914385915491539143918091509140919041) = box35051_6_gram13_run24 :=
  run_from_eq row35051Orientation.signs 8 23 0x32a6a38632a58695a2745263a65385915391a480425032505410a386a6958695a095a98581948093a0835263914385915491539143918091509140919041 box35051_6_gram13_run0_eq (run_from_eq row35051Orientation.signs 8 15 0x32a6a38632a58695a2745263a65385915391a480425032505410a386a6958695a095a98581948093a08352639143 box35051_6_gram13_run8_eq (run_from_eq row35051Orientation.signs 8 7 0x32a6a38632a58695a2745263a65385915391a480425032505410a386a695 box35051_6_gram13_run16_eq (box35051_6_gram13_run24_eq)))

def box35051_6_gram13 : Tree 11 := .close 31 0x32a6a38632a58695a2745263a65385915391a480425032505410a386a6958695a095a98581948093a0835263914385915491539143918091509140919041
private theorem box35051_6_gram13_checked : box35051_6_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box35051_6_gram13_run (by decide +kernel)

private def box35051_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram12_right.bind (run row35051Orientation.signs 6 0x809140318230819343919031))).map Grid.toRows)
private def box35051_6_gram14_run0 : Option (Grid 11) := box35051_6_gram14_run0Rows.map Grid.ofRows
private theorem box35051_6_gram14_run0_eq : (box35051_6_gram12_right.bind (run row35051Orientation.signs 6 0x809140318230819343919031)) = box35051_6_gram14_run0 := by decide +kernel

private theorem box35051_6_gram14_run : box35051_6_gram12_right.bind (run row35051Orientation.signs 6 0x809140318230819343919031) = box35051_6_gram14_run0 :=
  box35051_6_gram14_run0_eq

private def box35051_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram14_run0 0 0 5 9 (-136877427135344) false).map Grid.toRows)
private def box35051_6_gram14_left : Option (Grid 11) := box35051_6_gram14_leftRows.map Grid.ofRows
private theorem box35051_6_gram14_left_eq : splitChild? row35051Orientation.signs box35051_6_gram14_run0 0 0 5 9 (-136877427135344) false = box35051_6_gram14_left := by decide +kernel

private def box35051_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram14_run0 0 0 5 9 (-136877427135344) true).map Grid.toRows)
private def box35051_6_gram14_right : Option (Grid 11) := box35051_6_gram14_rightRows.map Grid.ofRows
private theorem box35051_6_gram14_right_eq : splitChild? row35051Orientation.signs box35051_6_gram14_run0 0 0 5 9 (-136877427135344) true = box35051_6_gram14_right := by decide +kernel

private def box35051_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram14_left.bind (run row35051Orientation.signs 8 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a4538261218032105496a386a186826121806420826142806094825442a7a263a653a453a386a653a386a69586956195a985859364535491))).map Grid.toRows)
private def box35051_6_gram15_run0 : Option (Grid 11) := box35051_6_gram15_run0Rows.map Grid.ofRows
private theorem box35051_6_gram15_run0_eq : (box35051_6_gram14_left.bind (run row35051Orientation.signs 8 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a4538261218032105496a386a186826121806420826142806094825442a7a263a653a453a386a653a386a69586956195a985859364535491)) = box35051_6_gram15_run0 := by decide +kernel

private def box35051_6_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram15_run0.bind (run row35051Orientation.signs 8 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a4538261218032105496a386a186826121806420826142806094825442a7a263a653a453a386a653))).map Grid.toRows)
private def box35051_6_gram15_run8 : Option (Grid 11) := box35051_6_gram15_run8Rows.map Grid.ofRows
private theorem box35051_6_gram15_run8_eq : (box35051_6_gram15_run0.bind (run row35051Orientation.signs 8 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a4538261218032105496a386a186826121806420826142806094825442a7a263a653a453a386a653)) = box35051_6_gram15_run8 := by decide +kernel

private def box35051_6_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram15_run8.bind (run row35051Orientation.signs 8 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a4538261218032105496a386a18682612180642082614280))).map Grid.toRows)
private def box35051_6_gram15_run16 : Option (Grid 11) := box35051_6_gram15_run16Rows.map Grid.ofRows
private theorem box35051_6_gram15_run16_eq : (box35051_6_gram15_run8.bind (run row35051Orientation.signs 8 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a4538261218032105496a386a18682612180642082614280)) = box35051_6_gram15_run16 := by decide +kernel

private def box35051_6_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram15_run16.bind (run row35051Orientation.signs 8 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a453826121803210))).map Grid.toRows)
private def box35051_6_gram15_run24 : Option (Grid 11) := box35051_6_gram15_run24Rows.map Grid.ofRows
private theorem box35051_6_gram15_run24_eq : (box35051_6_gram15_run16.bind (run row35051Orientation.signs 8 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a453826121803210)) = box35051_6_gram15_run24 := by decide +kernel

private def box35051_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram15_run24.bind (run row35051Orientation.signs 8 0xa074a054a45370925092a082a47297424281a0519241542121909280))).map Grid.toRows)
private def box35051_6_gram15_run32 : Option (Grid 11) := box35051_6_gram15_run32Rows.map Grid.ofRows
private theorem box35051_6_gram15_run32_eq : (box35051_6_gram15_run24.bind (run row35051Orientation.signs 8 0xa074a054a45370925092a082a47297424281a0519241542121909280)) = box35051_6_gram15_run32 := by decide +kernel

private def box35051_6_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram15_run32.bind (run row35051Orientation.signs 6 0xa074a054a45370925092a082))).map Grid.toRows)
private def box35051_6_gram15_run40 : Option (Grid 11) := box35051_6_gram15_run40Rows.map Grid.ofRows
private theorem box35051_6_gram15_run40_eq : (box35051_6_gram15_run32.bind (run row35051Orientation.signs 6 0xa074a054a45370925092a082)) = box35051_6_gram15_run40 := by decide +kernel

private theorem box35051_6_gram15_run : box35051_6_gram14_left.bind (run row35051Orientation.signs 46 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a4538261218032105496a386a186826121806420826142806094825442a7a263a653a453a386a653a386a69586956195a985859364535491) = box35051_6_gram15_run40 :=
  run_from_eq row35051Orientation.signs 8 38 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a4538261218032105496a386a186826121806420826142806094825442a7a263a653a453a386a653a386a69586956195a985859364535491 box35051_6_gram15_run0_eq (run_from_eq row35051Orientation.signs 8 30 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a4538261218032105496a386a186826121806420826142806094825442a7a263a653a453a386a653 box35051_6_gram15_run8_eq (run_from_eq row35051Orientation.signs 8 22 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a4538261218032105496a386a18682612180642082614280 box35051_6_gram15_run16_eq (run_from_eq row35051Orientation.signs 8 14 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a453826121803210 box35051_6_gram15_run24_eq (run_from_eq row35051Orientation.signs 8 6 0xa074a054a45370925092a082a47297424281a0519241542121909280 box35051_6_gram15_run32_eq (box35051_6_gram15_run40_eq)))))

def box35051_6_gram15 : Tree 11 := .close 46 0xa074a054a45370925092a082a47297424281a0519241542121909280824042a7a263a653a4538261218032105496a386a186826121806420826142806094825442a7a263a653a453a386a653a386a69586956195a985859364535491
private theorem box35051_6_gram15_checked : box35051_6_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box35051_6_gram15_run (by decide +kernel)

private def box35051_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram14_right.bind (run row35051Orientation.signs 8 0xa274a263a653a453549142503250a386a695869563955493859153915091))).map Grid.toRows)
private def box35051_6_gram16_run0 : Option (Grid 11) := box35051_6_gram16_run0Rows.map Grid.ofRows
private theorem box35051_6_gram16_run0_eq : (box35051_6_gram14_right.bind (run row35051Orientation.signs 8 0xa274a263a653a453549142503250a386a695869563955493859153915091)) = box35051_6_gram16_run0 := by decide +kernel

private def box35051_6_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram16_run0.bind (run row35051Orientation.signs 7 0xa274a263a653a453549142503250))).map Grid.toRows)
private def box35051_6_gram16_run8 : Option (Grid 11) := box35051_6_gram16_run8Rows.map Grid.ofRows
private theorem box35051_6_gram16_run8_eq : (box35051_6_gram16_run0.bind (run row35051Orientation.signs 7 0xa274a263a653a453549142503250)) = box35051_6_gram16_run8 := by decide +kernel

private theorem box35051_6_gram16_run : box35051_6_gram14_right.bind (run row35051Orientation.signs 15 0xa274a263a653a453549142503250a386a695869563955493859153915091) = box35051_6_gram16_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0xa274a263a653a453549142503250a386a695869563955493859153915091 box35051_6_gram16_run0_eq (box35051_6_gram16_run8_eq)

def box35051_6_gram16 : Tree 11 := .close 15 0xa274a263a653a453549142503250a386a695869563955493859153915091
private theorem box35051_6_gram16_checked : box35051_6_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram16_run (by decide +kernel)

def box35051_6_gram14 : Tree 11 := .split 6 0x809140318230819343919031 5 9 (-136877427135344) box35051_6_gram15 box35051_6_gram16
private theorem box35051_6_gram14_checked : box35051_6_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box35051_6_gram14_run box35051_6_gram14_left_eq box35051_6_gram14_right_eq box35051_6_gram15_checked box35051_6_gram16_checked

def box35051_6_gram12 : Tree 11 := .split 0 0x0 1 9 (44257223280432) box35051_6_gram13 box35051_6_gram14
private theorem box35051_6_gram12_checked : box35051_6_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram12_run box35051_6_gram12_left_eq box35051_6_gram12_right_eq box35051_6_gram13_checked box35051_6_gram14_checked

private def box35051_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram11_right.bind (run row35051Orientation.signs 8 0x542042a75296a2635041a490549092503250a398a695a985908352638591539180915091))).map Grid.toRows)
private def box35051_6_gram17_run0 : Option (Grid 11) := box35051_6_gram17_run0Rows.map Grid.ofRows
private theorem box35051_6_gram17_run0_eq : (box35051_6_gram11_right.bind (run row35051Orientation.signs 8 0x542042a75296a2635041a490549092503250a398a695a985908352638591539180915091)) = box35051_6_gram17_run0 := by decide +kernel

private def box35051_6_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram17_run0.bind (run row35051Orientation.signs 8 0x542042a75296a2635041a490549092503250a398))).map Grid.toRows)
private def box35051_6_gram17_run8 : Option (Grid 11) := box35051_6_gram17_run8Rows.map Grid.ofRows
private theorem box35051_6_gram17_run8_eq : (box35051_6_gram17_run0.bind (run row35051Orientation.signs 8 0x542042a75296a2635041a490549092503250a398)) = box35051_6_gram17_run8 := by decide +kernel

private def box35051_6_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram17_run8.bind (run row35051Orientation.signs 2 0x542042a7))).map Grid.toRows)
private def box35051_6_gram17_run16 : Option (Grid 11) := box35051_6_gram17_run16Rows.map Grid.ofRows
private theorem box35051_6_gram17_run16_eq : (box35051_6_gram17_run8.bind (run row35051Orientation.signs 2 0x542042a7)) = box35051_6_gram17_run16 := by decide +kernel

private theorem box35051_6_gram17_run : box35051_6_gram11_right.bind (run row35051Orientation.signs 18 0x542042a75296a2635041a490549092503250a398a695a985908352638591539180915091) = box35051_6_gram17_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x542042a75296a2635041a490549092503250a398a695a985908352638591539180915091 box35051_6_gram17_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x542042a75296a2635041a490549092503250a398 box35051_6_gram17_run8_eq (box35051_6_gram17_run16_eq))

def box35051_6_gram17 : Tree 11 := .close 18 0x542042a75296a2635041a490549092503250a398a695a985908352638591539180915091
private theorem box35051_6_gram17_checked : box35051_6_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram17_run (by decide +kernel)

def box35051_6_gram11 : Tree 11 := .split 7 0x9083809150418193918484915491 5 9 (-124807554683949) box35051_6_gram12 box35051_6_gram17
private theorem box35051_6_gram11_checked : box35051_6_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram11_run box35051_6_gram11_left_eq box35051_6_gram11_right_eq box35051_6_gram12_checked box35051_6_gram17_checked

private def box35051_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram10_right.bind (run row35051Orientation.signs 1 0x8193))).map Grid.toRows)
private def box35051_6_gram18_run0 : Option (Grid 11) := box35051_6_gram18_run0Rows.map Grid.ofRows
private theorem box35051_6_gram18_run0_eq : (box35051_6_gram10_right.bind (run row35051Orientation.signs 1 0x8193)) = box35051_6_gram18_run0 := by decide +kernel

private theorem box35051_6_gram18_run : box35051_6_gram10_right.bind (run row35051Orientation.signs 1 0x8193) = box35051_6_gram18_run0 :=
  box35051_6_gram18_run0_eq

private def box35051_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram18_run0 0 0 5 9 (-124807554683949) false).map Grid.toRows)
private def box35051_6_gram18_left : Option (Grid 11) := box35051_6_gram18_leftRows.map Grid.ofRows
private theorem box35051_6_gram18_left_eq : splitChild? row35051Orientation.signs box35051_6_gram18_run0 0 0 5 9 (-124807554683949) false = box35051_6_gram18_left := by decide +kernel

private def box35051_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram18_run0 0 0 5 9 (-124807554683949) true).map Grid.toRows)
private def box35051_6_gram18_right : Option (Grid 11) := box35051_6_gram18_rightRows.map Grid.ofRows
private theorem box35051_6_gram18_right_eq : splitChild? row35051Orientation.signs box35051_6_gram18_run0 0 0 5 9 (-124807554683949) true = box35051_6_gram18_right := by decide +kernel

private def box35051_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram18_left.bind (run row35051Orientation.signs 3 0xa69586958593))).map Grid.toRows)
private def box35051_6_gram19_run0 : Option (Grid 11) := box35051_6_gram19_run0Rows.map Grid.ofRows
private theorem box35051_6_gram19_run0_eq : (box35051_6_gram18_left.bind (run row35051Orientation.signs 3 0xa69586958593)) = box35051_6_gram19_run0 := by decide +kernel

private theorem box35051_6_gram19_run : box35051_6_gram18_left.bind (run row35051Orientation.signs 3 0xa69586958593) = box35051_6_gram19_run0 :=
  box35051_6_gram19_run0_eq

private def box35051_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram19_run0 0 0 1 9 (74533855092765) false).map Grid.toRows)
private def box35051_6_gram19_left : Option (Grid 11) := box35051_6_gram19_leftRows.map Grid.ofRows
private theorem box35051_6_gram19_left_eq : splitChild? row35051Orientation.signs box35051_6_gram19_run0 0 0 1 9 (74533855092765) false = box35051_6_gram19_left := by decide +kernel

private def box35051_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram19_run0 0 0 1 9 (74533855092765) true).map Grid.toRows)
private def box35051_6_gram19_right : Option (Grid 11) := box35051_6_gram19_rightRows.map Grid.ofRows
private theorem box35051_6_gram19_right_eq : splitChild? row35051Orientation.signs box35051_6_gram19_run0 0 0 1 9 (74533855092765) true = box35051_6_gram19_right := by decide +kernel

private def box35051_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram19_left.bind (run row35051Orientation.signs 8 0x80914031823081935491439180919031))).map Grid.toRows)
private def box35051_6_gram20_run0 : Option (Grid 11) := box35051_6_gram20_run0Rows.map Grid.ofRows
private theorem box35051_6_gram20_run0_eq : (box35051_6_gram19_left.bind (run row35051Orientation.signs 8 0x80914031823081935491439180919031)) = box35051_6_gram20_run0 := by decide +kernel

private theorem box35051_6_gram20_run : box35051_6_gram19_left.bind (run row35051Orientation.signs 8 0x80914031823081935491439180919031) = box35051_6_gram20_run0 :=
  box35051_6_gram20_run0_eq

private def box35051_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram20_run0 0 0 5 9 (-136877427135344) false).map Grid.toRows)
private def box35051_6_gram20_left : Option (Grid 11) := box35051_6_gram20_leftRows.map Grid.ofRows
private theorem box35051_6_gram20_left_eq : splitChild? row35051Orientation.signs box35051_6_gram20_run0 0 0 5 9 (-136877427135344) false = box35051_6_gram20_left := by decide +kernel

private def box35051_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram20_run0 0 0 5 9 (-136877427135344) true).map Grid.toRows)
private def box35051_6_gram20_right : Option (Grid 11) := box35051_6_gram20_rightRows.map Grid.ofRows
private theorem box35051_6_gram20_right_eq : splitChild? row35051Orientation.signs box35051_6_gram20_run0 0 0 5 9 (-136877427135344) true = box35051_6_gram20_right := by decide +kernel

private def box35051_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram20_left.bind (run row35051Orientation.signs 8 0xa074a4537092a0829742a0519241429021909280824042a7a386a186a263a653a45382612160a386a69586956195a98560948593645354915091))).map Grid.toRows)
private def box35051_6_gram21_run0 : Option (Grid 11) := box35051_6_gram21_run0Rows.map Grid.ofRows
private theorem box35051_6_gram21_run0_eq : (box35051_6_gram20_left.bind (run row35051Orientation.signs 8 0xa074a4537092a0829742a0519241429021909280824042a7a386a186a263a653a45382612160a386a69586956195a98560948593645354915091)) = box35051_6_gram21_run0 := by decide +kernel

private def box35051_6_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram21_run0.bind (run row35051Orientation.signs 8 0xa074a4537092a0829742a0519241429021909280824042a7a386a186a263a653a45382612160a386a695))).map Grid.toRows)
private def box35051_6_gram21_run8 : Option (Grid 11) := box35051_6_gram21_run8Rows.map Grid.ofRows
private theorem box35051_6_gram21_run8_eq : (box35051_6_gram21_run0.bind (run row35051Orientation.signs 8 0xa074a4537092a0829742a0519241429021909280824042a7a386a186a263a653a45382612160a386a695)) = box35051_6_gram21_run8 := by decide +kernel

private def box35051_6_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram21_run8.bind (run row35051Orientation.signs 8 0xa074a4537092a0829742a0519241429021909280824042a7a386))).map Grid.toRows)
private def box35051_6_gram21_run16 : Option (Grid 11) := box35051_6_gram21_run16Rows.map Grid.ofRows
private theorem box35051_6_gram21_run16_eq : (box35051_6_gram21_run8.bind (run row35051Orientation.signs 8 0xa074a4537092a0829742a0519241429021909280824042a7a386)) = box35051_6_gram21_run16 := by decide +kernel

private def box35051_6_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram21_run16.bind (run row35051Orientation.signs 5 0xa074a4537092a0829742))).map Grid.toRows)
private def box35051_6_gram21_run24 : Option (Grid 11) := box35051_6_gram21_run24Rows.map Grid.ofRows
private theorem box35051_6_gram21_run24_eq : (box35051_6_gram21_run16.bind (run row35051Orientation.signs 5 0xa074a4537092a0829742)) = box35051_6_gram21_run24 := by decide +kernel

private theorem box35051_6_gram21_run : box35051_6_gram20_left.bind (run row35051Orientation.signs 29 0xa074a4537092a0829742a0519241429021909280824042a7a386a186a263a653a45382612160a386a69586956195a98560948593645354915091) = box35051_6_gram21_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0xa074a4537092a0829742a0519241429021909280824042a7a386a186a263a653a45382612160a386a69586956195a98560948593645354915091 box35051_6_gram21_run0_eq (run_from_eq row35051Orientation.signs 8 13 0xa074a4537092a0829742a0519241429021909280824042a7a386a186a263a653a45382612160a386a695 box35051_6_gram21_run8_eq (run_from_eq row35051Orientation.signs 8 5 0xa074a4537092a0829742a0519241429021909280824042a7a386 box35051_6_gram21_run16_eq (box35051_6_gram21_run24_eq)))

def box35051_6_gram21 : Tree 11 := .close 29 0xa074a4537092a0829742a0519241429021909280824042a7a386a186a263a653a45382612160a386a69586956195a98560948593645354915091
private theorem box35051_6_gram21_checked : box35051_6_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box35051_6_gram21_run (by decide +kernel)

private def box35051_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram20_right.bind (run row35051Orientation.signs 8 0x3240321042a7a486a263324186214290219092808240321082612160612042a76094a263a653a453642042a7a3866094a263a653a4536481a386a69586956195a9858593))).map Grid.toRows)
private def box35051_6_gram22_run0 : Option (Grid 11) := box35051_6_gram22_run0Rows.map Grid.ofRows
private theorem box35051_6_gram22_run0_eq : (box35051_6_gram20_right.bind (run row35051Orientation.signs 8 0x3240321042a7a486a263324186214290219092808240321082612160612042a76094a263a653a453642042a7a3866094a263a653a4536481a386a69586956195a9858593)) = box35051_6_gram22_run0 := by decide +kernel

private def box35051_6_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram22_run0.bind (run row35051Orientation.signs 8 0x3240321042a7a486a263324186214290219092808240321082612160612042a76094a263a653a453642042a7a3866094a263a653))).map Grid.toRows)
private def box35051_6_gram22_run8 : Option (Grid 11) := box35051_6_gram22_run8Rows.map Grid.ofRows
private theorem box35051_6_gram22_run8_eq : (box35051_6_gram22_run0.bind (run row35051Orientation.signs 8 0x3240321042a7a486a263324186214290219092808240321082612160612042a76094a263a653a453642042a7a3866094a263a653)) = box35051_6_gram22_run8 := by decide +kernel

private def box35051_6_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram22_run8.bind (run row35051Orientation.signs 8 0x3240321042a7a486a263324186214290219092808240321082612160612042a76094a263))).map Grid.toRows)
private def box35051_6_gram22_run16 : Option (Grid 11) := box35051_6_gram22_run16Rows.map Grid.ofRows
private theorem box35051_6_gram22_run16_eq : (box35051_6_gram22_run8.bind (run row35051Orientation.signs 8 0x3240321042a7a486a263324186214290219092808240321082612160612042a76094a263)) = box35051_6_gram22_run16 := by decide +kernel

private def box35051_6_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram22_run16.bind (run row35051Orientation.signs 8 0x3240321042a7a486a26332418621429021909280))).map Grid.toRows)
private def box35051_6_gram22_run24 : Option (Grid 11) := box35051_6_gram22_run24Rows.map Grid.ofRows
private theorem box35051_6_gram22_run24_eq : (box35051_6_gram22_run16.bind (run row35051Orientation.signs 8 0x3240321042a7a486a26332418621429021909280)) = box35051_6_gram22_run24 := by decide +kernel

private def box35051_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram22_run24.bind (run row35051Orientation.signs 2 0x32403210))).map Grid.toRows)
private def box35051_6_gram22_run32 : Option (Grid 11) := box35051_6_gram22_run32Rows.map Grid.ofRows
private theorem box35051_6_gram22_run32_eq : (box35051_6_gram22_run24.bind (run row35051Orientation.signs 2 0x32403210)) = box35051_6_gram22_run32 := by decide +kernel

private theorem box35051_6_gram22_run : box35051_6_gram20_right.bind (run row35051Orientation.signs 34 0x3240321042a7a486a263324186214290219092808240321082612160612042a76094a263a653a453642042a7a3866094a263a653a4536481a386a69586956195a9858593) = box35051_6_gram22_run32 :=
  run_from_eq row35051Orientation.signs 8 26 0x3240321042a7a486a263324186214290219092808240321082612160612042a76094a263a653a453642042a7a3866094a263a653a4536481a386a69586956195a9858593 box35051_6_gram22_run0_eq (run_from_eq row35051Orientation.signs 8 18 0x3240321042a7a486a263324186214290219092808240321082612160612042a76094a263a653a453642042a7a3866094a263a653 box35051_6_gram22_run8_eq (run_from_eq row35051Orientation.signs 8 10 0x3240321042a7a486a263324186214290219092808240321082612160612042a76094a263 box35051_6_gram22_run16_eq (run_from_eq row35051Orientation.signs 8 2 0x3240321042a7a486a26332418621429021909280 box35051_6_gram22_run24_eq (box35051_6_gram22_run32_eq))))

def box35051_6_gram22 : Tree 11 := .close 34 0x3240321042a7a486a263324186214290219092808240321082612160612042a76094a263a653a453642042a7a3866094a263a653a4536481a386a69586956195a9858593
private theorem box35051_6_gram22_checked : box35051_6_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram22_run (by decide +kernel)

def box35051_6_gram20 : Tree 11 := .split 8 0x80914031823081935491439180919031 5 9 (-136877427135344) box35051_6_gram21 box35051_6_gram22
private theorem box35051_6_gram20_checked : box35051_6_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram20_run box35051_6_gram20_left_eq box35051_6_gram20_right_eq box35051_6_gram21_checked box35051_6_gram22_checked

private def box35051_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram19_right.bind (run row35051Orientation.signs 8 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a051216097406120a386a186a6956094a983706286918091a38140318230a1866195609484938193645354914391809150919031))).map Grid.toRows)
private def box35051_6_gram23_run0 : Option (Grid 11) := box35051_6_gram23_run0Rows.map Grid.ofRows
private theorem box35051_6_gram23_run0_eq : (box35051_6_gram19_right.bind (run row35051Orientation.signs 8 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a051216097406120a386a186a6956094a983706286918091a38140318230a1866195609484938193645354914391809150919031)) = box35051_6_gram23_run0 := by decide +kernel

private def box35051_6_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram23_run0.bind (run row35051Orientation.signs 8 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a051216097406120a386a186a6956094a983706286918091a38140318230a18661956094))).map Grid.toRows)
private def box35051_6_gram23_run8 : Option (Grid 11) := box35051_6_gram23_run8Rows.map Grid.ofRows
private theorem box35051_6_gram23_run8_eq : (box35051_6_gram23_run0.bind (run row35051Orientation.signs 8 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a051216097406120a386a186a6956094a983706286918091a38140318230a18661956094)) = box35051_6_gram23_run8 := by decide +kernel

private def box35051_6_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram23_run8.bind (run row35051Orientation.signs 8 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a051216097406120a386a186a6956094a9837062))).map Grid.toRows)
private def box35051_6_gram23_run16 : Option (Grid 11) := box35051_6_gram23_run16Rows.map Grid.ofRows
private theorem box35051_6_gram23_run16_eq : (box35051_6_gram23_run8.bind (run row35051Orientation.signs 8 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a051216097406120a386a186a6956094a9837062)) = box35051_6_gram23_run16 := by decide +kernel

private def box35051_6_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram23_run16.bind (run row35051Orientation.signs 8 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a0512160))).map Grid.toRows)
private def box35051_6_gram23_run24 : Option (Grid 11) := box35051_6_gram23_run24Rows.map Grid.ofRows
private theorem box35051_6_gram23_run24_eq : (box35051_6_gram23_run16.bind (run row35051Orientation.signs 8 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a0512160)) = box35051_6_gram23_run24 := by decide +kernel

private def box35051_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram23_run24.bind (run row35051Orientation.signs 8 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653))).map Grid.toRows)
private def box35051_6_gram23_run32 : Option (Grid 11) := box35051_6_gram23_run32Rows.map Grid.ofRows
private theorem box35051_6_gram23_run32_eq : (box35051_6_gram23_run24.bind (run row35051Orientation.signs 8 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653)) = box35051_6_gram23_run32 := by decide +kernel

private def box35051_6_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram23_run32.bind (run row35051Orientation.signs 7 0x40a5a0747092a082a47292819231))).map Grid.toRows)
private def box35051_6_gram23_run40 : Option (Grid 11) := box35051_6_gram23_run40Rows.map Grid.ofRows
private theorem box35051_6_gram23_run40_eq : (box35051_6_gram23_run32.bind (run row35051Orientation.signs 7 0x40a5a0747092a082a47292819231)) = box35051_6_gram23_run40 := by decide +kernel

private theorem box35051_6_gram23_run : box35051_6_gram19_right.bind (run row35051Orientation.signs 47 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a051216097406120a386a186a6956094a983706286918091a38140318230a1866195609484938193645354914391809150919031) = box35051_6_gram23_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a051216097406120a386a186a6956094a983706286918091a38140318230a1866195609484938193645354914391809150919031 box35051_6_gram23_run0_eq (run_from_eq row35051Orientation.signs 8 31 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a051216097406120a386a186a6956094a983706286918091a38140318230a18661956094 box35051_6_gram23_run8_eq (run_from_eq row35051Orientation.signs 8 23 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a051216097406120a386a186a6956094a9837062 box35051_6_gram23_run16_eq (run_from_eq row35051Orientation.signs 8 15 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a0512160 box35051_6_gram23_run24_eq (run_from_eq row35051Orientation.signs 8 7 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653 box35051_6_gram23_run32_eq (box35051_6_gram23_run40_eq)))))

def box35051_6_gram23 : Tree 11 := .close 47 0x40a5a0747092a082a472928192314231219092808240321042a7a263a653a48021803210a386a6538261a051216097406120a386a186a6956094a983706286918091a38140318230a1866195609484938193645354914391809150919031
private theorem box35051_6_gram23_checked : box35051_6_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram23_run (by decide +kernel)

def box35051_6_gram19 : Tree 11 := .split 3 0xa69586958593 1 9 (74533855092765) box35051_6_gram20 box35051_6_gram23
private theorem box35051_6_gram19_checked : box35051_6_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram19_run box35051_6_gram19_left_eq box35051_6_gram19_right_eq box35051_6_gram20_checked box35051_6_gram23_checked

private theorem box35051_6_gram24_run : box35051_6_gram18_right.bind (run row35051Orientation.signs 0 0x0) = box35051_6_gram18_right :=
  run_from_zero row35051Orientation.signs 0 box35051_6_gram18_right

private def box35051_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram18_right 0 0 1 9 (74533855092765) false).map Grid.toRows)
private def box35051_6_gram24_left : Option (Grid 11) := box35051_6_gram24_leftRows.map Grid.ofRows
private theorem box35051_6_gram24_left_eq : splitChild? row35051Orientation.signs box35051_6_gram18_right 0 0 1 9 (74533855092765) false = box35051_6_gram24_left := by decide +kernel

private def box35051_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram18_right 0 0 1 9 (74533855092765) true).map Grid.toRows)
private def box35051_6_gram24_right : Option (Grid 11) := box35051_6_gram24_rightRows.map Grid.ofRows
private theorem box35051_6_gram24_right_eq : splitChild? row35051Orientation.signs box35051_6_gram18_right 0 0 1 9 (74533855092765) true = box35051_6_gram24_right := by decide +kernel

private def box35051_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram24_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a48092504250a095a985a083859154918091509140919031))).map Grid.toRows)
private def box35051_6_gram25_run0 : Option (Grid 11) := box35051_6_gram25_run0Rows.map Grid.ofRows
private theorem box35051_6_gram25_run0_eq : (box35051_6_gram24_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a48092504250a095a985a083859154918091509140919031)) = box35051_6_gram25_run0 := by decide +kernel

private def box35051_6_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram25_run0.bind (run row35051Orientation.signs 7 0x42a7a296a695a48092504250a095))).map Grid.toRows)
private def box35051_6_gram25_run8 : Option (Grid 11) := box35051_6_gram25_run8Rows.map Grid.ofRows
private theorem box35051_6_gram25_run8_eq : (box35051_6_gram25_run0.bind (run row35051Orientation.signs 7 0x42a7a296a695a48092504250a095)) = box35051_6_gram25_run8 := by decide +kernel

private theorem box35051_6_gram25_run : box35051_6_gram24_left.bind (run row35051Orientation.signs 15 0x42a7a296a695a48092504250a095a985a083859154918091509140919031) = box35051_6_gram25_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x42a7a296a695a48092504250a095a985a083859154918091509140919031 box35051_6_gram25_run0_eq (box35051_6_gram25_run8_eq)

def box35051_6_gram25 : Tree 11 := .close 15 0x42a7a296a695a48092504250a095a985a083859154918091509140919031
private theorem box35051_6_gram25_checked : box35051_6_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box35051_6_gram25_run (by decide +kernel)

private def box35051_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram24_right.bind (run row35051Orientation.signs 8 0x8490809140318193a083439180919031))).map Grid.toRows)
private def box35051_6_gram26_run0 : Option (Grid 11) := box35051_6_gram26_run0Rows.map Grid.ofRows
private theorem box35051_6_gram26_run0_eq : (box35051_6_gram24_right.bind (run row35051Orientation.signs 8 0x8490809140318193a083439180919031)) = box35051_6_gram26_run0 := by decide +kernel

private theorem box35051_6_gram26_run : box35051_6_gram24_right.bind (run row35051Orientation.signs 8 0x8490809140318193a083439180919031) = box35051_6_gram26_run0 :=
  box35051_6_gram26_run0_eq

private def box35051_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram26_run0 0 0 5 9 (-112737682232554) false).map Grid.toRows)
private def box35051_6_gram26_left : Option (Grid 11) := box35051_6_gram26_leftRows.map Grid.ofRows
private theorem box35051_6_gram26_left_eq : splitChild? row35051Orientation.signs box35051_6_gram26_run0 0 0 5 9 (-112737682232554) false = box35051_6_gram26_left := by decide +kernel

private def box35051_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram26_run0 0 0 5 9 (-112737682232554) true).map Grid.toRows)
private def box35051_6_gram26_right : Option (Grid 11) := box35051_6_gram26_rightRows.map Grid.ofRows
private theorem box35051_6_gram26_right_eq : splitChild? row35051Orientation.signs box35051_6_gram26_run0 0 0 5 9 (-112737682232554) true = box35051_6_gram26_right := by decide +kernel

private def box35051_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram26_left.bind (run row35051Orientation.signs 8 0x43212160324061402140642042a76094a263425361536481a490a386a695869563956195a095a98585935263549153915091))).map Grid.toRows)
private def box35051_6_gram27_run0 : Option (Grid 11) := box35051_6_gram27_run0Rows.map Grid.ofRows
private theorem box35051_6_gram27_run0_eq : (box35051_6_gram26_left.bind (run row35051Orientation.signs 8 0x43212160324061402140642042a76094a263425361536481a490a386a695869563956195a095a98585935263549153915091)) = box35051_6_gram27_run0 := by decide +kernel

private def box35051_6_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram27_run0.bind (run row35051Orientation.signs 8 0x43212160324061402140642042a76094a263425361536481a490a386a69586956395))).map Grid.toRows)
private def box35051_6_gram27_run8 : Option (Grid 11) := box35051_6_gram27_run8Rows.map Grid.ofRows
private theorem box35051_6_gram27_run8_eq : (box35051_6_gram27_run0.bind (run row35051Orientation.signs 8 0x43212160324061402140642042a76094a263425361536481a490a386a69586956395)) = box35051_6_gram27_run8 := by decide +kernel

private def box35051_6_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram27_run8.bind (run row35051Orientation.signs 8 0x43212160324061402140642042a76094a263))).map Grid.toRows)
private def box35051_6_gram27_run16 : Option (Grid 11) := box35051_6_gram27_run16Rows.map Grid.ofRows
private theorem box35051_6_gram27_run16_eq : (box35051_6_gram27_run8.bind (run row35051Orientation.signs 8 0x43212160324061402140642042a76094a263)) = box35051_6_gram27_run16 := by decide +kernel

private def box35051_6_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram27_run16.bind (run row35051Orientation.signs 1 0x4321))).map Grid.toRows)
private def box35051_6_gram27_run24 : Option (Grid 11) := box35051_6_gram27_run24Rows.map Grid.ofRows
private theorem box35051_6_gram27_run24_eq : (box35051_6_gram27_run16.bind (run row35051Orientation.signs 1 0x4321)) = box35051_6_gram27_run24 := by decide +kernel

private theorem box35051_6_gram27_run : box35051_6_gram26_left.bind (run row35051Orientation.signs 25 0x43212160324061402140642042a76094a263425361536481a490a386a695869563956195a095a98585935263549153915091) = box35051_6_gram27_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x43212160324061402140642042a76094a263425361536481a490a386a695869563956195a095a98585935263549153915091 box35051_6_gram27_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x43212160324061402140642042a76094a263425361536481a490a386a69586956395 box35051_6_gram27_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x43212160324061402140642042a76094a263 box35051_6_gram27_run16_eq (box35051_6_gram27_run24_eq)))

def box35051_6_gram27 : Tree 11 := .close 25 0x43212160324061402140642042a76094a263425361536481a490a386a695869563956195a095a98585935263549153915091
private theorem box35051_6_gram27_checked : box35051_6_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box35051_6_gram27_run (by decide +kernel)

private def box35051_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram26_right.bind (run row35051Orientation.signs 8 0x524042a7a295a985a4855263859154915391509185415490))).map Grid.toRows)
private def box35051_6_gram28_run0 : Option (Grid 11) := box35051_6_gram28_run0Rows.map Grid.ofRows
private theorem box35051_6_gram28_run0_eq : (box35051_6_gram26_right.bind (run row35051Orientation.signs 8 0x524042a7a295a985a4855263859154915391509185415490)) = box35051_6_gram28_run0 := by decide +kernel

private def box35051_6_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram28_run0.bind (run row35051Orientation.signs 4 0x524042a7a295a985))).map Grid.toRows)
private def box35051_6_gram28_run8 : Option (Grid 11) := box35051_6_gram28_run8Rows.map Grid.ofRows
private theorem box35051_6_gram28_run8_eq : (box35051_6_gram28_run0.bind (run row35051Orientation.signs 4 0x524042a7a295a985)) = box35051_6_gram28_run8 := by decide +kernel

private theorem box35051_6_gram28_run : box35051_6_gram26_right.bind (run row35051Orientation.signs 12 0x524042a7a295a985a4855263859154915391509185415490) = box35051_6_gram28_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x524042a7a295a985a4855263859154915391509185415490 box35051_6_gram28_run0_eq (box35051_6_gram28_run8_eq)

def box35051_6_gram28 : Tree 11 := .close 12 0x524042a7a295a985a4855263859154915391509185415490
private theorem box35051_6_gram28_checked : box35051_6_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram28_run (by decide +kernel)

def box35051_6_gram26 : Tree 11 := .split 8 0x8490809140318193a083439180919031 5 9 (-112737682232554) box35051_6_gram27 box35051_6_gram28
private theorem box35051_6_gram26_checked : box35051_6_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box35051_6_gram26_run box35051_6_gram26_left_eq box35051_6_gram26_right_eq box35051_6_gram27_checked box35051_6_gram28_checked

def box35051_6_gram24 : Tree 11 := .split 0 0x0 1 9 (74533855092765) box35051_6_gram25 box35051_6_gram26
private theorem box35051_6_gram24_checked : box35051_6_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box35051_6_gram24_run box35051_6_gram24_left_eq box35051_6_gram24_right_eq box35051_6_gram25_checked box35051_6_gram26_checked

def box35051_6_gram18 : Tree 11 := .split 1 0x8193 5 9 (-124807554683949) box35051_6_gram19 box35051_6_gram24
private theorem box35051_6_gram18_checked : box35051_6_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box35051_6_gram18_run box35051_6_gram18_left_eq box35051_6_gram18_right_eq box35051_6_gram19_checked box35051_6_gram24_checked

def box35051_6_gram10 : Tree 11 := .split 1 0x8593 1 9 (58869018247457) box35051_6_gram11 box35051_6_gram18
private theorem box35051_6_gram10_checked : box35051_6_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_6_gram10_run box35051_6_gram10_left_eq box35051_6_gram10_right_eq box35051_6_gram11_checked box35051_6_gram18_checked

def box35051_6_gram2 : Tree 11 := .split 2 0x85318193 5 9 (-148947299586739) box35051_6_gram3 box35051_6_gram10
private theorem box35051_6_gram2_checked : box35051_6_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram2_run box35051_6_gram2_left_eq box35051_6_gram2_right_eq box35051_6_gram3_checked box35051_6_gram10_checked

private def box35051_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram1_right.bind (run row35051Orientation.signs 1 0x7194))).map Grid.toRows)
private def box35051_6_gram29_run0 : Option (Grid 11) := box35051_6_gram29_run0Rows.map Grid.ofRows
private theorem box35051_6_gram29_run0_eq : (box35051_6_gram1_right.bind (run row35051Orientation.signs 1 0x7194)) = box35051_6_gram29_run0 := by decide +kernel

private theorem box35051_6_gram29_run : box35051_6_gram1_right.bind (run row35051Orientation.signs 1 0x7194) = box35051_6_gram29_run0 :=
  box35051_6_gram29_run0_eq

private def box35051_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram29_run0 0 0 5 9 (-134932098930847) false).map Grid.toRows)
private def box35051_6_gram29_left : Option (Grid 11) := box35051_6_gram29_leftRows.map Grid.ofRows
private theorem box35051_6_gram29_left_eq : splitChild? row35051Orientation.signs box35051_6_gram29_run0 0 0 5 9 (-134932098930847) false = box35051_6_gram29_left := by decide +kernel

private def box35051_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram29_run0 0 0 5 9 (-134932098930847) true).map Grid.toRows)
private def box35051_6_gram29_right : Option (Grid 11) := box35051_6_gram29_rightRows.map Grid.ofRows
private theorem box35051_6_gram29_right_eq : splitChild? row35051Orientation.signs box35051_6_gram29_run0 0 0 5 9 (-134932098930847) true = box35051_6_gram29_right := by decide +kernel

private def box35051_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram29_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_6_gram30_run0 : Option (Grid 11) := box35051_6_gram30_run0Rows.map Grid.ofRows
private theorem box35051_6_gram30_run0_eq : (box35051_6_gram29_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_6_gram30_run0 := by decide +kernel

private theorem box35051_6_gram30_run : box35051_6_gram29_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_6_gram30_run0 :=
  box35051_6_gram30_run0_eq

def box35051_6_gram30 : Tree 11 := .close 1 0x9051
private theorem box35051_6_gram30_checked : box35051_6_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box35051_6_gram30_run (by decide +kernel)

private def box35051_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram29_right.bind (run row35051Orientation.signs 6 0xa398a69586956195a9858593))).map Grid.toRows)
private def box35051_6_gram31_run0 : Option (Grid 11) := box35051_6_gram31_run0Rows.map Grid.ofRows
private theorem box35051_6_gram31_run0_eq : (box35051_6_gram29_right.bind (run row35051Orientation.signs 6 0xa398a69586956195a9858593)) = box35051_6_gram31_run0 := by decide +kernel

private theorem box35051_6_gram31_run : box35051_6_gram29_right.bind (run row35051Orientation.signs 6 0xa398a69586956195a9858593) = box35051_6_gram31_run0 :=
  box35051_6_gram31_run0_eq

private def box35051_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram31_run0 0 0 1 9 (121528365628691) false).map Grid.toRows)
private def box35051_6_gram31_left : Option (Grid 11) := box35051_6_gram31_leftRows.map Grid.ofRows
private theorem box35051_6_gram31_left_eq : splitChild? row35051Orientation.signs box35051_6_gram31_run0 0 0 1 9 (121528365628691) false = box35051_6_gram31_left := by decide +kernel

private def box35051_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram31_run0 0 0 1 9 (121528365628691) true).map Grid.toRows)
private def box35051_6_gram31_right : Option (Grid 11) := box35051_6_gram31_rightRows.map Grid.ofRows
private theorem box35051_6_gram31_right_eq : splitChild? row35051Orientation.signs box35051_6_gram31_run0 0 0 1 9 (121528365628691) true = box35051_6_gram31_right := by decide +kernel

private def box35051_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram31_left.bind (run row35051Orientation.signs 8 0xa05154314031a186819342535491439150919031))).map Grid.toRows)
private def box35051_6_gram32_run0 : Option (Grid 11) := box35051_6_gram32_run0Rows.map Grid.ofRows
private theorem box35051_6_gram32_run0_eq : (box35051_6_gram31_left.bind (run row35051Orientation.signs 8 0xa05154314031a186819342535491439150919031)) = box35051_6_gram32_run0 := by decide +kernel

private def box35051_6_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram32_run0.bind (run row35051Orientation.signs 2 0xa0515431))).map Grid.toRows)
private def box35051_6_gram32_run8 : Option (Grid 11) := box35051_6_gram32_run8Rows.map Grid.ofRows
private theorem box35051_6_gram32_run8_eq : (box35051_6_gram32_run0.bind (run row35051Orientation.signs 2 0xa0515431)) = box35051_6_gram32_run8 := by decide +kernel

private theorem box35051_6_gram32_run : box35051_6_gram31_left.bind (run row35051Orientation.signs 10 0xa05154314031a186819342535491439150919031) = box35051_6_gram32_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0xa05154314031a186819342535491439150919031 box35051_6_gram32_run0_eq (box35051_6_gram32_run8_eq)

private def box35051_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram32_run8 0 0 5 9 (-117799954356003) false).map Grid.toRows)
private def box35051_6_gram32_left : Option (Grid 11) := box35051_6_gram32_leftRows.map Grid.ofRows
private theorem box35051_6_gram32_left_eq : splitChild? row35051Orientation.signs box35051_6_gram32_run8 0 0 5 9 (-117799954356003) false = box35051_6_gram32_left := by decide +kernel

private def box35051_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram32_run8 0 0 5 9 (-117799954356003) true).map Grid.toRows)
private def box35051_6_gram32_right : Option (Grid 11) := box35051_6_gram32_rightRows.map Grid.ofRows
private theorem box35051_6_gram32_right_eq : splitChild? row35051Orientation.signs box35051_6_gram32_run8 0 0 5 9 (-117799954356003) true = box35051_6_gram32_right := by decide +kernel

private def box35051_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram32_left.bind (run row35051Orientation.signs 8 0x42a7a2534253524042a7a263a653a453a386a6958695a985859354915091))).map Grid.toRows)
private def box35051_6_gram33_run0 : Option (Grid 11) := box35051_6_gram33_run0Rows.map Grid.ofRows
private theorem box35051_6_gram33_run0_eq : (box35051_6_gram32_left.bind (run row35051Orientation.signs 8 0x42a7a2534253524042a7a263a653a453a386a6958695a985859354915091)) = box35051_6_gram33_run0 := by decide +kernel

private def box35051_6_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram33_run0.bind (run row35051Orientation.signs 7 0x42a7a2534253524042a7a263a653))).map Grid.toRows)
private def box35051_6_gram33_run8 : Option (Grid 11) := box35051_6_gram33_run8Rows.map Grid.ofRows
private theorem box35051_6_gram33_run8_eq : (box35051_6_gram33_run0.bind (run row35051Orientation.signs 7 0x42a7a2534253524042a7a263a653)) = box35051_6_gram33_run8 := by decide +kernel

private theorem box35051_6_gram33_run : box35051_6_gram32_left.bind (run row35051Orientation.signs 15 0x42a7a2534253524042a7a263a653a453a386a6958695a985859354915091) = box35051_6_gram33_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x42a7a2534253524042a7a263a653a453a386a6958695a985859354915091 box35051_6_gram33_run0_eq (box35051_6_gram33_run8_eq)

def box35051_6_gram33 : Tree 11 := .close 15 0x42a7a2534253524042a7a263a653a453a386a6958695a985859354915091
private theorem box35051_6_gram33_checked : box35051_6_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box35051_6_gram33_run (by decide +kernel)

private def box35051_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram32_right.bind (run row35051Orientation.signs 8 0xa074a073a47270427341423171909740213032103254706276422160642042a7549661946094a490642042a7a0956094a2636481a051a490a386a186a6958695a095a9858593))).map Grid.toRows)
private def box35051_6_gram34_run0 : Option (Grid 11) := box35051_6_gram34_run0Rows.map Grid.ofRows
private theorem box35051_6_gram34_run0_eq : (box35051_6_gram32_right.bind (run row35051Orientation.signs 8 0xa074a073a47270427341423171909740213032103254706276422160642042a7549661946094a490642042a7a0956094a2636481a051a490a386a186a6958695a095a9858593)) = box35051_6_gram34_run0 := by decide +kernel

private def box35051_6_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram34_run0.bind (run row35051Orientation.signs 8 0xa074a073a47270427341423171909740213032103254706276422160642042a7549661946094a490642042a7a0956094a2636481a051))).map Grid.toRows)
private def box35051_6_gram34_run8 : Option (Grid 11) := box35051_6_gram34_run8Rows.map Grid.ofRows
private theorem box35051_6_gram34_run8_eq : (box35051_6_gram34_run0.bind (run row35051Orientation.signs 8 0xa074a073a47270427341423171909740213032103254706276422160642042a7549661946094a490642042a7a0956094a2636481a051)) = box35051_6_gram34_run8 := by decide +kernel

private def box35051_6_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram34_run8.bind (run row35051Orientation.signs 8 0xa074a073a47270427341423171909740213032103254706276422160642042a7549661946094))).map Grid.toRows)
private def box35051_6_gram34_run16 : Option (Grid 11) := box35051_6_gram34_run16Rows.map Grid.ofRows
private theorem box35051_6_gram34_run16_eq : (box35051_6_gram34_run8.bind (run row35051Orientation.signs 8 0xa074a073a47270427341423171909740213032103254706276422160642042a7549661946094)) = box35051_6_gram34_run16 := by decide +kernel

private def box35051_6_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram34_run16.bind (run row35051Orientation.signs 8 0xa074a073a47270427341423171909740213032103254))).map Grid.toRows)
private def box35051_6_gram34_run24 : Option (Grid 11) := box35051_6_gram34_run24Rows.map Grid.ofRows
private theorem box35051_6_gram34_run24_eq : (box35051_6_gram34_run16.bind (run row35051Orientation.signs 8 0xa074a073a47270427341423171909740213032103254)) = box35051_6_gram34_run24 := by decide +kernel

private def box35051_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram34_run24.bind (run row35051Orientation.signs 3 0xa074a073a472))).map Grid.toRows)
private def box35051_6_gram34_run32 : Option (Grid 11) := box35051_6_gram34_run32Rows.map Grid.ofRows
private theorem box35051_6_gram34_run32_eq : (box35051_6_gram34_run24.bind (run row35051Orientation.signs 3 0xa074a073a472)) = box35051_6_gram34_run32 := by decide +kernel

private theorem box35051_6_gram34_run : box35051_6_gram32_right.bind (run row35051Orientation.signs 35 0xa074a073a47270427341423171909740213032103254706276422160642042a7549661946094a490642042a7a0956094a2636481a051a490a386a186a6958695a095a9858593) = box35051_6_gram34_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0xa074a073a47270427341423171909740213032103254706276422160642042a7549661946094a490642042a7a0956094a2636481a051a490a386a186a6958695a095a9858593 box35051_6_gram34_run0_eq (run_from_eq row35051Orientation.signs 8 19 0xa074a073a47270427341423171909740213032103254706276422160642042a7549661946094a490642042a7a0956094a2636481a051 box35051_6_gram34_run8_eq (run_from_eq row35051Orientation.signs 8 11 0xa074a073a47270427341423171909740213032103254706276422160642042a7549661946094 box35051_6_gram34_run16_eq (run_from_eq row35051Orientation.signs 8 3 0xa074a073a47270427341423171909740213032103254 box35051_6_gram34_run24_eq (box35051_6_gram34_run32_eq))))

def box35051_6_gram34 : Tree 11 := .close 35 0xa074a073a47270427341423171909740213032103254706276422160642042a7549661946094a490642042a7a0956094a2636481a051a490a386a186a6958695a095a9858593
private theorem box35051_6_gram34_checked : box35051_6_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram34_run (by decide +kernel)

def box35051_6_gram32 : Tree 11 := .split 10 0xa05154314031a186819342535491439150919031 5 9 (-117799954356003) box35051_6_gram33 box35051_6_gram34
private theorem box35051_6_gram32_checked : box35051_6_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram32_run box35051_6_gram32_left_eq box35051_6_gram32_right_eq box35051_6_gram33_checked box35051_6_gram34_checked

private def box35051_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram31_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_6_gram35_run0 : Option (Grid 11) := box35051_6_gram35_run0Rows.map Grid.ofRows
private theorem box35051_6_gram35_run0_eq : (box35051_6_gram31_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_6_gram35_run0 := by decide +kernel

private theorem box35051_6_gram35_run : box35051_6_gram31_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_6_gram35_run0 :=
  box35051_6_gram35_run0_eq

def box35051_6_gram35 : Tree 11 := .close 1 0x9051
private theorem box35051_6_gram35_checked : box35051_6_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram35_run (by decide +kernel)

def box35051_6_gram31 : Tree 11 := .split 6 0xa398a69586956195a9858593 1 9 (121528365628691) box35051_6_gram32 box35051_6_gram35
private theorem box35051_6_gram31_checked : box35051_6_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box35051_6_gram31_run box35051_6_gram31_left_eq box35051_6_gram31_right_eq box35051_6_gram32_checked box35051_6_gram35_checked

def box35051_6_gram29 : Tree 11 := .split 1 0x7194 5 9 (-134932098930847) box35051_6_gram30 box35051_6_gram31
private theorem box35051_6_gram29_checked : box35051_6_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_6_gram29_run box35051_6_gram29_left_eq box35051_6_gram29_right_eq box35051_6_gram30_checked box35051_6_gram31_checked

def box35051_6_gram1 : Tree 11 := .split 0 0x0 1 9 (90198691938074) box35051_6_gram2 box35051_6_gram29
private theorem box35051_6_gram1_checked : box35051_6_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram1_run box35051_6_gram1_left_eq box35051_6_gram1_right_eq box35051_6_gram2_checked box35051_6_gram29_checked

private def box35051_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram0_right.bind (run row35051Orientation.signs 1 0x9253))).map Grid.toRows)
private def box35051_6_gram36_run0 : Option (Grid 11) := box35051_6_gram36_run0Rows.map Grid.ofRows
private theorem box35051_6_gram36_run0_eq : (box35051_6_gram0_right.bind (run row35051Orientation.signs 1 0x9253)) = box35051_6_gram36_run0 := by decide +kernel

private theorem box35051_6_gram36_run : box35051_6_gram0_right.bind (run row35051Orientation.signs 1 0x9253) = box35051_6_gram36_run0 :=
  box35051_6_gram36_run0_eq

private def box35051_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram36_run0 0 0 1 9 (112383066974579) false).map Grid.toRows)
private def box35051_6_gram36_left : Option (Grid 11) := box35051_6_gram36_leftRows.map Grid.ofRows
private theorem box35051_6_gram36_left_eq : splitChild? row35051Orientation.signs box35051_6_gram36_run0 0 0 1 9 (112383066974579) false = box35051_6_gram36_left := by decide +kernel

private def box35051_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram36_run0 0 0 1 9 (112383066974579) true).map Grid.toRows)
private def box35051_6_gram36_right : Option (Grid 11) := box35051_6_gram36_rightRows.map Grid.ofRows
private theorem box35051_6_gram36_right_eq : splitChild? row35051Orientation.signs box35051_6_gram36_run0 0 0 1 9 (112383066974579) true = box35051_6_gram36_right := by decide +kernel

private theorem box35051_6_gram37_run : box35051_6_gram36_left.bind (run row35051Orientation.signs 0 0x0) = box35051_6_gram36_left :=
  run_from_zero row35051Orientation.signs 0 box35051_6_gram36_left

private def box35051_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram36_left 0 0 5 9 (-52388319975579) false).map Grid.toRows)
private def box35051_6_gram37_left : Option (Grid 11) := box35051_6_gram37_leftRows.map Grid.ofRows
private theorem box35051_6_gram37_left_eq : splitChild? row35051Orientation.signs box35051_6_gram36_left 0 0 5 9 (-52388319975579) false = box35051_6_gram37_left := by decide +kernel

private def box35051_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram36_left 0 0 5 9 (-52388319975579) true).map Grid.toRows)
private def box35051_6_gram37_right : Option (Grid 11) := box35051_6_gram37_rightRows.map Grid.ofRows
private theorem box35051_6_gram37_right_eq : splitChild? row35051Orientation.signs box35051_6_gram36_left 0 0 5 9 (-52388319975579) true = box35051_6_gram37_right := by decide +kernel

private def box35051_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram37_left.bind (run row35051Orientation.signs 2 0xa9858593))).map Grid.toRows)
private def box35051_6_gram38_run0 : Option (Grid 11) := box35051_6_gram38_run0Rows.map Grid.ofRows
private theorem box35051_6_gram38_run0_eq : (box35051_6_gram37_left.bind (run row35051Orientation.signs 2 0xa9858593)) = box35051_6_gram38_run0 := by decide +kernel

private theorem box35051_6_gram38_run : box35051_6_gram37_left.bind (run row35051Orientation.signs 2 0xa9858593) = box35051_6_gram38_run0 :=
  box35051_6_gram38_run0_eq

private def box35051_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram38_run0 0 0 1 9 (69961205765709) false).map Grid.toRows)
private def box35051_6_gram38_left : Option (Grid 11) := box35051_6_gram38_leftRows.map Grid.ofRows
private theorem box35051_6_gram38_left_eq : splitChild? row35051Orientation.signs box35051_6_gram38_run0 0 0 1 9 (69961205765709) false = box35051_6_gram38_left := by decide +kernel

private def box35051_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram38_run0 0 0 1 9 (69961205765709) true).map Grid.toRows)
private def box35051_6_gram38_right : Option (Grid 11) := box35051_6_gram38_rightRows.map Grid.ofRows
private theorem box35051_6_gram38_right_eq : splitChild? row35051Orientation.signs box35051_6_gram38_run0 0 0 1 9 (69961205765709) true = box35051_6_gram38_right := by decide +kernel

private def box35051_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram38_left.bind (run row35051Orientation.signs 8 0x42a7a253a4814250a398a1955263a981a1903250a0958193a08380915091))).map Grid.toRows)
private def box35051_6_gram39_run0 : Option (Grid 11) := box35051_6_gram39_run0Rows.map Grid.ofRows
private theorem box35051_6_gram39_run0_eq : (box35051_6_gram38_left.bind (run row35051Orientation.signs 8 0x42a7a253a4814250a398a1955263a981a1903250a0958193a08380915091)) = box35051_6_gram39_run0 := by decide +kernel

private def box35051_6_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram39_run0.bind (run row35051Orientation.signs 7 0x42a7a253a4814250a398a1955263))).map Grid.toRows)
private def box35051_6_gram39_run8 : Option (Grid 11) := box35051_6_gram39_run8Rows.map Grid.ofRows
private theorem box35051_6_gram39_run8_eq : (box35051_6_gram39_run0.bind (run row35051Orientation.signs 7 0x42a7a253a4814250a398a1955263)) = box35051_6_gram39_run8 := by decide +kernel

private theorem box35051_6_gram39_run : box35051_6_gram38_left.bind (run row35051Orientation.signs 15 0x42a7a253a4814250a398a1955263a981a1903250a0958193a08380915091) = box35051_6_gram39_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x42a7a253a4814250a398a1955263a981a1903250a0958193a08380915091 box35051_6_gram39_run0_eq (box35051_6_gram39_run8_eq)

def box35051_6_gram39 : Tree 11 := .close 15 0x42a7a253a4814250a398a1955263a981a1903250a0958193a08380915091
private theorem box35051_6_gram39_checked : box35051_6_gram39.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box35051_6_gram39_run (by decide +kernel)

private def box35051_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram38_right.bind (run row35051Orientation.signs 4 0x4031439180919031))).map Grid.toRows)
private def box35051_6_gram40_run0 : Option (Grid 11) := box35051_6_gram40_run0Rows.map Grid.ofRows
private theorem box35051_6_gram40_run0_eq : (box35051_6_gram38_right.bind (run row35051Orientation.signs 4 0x4031439180919031)) = box35051_6_gram40_run0 := by decide +kernel

private theorem box35051_6_gram40_run : box35051_6_gram38_right.bind (run row35051Orientation.signs 4 0x4031439180919031) = box35051_6_gram40_run0 :=
  box35051_6_gram40_run0_eq

private def box35051_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram40_run0 0 0 5 9 (-76528064878369) false).map Grid.toRows)
private def box35051_6_gram40_left : Option (Grid 11) := box35051_6_gram40_leftRows.map Grid.ofRows
private theorem box35051_6_gram40_left_eq : splitChild? row35051Orientation.signs box35051_6_gram40_run0 0 0 5 9 (-76528064878369) false = box35051_6_gram40_left := by decide +kernel

private def box35051_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram40_run0 0 0 5 9 (-76528064878369) true).map Grid.toRows)
private def box35051_6_gram40_right : Option (Grid 11) := box35051_6_gram40_rightRows.map Grid.ofRows
private theorem box35051_6_gram40_right_eq : splitChild? row35051Orientation.signs box35051_6_gram40_run0 0 0 5 9 (-76528064878369) true = box35051_6_gram40_right := by decide +kernel

private def box35051_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram40_left.bind (run row35051Orientation.signs 8 0xa083a263a398a6958695a395a9858593))).map Grid.toRows)
private def box35051_6_gram41_run0 : Option (Grid 11) := box35051_6_gram41_run0Rows.map Grid.ofRows
private theorem box35051_6_gram41_run0_eq : (box35051_6_gram40_left.bind (run row35051Orientation.signs 8 0xa083a263a398a6958695a395a9858593)) = box35051_6_gram41_run0 := by decide +kernel

private theorem box35051_6_gram41_run : box35051_6_gram40_left.bind (run row35051Orientation.signs 8 0xa083a263a398a6958695a395a9858593) = box35051_6_gram41_run0 :=
  box35051_6_gram41_run0_eq

private def box35051_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram41_run0 0 0 1 9 (91172136370144) false).map Grid.toRows)
private def box35051_6_gram41_left : Option (Grid 11) := box35051_6_gram41_leftRows.map Grid.ofRows
private theorem box35051_6_gram41_left_eq : splitChild? row35051Orientation.signs box35051_6_gram41_run0 0 0 1 9 (91172136370144) false = box35051_6_gram41_left := by decide +kernel

private def box35051_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram41_run0 0 0 1 9 (91172136370144) true).map Grid.toRows)
private def box35051_6_gram41_right : Option (Grid 11) := box35051_6_gram41_rightRows.map Grid.ofRows
private theorem box35051_6_gram41_right_eq : splitChild? row35051Orientation.signs box35051_6_gram41_run0 0 0 1 9 (91172136370144) true = box35051_6_gram41_right := by decide +kernel

private def box35051_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram41_left.bind (run row35051Orientation.signs 8 0x42a7a296a653a4535341a490549092504250a398a9858593526354915391439150919031))).map Grid.toRows)
private def box35051_6_gram42_run0 : Option (Grid 11) := box35051_6_gram42_run0Rows.map Grid.ofRows
private theorem box35051_6_gram42_run0_eq : (box35051_6_gram41_left.bind (run row35051Orientation.signs 8 0x42a7a296a653a4535341a490549092504250a398a9858593526354915391439150919031)) = box35051_6_gram42_run0 := by decide +kernel

private def box35051_6_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram42_run0.bind (run row35051Orientation.signs 8 0x42a7a296a653a4535341a490549092504250a398))).map Grid.toRows)
private def box35051_6_gram42_run8 : Option (Grid 11) := box35051_6_gram42_run8Rows.map Grid.ofRows
private theorem box35051_6_gram42_run8_eq : (box35051_6_gram42_run0.bind (run row35051Orientation.signs 8 0x42a7a296a653a4535341a490549092504250a398)) = box35051_6_gram42_run8 := by decide +kernel

private def box35051_6_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram42_run8.bind (run row35051Orientation.signs 2 0x42a7a296))).map Grid.toRows)
private def box35051_6_gram42_run16 : Option (Grid 11) := box35051_6_gram42_run16Rows.map Grid.ofRows
private theorem box35051_6_gram42_run16_eq : (box35051_6_gram42_run8.bind (run row35051Orientation.signs 2 0x42a7a296)) = box35051_6_gram42_run16 := by decide +kernel

private theorem box35051_6_gram42_run : box35051_6_gram41_left.bind (run row35051Orientation.signs 18 0x42a7a296a653a4535341a490549092504250a398a9858593526354915391439150919031) = box35051_6_gram42_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x42a7a296a653a4535341a490549092504250a398a9858593526354915391439150919031 box35051_6_gram42_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x42a7a296a653a4535341a490549092504250a398 box35051_6_gram42_run8_eq (box35051_6_gram42_run16_eq))

def box35051_6_gram42 : Tree 11 := .close 18 0x42a7a296a653a4535341a490549092504250a398a9858593526354915391439150919031
private theorem box35051_6_gram42_checked : box35051_6_gram42.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box35051_6_gram42_run (by decide +kernel)

private def box35051_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram41_right.bind (run row35051Orientation.signs 8 0x42969240642042a7a4808091648140316198a0956095849381936093439150919031))).map Grid.toRows)
private def box35051_6_gram43_run0 : Option (Grid 11) := box35051_6_gram43_run0Rows.map Grid.ofRows
private theorem box35051_6_gram43_run0_eq : (box35051_6_gram41_right.bind (run row35051Orientation.signs 8 0x42969240642042a7a4808091648140316198a0956095849381936093439150919031)) = box35051_6_gram43_run0 := by decide +kernel

private def box35051_6_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram43_run0.bind (run row35051Orientation.signs 8 0x42969240642042a7a4808091648140316198))).map Grid.toRows)
private def box35051_6_gram43_run8 : Option (Grid 11) := box35051_6_gram43_run8Rows.map Grid.ofRows
private theorem box35051_6_gram43_run8_eq : (box35051_6_gram43_run0.bind (run row35051Orientation.signs 8 0x42969240642042a7a4808091648140316198)) = box35051_6_gram43_run8 := by decide +kernel

private def box35051_6_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram43_run8.bind (run row35051Orientation.signs 1 0x4296))).map Grid.toRows)
private def box35051_6_gram43_run16 : Option (Grid 11) := box35051_6_gram43_run16Rows.map Grid.ofRows
private theorem box35051_6_gram43_run16_eq : (box35051_6_gram43_run8.bind (run row35051Orientation.signs 1 0x4296)) = box35051_6_gram43_run16 := by decide +kernel

private theorem box35051_6_gram43_run : box35051_6_gram41_right.bind (run row35051Orientation.signs 17 0x42969240642042a7a4808091648140316198a0956095849381936093439150919031) = box35051_6_gram43_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x42969240642042a7a4808091648140316198a0956095849381936093439150919031 box35051_6_gram43_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x42969240642042a7a4808091648140316198 box35051_6_gram43_run8_eq (box35051_6_gram43_run16_eq))

def box35051_6_gram43 : Tree 11 := .close 17 0x42969240642042a7a4808091648140316198a0956095849381936093439150919031
private theorem box35051_6_gram43_checked : box35051_6_gram43.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram43_run (by decide +kernel)

def box35051_6_gram41 : Tree 11 := .split 8 0xa083a263a398a6958695a395a9858593 1 9 (91172136370144) box35051_6_gram42 box35051_6_gram43
private theorem box35051_6_gram41_checked : box35051_6_gram41.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram41_run box35051_6_gram41_left_eq box35051_6_gram41_right_eq box35051_6_gram42_checked box35051_6_gram43_checked

private def box35051_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram40_right.bind (run row35051Orientation.signs 8 0x524042a7a296a4935263a953a6535341549092503250a398a395a98585935091))).map Grid.toRows)
private def box35051_6_gram44_run0 : Option (Grid 11) := box35051_6_gram44_run0Rows.map Grid.ofRows
private theorem box35051_6_gram44_run0_eq : (box35051_6_gram40_right.bind (run row35051Orientation.signs 8 0x524042a7a296a4935263a953a6535341549092503250a398a395a98585935091)) = box35051_6_gram44_run0 := by decide +kernel

private def box35051_6_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram44_run0.bind (run row35051Orientation.signs 8 0x524042a7a296a4935263a953a6535341))).map Grid.toRows)
private def box35051_6_gram44_run8 : Option (Grid 11) := box35051_6_gram44_run8Rows.map Grid.ofRows
private theorem box35051_6_gram44_run8_eq : (box35051_6_gram44_run0.bind (run row35051Orientation.signs 8 0x524042a7a296a4935263a953a6535341)) = box35051_6_gram44_run8 := by decide +kernel

private theorem box35051_6_gram44_run : box35051_6_gram40_right.bind (run row35051Orientation.signs 16 0x524042a7a296a4935263a953a6535341549092503250a398a395a98585935091) = box35051_6_gram44_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x524042a7a296a4935263a953a6535341549092503250a398a395a98585935091 box35051_6_gram44_run0_eq (box35051_6_gram44_run8_eq)

def box35051_6_gram44 : Tree 11 := .close 16 0x524042a7a296a4935263a953a6535341549092503250a398a395a98585935091
private theorem box35051_6_gram44_checked : box35051_6_gram44.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram44_run (by decide +kernel)

def box35051_6_gram40 : Tree 11 := .split 4 0x4031439180919031 5 9 (-76528064878369) box35051_6_gram41 box35051_6_gram44
private theorem box35051_6_gram40_checked : box35051_6_gram40.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box35051_6_gram40_run box35051_6_gram40_left_eq box35051_6_gram40_right_eq box35051_6_gram41_checked box35051_6_gram44_checked

def box35051_6_gram38 : Tree 11 := .split 2 0xa9858593 1 9 (69961205765709) box35051_6_gram39 box35051_6_gram40
private theorem box35051_6_gram38_checked : box35051_6_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram38_run box35051_6_gram38_left_eq box35051_6_gram38_right_eq box35051_6_gram39_checked box35051_6_gram40_checked

private def box35051_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram37_right.bind (run row35051Orientation.signs 8 0x42a7a253a48142812130a398a195a9835263a190a3988296a395a095a965a365a065a65392533250a398a6958695a985a685859360535091))).map Grid.toRows)
private def box35051_6_gram45_run0 : Option (Grid 11) := box35051_6_gram45_run0Rows.map Grid.ofRows
private theorem box35051_6_gram45_run0_eq : (box35051_6_gram37_right.bind (run row35051Orientation.signs 8 0x42a7a253a48142812130a398a195a9835263a190a3988296a395a095a965a365a065a65392533250a398a6958695a985a685859360535091)) = box35051_6_gram45_run0 := by decide +kernel

private def box35051_6_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram45_run0.bind (run row35051Orientation.signs 8 0x42a7a253a48142812130a398a195a9835263a190a3988296a395a095a965a365a065a65392533250))).map Grid.toRows)
private def box35051_6_gram45_run8 : Option (Grid 11) := box35051_6_gram45_run8Rows.map Grid.ofRows
private theorem box35051_6_gram45_run8_eq : (box35051_6_gram45_run0.bind (run row35051Orientation.signs 8 0x42a7a253a48142812130a398a195a9835263a190a3988296a395a095a965a365a065a65392533250)) = box35051_6_gram45_run8 := by decide +kernel

private def box35051_6_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram45_run8.bind (run row35051Orientation.signs 8 0x42a7a253a48142812130a398a195a9835263a190a3988296))).map Grid.toRows)
private def box35051_6_gram45_run16 : Option (Grid 11) := box35051_6_gram45_run16Rows.map Grid.ofRows
private theorem box35051_6_gram45_run16_eq : (box35051_6_gram45_run8.bind (run row35051Orientation.signs 8 0x42a7a253a48142812130a398a195a9835263a190a3988296)) = box35051_6_gram45_run16 := by decide +kernel

private def box35051_6_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram45_run16.bind (run row35051Orientation.signs 4 0x42a7a253a4814281))).map Grid.toRows)
private def box35051_6_gram45_run24 : Option (Grid 11) := box35051_6_gram45_run24Rows.map Grid.ofRows
private theorem box35051_6_gram45_run24_eq : (box35051_6_gram45_run16.bind (run row35051Orientation.signs 4 0x42a7a253a4814281)) = box35051_6_gram45_run24 := by decide +kernel

private theorem box35051_6_gram45_run : box35051_6_gram37_right.bind (run row35051Orientation.signs 28 0x42a7a253a48142812130a398a195a9835263a190a3988296a395a095a965a365a065a65392533250a398a6958695a985a685859360535091) = box35051_6_gram45_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x42a7a253a48142812130a398a195a9835263a190a3988296a395a095a965a365a065a65392533250a398a6958695a985a685859360535091 box35051_6_gram45_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x42a7a253a48142812130a398a195a9835263a190a3988296a395a095a965a365a065a65392533250 box35051_6_gram45_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x42a7a253a48142812130a398a195a9835263a190a3988296 box35051_6_gram45_run16_eq (box35051_6_gram45_run24_eq)))

def box35051_6_gram45 : Tree 11 := .close 28 0x42a7a253a48142812130a398a195a9835263a190a3988296a395a095a965a365a065a65392533250a398a6958695a985a685859360535091
private theorem box35051_6_gram45_checked : box35051_6_gram45.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram45_run (by decide +kernel)

def box35051_6_gram37 : Tree 11 := .split 0 0x0 5 9 (-52388319975579) box35051_6_gram38 box35051_6_gram45
private theorem box35051_6_gram37_checked : box35051_6_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram37_run box35051_6_gram37_left_eq box35051_6_gram37_right_eq box35051_6_gram38_checked box35051_6_gram45_checked

private theorem box35051_6_gram46_run : box35051_6_gram36_right.bind (run row35051Orientation.signs 0 0x0) = box35051_6_gram36_right :=
  run_from_zero row35051Orientation.signs 0 box35051_6_gram36_right

private def box35051_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram36_right 0 0 5 9 (-52388319975579) false).map Grid.toRows)
private def box35051_6_gram46_left : Option (Grid 11) := box35051_6_gram46_leftRows.map Grid.ofRows
private theorem box35051_6_gram46_left_eq : splitChild? row35051Orientation.signs box35051_6_gram36_right 0 0 5 9 (-52388319975579) false = box35051_6_gram46_left := by decide +kernel

private def box35051_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram36_right 0 0 5 9 (-52388319975579) true).map Grid.toRows)
private def box35051_6_gram46_right : Option (Grid 11) := box35051_6_gram46_rightRows.map Grid.ofRows
private theorem box35051_6_gram46_right_eq : splitChild? row35051Orientation.signs box35051_6_gram36_right 0 0 5 9 (-52388319975579) true = box35051_6_gram46_right := by decide +kernel

private theorem box35051_6_gram47_run : box35051_6_gram46_left.bind (run row35051Orientation.signs 0 0x0) = box35051_6_gram46_left :=
  run_from_zero row35051Orientation.signs 0 box35051_6_gram46_left

private def box35051_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram46_left 0 0 1 9 (151091100233402) false).map Grid.toRows)
private def box35051_6_gram47_left : Option (Grid 11) := box35051_6_gram47_leftRows.map Grid.ofRows
private theorem box35051_6_gram47_left_eq : splitChild? row35051Orientation.signs box35051_6_gram46_left 0 0 1 9 (151091100233402) false = box35051_6_gram47_left := by decide +kernel

private def box35051_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram46_left 0 0 1 9 (151091100233402) true).map Grid.toRows)
private def box35051_6_gram47_right : Option (Grid 11) := box35051_6_gram47_rightRows.map Grid.ofRows
private theorem box35051_6_gram47_right_eq : splitChild? row35051Orientation.signs box35051_6_gram46_left 0 0 1 9 (151091100233402) true = box35051_6_gram47_right := by decide +kernel

private def box35051_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram47_left.bind (run row35051Orientation.signs 7 0x4031804343818193439150919031))).map Grid.toRows)
private def box35051_6_gram48_run0 : Option (Grid 11) := box35051_6_gram48_run0Rows.map Grid.ofRows
private theorem box35051_6_gram48_run0_eq : (box35051_6_gram47_left.bind (run row35051Orientation.signs 7 0x4031804343818193439150919031)) = box35051_6_gram48_run0 := by decide +kernel

private theorem box35051_6_gram48_run : box35051_6_gram47_left.bind (run row35051Orientation.signs 7 0x4031804343818193439150919031) = box35051_6_gram48_run0 :=
  box35051_6_gram48_run0_eq

private def box35051_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram48_run0 0 0 5 9 (-76528064878369) false).map Grid.toRows)
private def box35051_6_gram48_left : Option (Grid 11) := box35051_6_gram48_leftRows.map Grid.ofRows
private theorem box35051_6_gram48_left_eq : splitChild? row35051Orientation.signs box35051_6_gram48_run0 0 0 5 9 (-76528064878369) false = box35051_6_gram48_left := by decide +kernel

private def box35051_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram48_run0 0 0 5 9 (-76528064878369) true).map Grid.toRows)
private def box35051_6_gram48_right : Option (Grid 11) := box35051_6_gram48_rightRows.map Grid.ofRows
private theorem box35051_6_gram48_right_eq : splitChild? row35051Orientation.signs box35051_6_gram48_run0 0 0 5 9 (-76528064878369) true = box35051_6_gram48_right := by decide +kernel

private def box35051_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram48_left.bind (run row35051Orientation.signs 8 0x42a7a490a095a2636481a051a398a6958695a1956195a98585935091))).map Grid.toRows)
private def box35051_6_gram49_run0 : Option (Grid 11) := box35051_6_gram49_run0Rows.map Grid.ofRows
private theorem box35051_6_gram49_run0_eq : (box35051_6_gram48_left.bind (run row35051Orientation.signs 8 0x42a7a490a095a2636481a051a398a6958695a1956195a98585935091)) = box35051_6_gram49_run0 := by decide +kernel

private def box35051_6_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram49_run0.bind (run row35051Orientation.signs 6 0x42a7a490a095a2636481a051))).map Grid.toRows)
private def box35051_6_gram49_run8 : Option (Grid 11) := box35051_6_gram49_run8Rows.map Grid.ofRows
private theorem box35051_6_gram49_run8_eq : (box35051_6_gram49_run0.bind (run row35051Orientation.signs 6 0x42a7a490a095a2636481a051)) = box35051_6_gram49_run8 := by decide +kernel

private theorem box35051_6_gram49_run : box35051_6_gram48_left.bind (run row35051Orientation.signs 14 0x42a7a490a095a2636481a051a398a6958695a1956195a98585935091) = box35051_6_gram49_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x42a7a490a095a2636481a051a398a6958695a1956195a98585935091 box35051_6_gram49_run0_eq (box35051_6_gram49_run8_eq)

private def box35051_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram49_run8 0 0 1 9 (131737083603990) false).map Grid.toRows)
private def box35051_6_gram49_left : Option (Grid 11) := box35051_6_gram49_leftRows.map Grid.ofRows
private theorem box35051_6_gram49_left_eq : splitChild? row35051Orientation.signs box35051_6_gram49_run8 0 0 1 9 (131737083603990) false = box35051_6_gram49_left := by decide +kernel

private def box35051_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_6_gram49_run8 0 0 1 9 (131737083603990) true).map Grid.toRows)
private def box35051_6_gram49_right : Option (Grid 11) := box35051_6_gram49_rightRows.map Grid.ofRows
private theorem box35051_6_gram49_right_eq : splitChild? row35051Orientation.signs box35051_6_gram49_run8 0 0 1 9 (131737083603990) true = box35051_6_gram49_right := by decide +kernel

private def box35051_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram49_left.bind (run row35051Orientation.signs 8 0x326132412160324061406420612042a760944031a4806420a095609484938093425380435491439150919031))).map Grid.toRows)
private def box35051_6_gram50_run0 : Option (Grid 11) := box35051_6_gram50_run0Rows.map Grid.ofRows
private theorem box35051_6_gram50_run0_eq : (box35051_6_gram49_left.bind (run row35051Orientation.signs 8 0x326132412160324061406420612042a760944031a4806420a095609484938093425380435491439150919031)) = box35051_6_gram50_run0 := by decide +kernel

private def box35051_6_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram50_run0.bind (run row35051Orientation.signs 8 0x326132412160324061406420612042a760944031a4806420a0956094))).map Grid.toRows)
private def box35051_6_gram50_run8 : Option (Grid 11) := box35051_6_gram50_run8Rows.map Grid.ofRows
private theorem box35051_6_gram50_run8_eq : (box35051_6_gram50_run0.bind (run row35051Orientation.signs 8 0x326132412160324061406420612042a760944031a4806420a0956094)) = box35051_6_gram50_run8 := by decide +kernel

private def box35051_6_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram50_run8.bind (run row35051Orientation.signs 6 0x326132412160324061406420))).map Grid.toRows)
private def box35051_6_gram50_run16 : Option (Grid 11) := box35051_6_gram50_run16Rows.map Grid.ofRows
private theorem box35051_6_gram50_run16_eq : (box35051_6_gram50_run8.bind (run row35051Orientation.signs 6 0x326132412160324061406420)) = box35051_6_gram50_run16 := by decide +kernel

private theorem box35051_6_gram50_run : box35051_6_gram49_left.bind (run row35051Orientation.signs 22 0x326132412160324061406420612042a760944031a4806420a095609484938093425380435491439150919031) = box35051_6_gram50_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x326132412160324061406420612042a760944031a4806420a095609484938093425380435491439150919031 box35051_6_gram50_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x326132412160324061406420612042a760944031a4806420a0956094 box35051_6_gram50_run8_eq (box35051_6_gram50_run16_eq))

def box35051_6_gram50 : Tree 11 := .close 22 0x326132412160324061406420612042a760944031a4806420a095609484938093425380435491439150919031
private theorem box35051_6_gram50_checked : box35051_6_gram50.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box35051_6_gram50_run (by decide +kernel)

private def box35051_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram49_right.bind (run row35051Orientation.signs 8 0x32404230432042a7a2959265325492534253524354914391))).map Grid.toRows)
private def box35051_6_gram51_run0 : Option (Grid 11) := box35051_6_gram51_run0Rows.map Grid.ofRows
private theorem box35051_6_gram51_run0_eq : (box35051_6_gram49_right.bind (run row35051Orientation.signs 8 0x32404230432042a7a2959265325492534253524354914391)) = box35051_6_gram51_run0 := by decide +kernel

private def box35051_6_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram51_run0.bind (run row35051Orientation.signs 4 0x32404230432042a7))).map Grid.toRows)
private def box35051_6_gram51_run8 : Option (Grid 11) := box35051_6_gram51_run8Rows.map Grid.ofRows
private theorem box35051_6_gram51_run8_eq : (box35051_6_gram51_run0.bind (run row35051Orientation.signs 4 0x32404230432042a7)) = box35051_6_gram51_run8 := by decide +kernel

private theorem box35051_6_gram51_run : box35051_6_gram49_right.bind (run row35051Orientation.signs 12 0x32404230432042a7a2959265325492534253524354914391) = box35051_6_gram51_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x32404230432042a7a2959265325492534253524354914391 box35051_6_gram51_run0_eq (box35051_6_gram51_run8_eq)

def box35051_6_gram51 : Tree 11 := .close 12 0x32404230432042a7a2959265325492534253524354914391
private theorem box35051_6_gram51_checked : box35051_6_gram51.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram51_run (by decide +kernel)

def box35051_6_gram49 : Tree 11 := .split 14 0x42a7a490a095a2636481a051a398a6958695a1956195a98585935091 1 9 (131737083603990) box35051_6_gram50 box35051_6_gram51
private theorem box35051_6_gram49_checked : box35051_6_gram49.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram49_run box35051_6_gram49_left_eq box35051_6_gram49_right_eq box35051_6_gram50_checked box35051_6_gram51_checked

private def box35051_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram48_right.bind (run row35051Orientation.signs 8 0x6253524354626432428182909240324042a7a263a653a490a398a095a983a083a39882968695a395a98585939253))).map Grid.toRows)
private def box35051_6_gram52_run0 : Option (Grid 11) := box35051_6_gram52_run0Rows.map Grid.ofRows
private theorem box35051_6_gram52_run0_eq : (box35051_6_gram48_right.bind (run row35051Orientation.signs 8 0x6253524354626432428182909240324042a7a263a653a490a398a095a983a083a39882968695a395a98585939253)) = box35051_6_gram52_run0 := by decide +kernel

private def box35051_6_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram52_run0.bind (run row35051Orientation.signs 8 0x6253524354626432428182909240324042a7a263a653a490a398a095a983))).map Grid.toRows)
private def box35051_6_gram52_run8 : Option (Grid 11) := box35051_6_gram52_run8Rows.map Grid.ofRows
private theorem box35051_6_gram52_run8_eq : (box35051_6_gram52_run0.bind (run row35051Orientation.signs 8 0x6253524354626432428182909240324042a7a263a653a490a398a095a983)) = box35051_6_gram52_run8 := by decide +kernel

private def box35051_6_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram52_run8.bind (run row35051Orientation.signs 7 0x6253524354626432428182909240))).map Grid.toRows)
private def box35051_6_gram52_run16 : Option (Grid 11) := box35051_6_gram52_run16Rows.map Grid.ofRows
private theorem box35051_6_gram52_run16_eq : (box35051_6_gram52_run8.bind (run row35051Orientation.signs 7 0x6253524354626432428182909240)) = box35051_6_gram52_run16 := by decide +kernel

private theorem box35051_6_gram52_run : box35051_6_gram48_right.bind (run row35051Orientation.signs 23 0x6253524354626432428182909240324042a7a263a653a490a398a095a983a083a39882968695a395a98585939253) = box35051_6_gram52_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x6253524354626432428182909240324042a7a263a653a490a398a095a983a083a39882968695a395a98585939253 box35051_6_gram52_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x6253524354626432428182909240324042a7a263a653a490a398a095a983 box35051_6_gram52_run8_eq (box35051_6_gram52_run16_eq))

def box35051_6_gram52 : Tree 11 := .close 23 0x6253524354626432428182909240324042a7a263a653a490a398a095a983a083a39882968695a395a98585939253
private theorem box35051_6_gram52_checked : box35051_6_gram52.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram48_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram52_run (by decide +kernel)

def box35051_6_gram48 : Tree 11 := .split 7 0x4031804343818193439150919031 5 9 (-76528064878369) box35051_6_gram49 box35051_6_gram52
private theorem box35051_6_gram48_checked : box35051_6_gram48.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram47_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram48_run box35051_6_gram48_left_eq box35051_6_gram48_right_eq box35051_6_gram49_checked box35051_6_gram52_checked

private def box35051_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram47_right.bind (run row35051Orientation.signs 8 0x42a7a295a274a980a480428082a7a0954081a051903180318490874082308193a163a65391537062408180316031a3986195a98585938193809150919531))).map Grid.toRows)
private def box35051_6_gram53_run0 : Option (Grid 11) := box35051_6_gram53_run0Rows.map Grid.ofRows
private theorem box35051_6_gram53_run0_eq : (box35051_6_gram47_right.bind (run row35051Orientation.signs 8 0x42a7a295a274a980a480428082a7a0954081a051903180318490874082308193a163a65391537062408180316031a3986195a98585938193809150919531)) = box35051_6_gram53_run0 := by decide +kernel

private def box35051_6_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram53_run0.bind (run row35051Orientation.signs 8 0x42a7a295a274a980a480428082a7a0954081a051903180318490874082308193a163a65391537062408180316031))).map Grid.toRows)
private def box35051_6_gram53_run8 : Option (Grid 11) := box35051_6_gram53_run8Rows.map Grid.ofRows
private theorem box35051_6_gram53_run8_eq : (box35051_6_gram53_run0.bind (run row35051Orientation.signs 8 0x42a7a295a274a980a480428082a7a0954081a051903180318490874082308193a163a65391537062408180316031)) = box35051_6_gram53_run8 := by decide +kernel

private def box35051_6_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram53_run8.bind (run row35051Orientation.signs 8 0x42a7a295a274a980a480428082a7a0954081a05190318031849087408230))).map Grid.toRows)
private def box35051_6_gram53_run16 : Option (Grid 11) := box35051_6_gram53_run16Rows.map Grid.ofRows
private theorem box35051_6_gram53_run16_eq : (box35051_6_gram53_run8.bind (run row35051Orientation.signs 8 0x42a7a295a274a980a480428082a7a0954081a05190318031849087408230)) = box35051_6_gram53_run16 := by decide +kernel

private def box35051_6_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram53_run16.bind (run row35051Orientation.signs 7 0x42a7a295a274a980a480428082a7))).map Grid.toRows)
private def box35051_6_gram53_run24 : Option (Grid 11) := box35051_6_gram53_run24Rows.map Grid.ofRows
private theorem box35051_6_gram53_run24_eq : (box35051_6_gram53_run16.bind (run row35051Orientation.signs 7 0x42a7a295a274a980a480428082a7)) = box35051_6_gram53_run24 := by decide +kernel

private theorem box35051_6_gram53_run : box35051_6_gram47_right.bind (run row35051Orientation.signs 31 0x42a7a295a274a980a480428082a7a0954081a051903180318490874082308193a163a65391537062408180316031a3986195a98585938193809150919531) = box35051_6_gram53_run24 :=
  run_from_eq row35051Orientation.signs 8 23 0x42a7a295a274a980a480428082a7a0954081a051903180318490874082308193a163a65391537062408180316031a3986195a98585938193809150919531 box35051_6_gram53_run0_eq (run_from_eq row35051Orientation.signs 8 15 0x42a7a295a274a980a480428082a7a0954081a051903180318490874082308193a163a65391537062408180316031 box35051_6_gram53_run8_eq (run_from_eq row35051Orientation.signs 8 7 0x42a7a295a274a980a480428082a7a0954081a05190318031849087408230 box35051_6_gram53_run16_eq (box35051_6_gram53_run24_eq)))

def box35051_6_gram53 : Tree 11 := .close 31 0x42a7a295a274a980a480428082a7a0954081a051903180318490874082308193a163a65391537062408180316031a3986195a98585938193809150919531
private theorem box35051_6_gram53_checked : box35051_6_gram53.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram53_run (by decide +kernel)

def box35051_6_gram47 : Tree 11 := .split 0 0x0 1 9 (151091100233402) box35051_6_gram48 box35051_6_gram53
private theorem box35051_6_gram47_checked : box35051_6_gram47.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box35051_6_gram47_run box35051_6_gram47_left_eq box35051_6_gram47_right_eq box35051_6_gram48_checked box35051_6_gram53_checked

private def box35051_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram46_right.bind (run row35051Orientation.signs 8 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a78296a983a263a653a490a3988695a395a983a398a395a983a083a398a395a965a365a653a398a695a985a68585939253))).map Grid.toRows)
private def box35051_6_gram54_run0 : Option (Grid 11) := box35051_6_gram54_run0Rows.map Grid.ofRows
private theorem box35051_6_gram54_run0_eq : (box35051_6_gram46_right.bind (run row35051Orientation.signs 8 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a78296a983a263a653a490a3988695a395a983a398a395a983a083a398a395a965a365a653a398a695a985a68585939253)) = box35051_6_gram54_run0 := by decide +kernel

private def box35051_6_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram54_run0.bind (run row35051Orientation.signs 8 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a78296a983a263a653a490a3988695a395a983a398a395a983a083a398a395a965))).map Grid.toRows)
private def box35051_6_gram54_run8 : Option (Grid 11) := box35051_6_gram54_run8Rows.map Grid.ofRows
private theorem box35051_6_gram54_run8_eq : (box35051_6_gram54_run0.bind (run row35051Orientation.signs 8 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a78296a983a263a653a490a3988695a395a983a398a395a983a083a398a395a965)) = box35051_6_gram54_run8 := by decide +kernel

private def box35051_6_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram54_run8.bind (run row35051Orientation.signs 8 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a78296a983a263a653a490a3988695a395))).map Grid.toRows)
private def box35051_6_gram54_run16 : Option (Grid 11) := box35051_6_gram54_run16Rows.map Grid.ofRows
private theorem box35051_6_gram54_run16_eq : (box35051_6_gram54_run8.bind (run row35051Orientation.signs 8 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a78296a983a263a653a490a3988695a395)) = box35051_6_gram54_run16 := by decide +kernel

private def box35051_6_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram54_run16.bind (run row35051Orientation.signs 8 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a7))).map Grid.toRows)
private def box35051_6_gram54_run24 : Option (Grid 11) := box35051_6_gram54_run24Rows.map Grid.ofRows
private theorem box35051_6_gram54_run24_eq : (box35051_6_gram54_run16.bind (run row35051Orientation.signs 8 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a7)) = box35051_6_gram54_run24 := by decide +kernel

private def box35051_6_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram54_run24.bind (run row35051Orientation.signs 8 0x84212130321042a7a29682968695218495a38593))).map Grid.toRows)
private def box35051_6_gram54_run32 : Option (Grid 11) := box35051_6_gram54_run32Rows.map Grid.ofRows
private theorem box35051_6_gram54_run32_eq : (box35051_6_gram54_run24.bind (run row35051Orientation.signs 8 0x84212130321042a7a29682968695218495a38593)) = box35051_6_gram54_run32 := by decide +kernel

private def box35051_6_gram54_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_6_gram54_run32.bind (run row35051Orientation.signs 2 0x84212130))).map Grid.toRows)
private def box35051_6_gram54_run40 : Option (Grid 11) := box35051_6_gram54_run40Rows.map Grid.ofRows
private theorem box35051_6_gram54_run40_eq : (box35051_6_gram54_run32.bind (run row35051Orientation.signs 2 0x84212130)) = box35051_6_gram54_run40 := by decide +kernel

private theorem box35051_6_gram54_run : box35051_6_gram46_right.bind (run row35051Orientation.signs 42 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a78296a983a263a653a490a3988695a395a983a398a395a983a083a398a395a965a365a653a398a695a985a68585939253) = box35051_6_gram54_run40 :=
  run_from_eq row35051Orientation.signs 8 34 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a78296a983a263a653a490a3988695a395a983a398a395a983a083a398a395a965a365a653a398a695a985a68585939253 box35051_6_gram54_run0_eq (run_from_eq row35051Orientation.signs 8 26 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a78296a983a263a653a490a3988695a395a983a398a395a983a083a398a395a965 box35051_6_gram54_run8_eq (run_from_eq row35051Orientation.signs 8 18 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a78296a983a263a653a490a3988695a395 box35051_6_gram54_run16_eq (run_from_eq row35051Orientation.signs 8 10 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a7 box35051_6_gram54_run24_eq (run_from_eq row35051Orientation.signs 8 2 0x84212130321042a7a29682968695218495a38593 box35051_6_gram54_run32_eq (box35051_6_gram54_run40_eq)))))

def box35051_6_gram54 : Tree 11 := .close 42 0x84212130321042a7a29682968695218495a385938193a6539153a490924053a9a39842a78296a983a263a653a490a3988695a395a983a398a395a983a083a398a395a965a365a653a398a695a985a68585939253
private theorem box35051_6_gram54_checked : box35051_6_gram54.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box35051_6_gram54_run (by decide +kernel)

def box35051_6_gram46 : Tree 11 := .split 0 0x0 5 9 (-52388319975579) box35051_6_gram47 box35051_6_gram54
private theorem box35051_6_gram46_checked : box35051_6_gram46.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box35051_6_gram46_run box35051_6_gram46_left_eq box35051_6_gram46_right_eq box35051_6_gram47_checked box35051_6_gram54_checked

def box35051_6_gram36 : Tree 11 := .split 1 0x9253 1 9 (112383066974579) box35051_6_gram37 box35051_6_gram46
private theorem box35051_6_gram36_checked : box35051_6_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_6_gram36_run box35051_6_gram36_left_eq box35051_6_gram36_right_eq box35051_6_gram37_checked box35051_6_gram46_checked

def box35051_6_gram0 : Tree 11 := .split 14 0x52633210213032102130321021303210a39891849563615321303210 5 9 (-100667809781159) box35051_6_gram1 box35051_6_gram36
private theorem box35051_6_gram0_checked : box35051_6_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_6_start = true :=
  Tree.checkToFrom_split_eq box35051_6_gram0_run box35051_6_gram0_left_eq box35051_6_gram0_right_eq box35051_6_gram1_checked box35051_6_gram36_checked

def box35051_6 : CoherenceTree 11 := .box box35051_6_gram0

theorem box35051_6_checked : box35051_6.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (196796924326324, 197226789392319) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (196796924326324, 197226789392319)) (t := box35051_6_gram0)
    box35051_6_start_eq box35051_6_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
