module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box11.Bounds

/-! # Gram checks for row 30243 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30243_11_gram1_run : box30243_11_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_11_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_11_gram0_left

private def box30243_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram0_left 0 0 3 4 (-3626995685167) false).map Grid.toRows)
private def box30243_11_gram1_left : Option (Grid 12) := box30243_11_gram1_leftRows.map Grid.ofRows
private theorem box30243_11_gram1_left_eq : splitChild? row30243Orientation.signs box30243_11_gram0_left 0 0 3 4 (-3626995685167) false = box30243_11_gram1_left := by decide +kernel

private def box30243_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram0_left 0 0 3 4 (-3626995685167) true).map Grid.toRows)
private def box30243_11_gram1_right : Option (Grid 12) := box30243_11_gram1_rightRows.map Grid.ofRows
private theorem box30243_11_gram1_right_eq : splitChild? row30243Orientation.signs box30243_11_gram0_left 0 0 3 4 (-3626995685167) true = box30243_11_gram1_right := by decide +kernel

private def box30243_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram1_left.bind (run row30243Orientation.signs 5 0x31846430548384534031))).map Grid.toRows)
private def box30243_11_gram2_run0 : Option (Grid 12) := box30243_11_gram2_run0Rows.map Grid.ofRows
private theorem box30243_11_gram2_run0_eq : (box30243_11_gram1_left.bind (run row30243Orientation.signs 5 0x31846430548384534031)) = box30243_11_gram2_run0 := by decide +kernel

private theorem box30243_11_gram2_run : box30243_11_gram1_left.bind (run row30243Orientation.signs 5 0x31846430548384534031) = box30243_11_gram2_run0 :=
  box30243_11_gram2_run0_eq

private def box30243_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram2_run0 0 0 1 3 (61379316150313) false).map Grid.toRows)
private def box30243_11_gram2_left : Option (Grid 12) := box30243_11_gram2_leftRows.map Grid.ofRows
private theorem box30243_11_gram2_left_eq : splitChild? row30243Orientation.signs box30243_11_gram2_run0 0 0 1 3 (61379316150313) false = box30243_11_gram2_left := by decide +kernel

private def box30243_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram2_run0 0 0 1 3 (61379316150313) true).map Grid.toRows)
private def box30243_11_gram2_right : Option (Grid 12) := box30243_11_gram2_rightRows.map Grid.ofRows
private theorem box30243_11_gram2_right_eq : splitChild? row30243Orientation.signs box30243_11_gram2_run0 0 0 1 3 (61379316150313) true = box30243_11_gram2_right := by decide +kernel

private def box30243_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram2_left.bind (run row30243Orientation.signs 23 0x6084406364a860848453648143818031217064bab497817574537153a681a1847483718384538153543140316130))).map Grid.toRows)
private def box30243_11_gram3_run0 : Option (Grid 12) := box30243_11_gram3_run0Rows.map Grid.ofRows
private theorem box30243_11_gram3_run0_eq : (box30243_11_gram2_left.bind (run row30243Orientation.signs 23 0x6084406364a860848453648143818031217064bab497817574537153a681a1847483718384538153543140316130)) = box30243_11_gram3_run0 := by decide +kernel

private theorem box30243_11_gram3_run : box30243_11_gram2_left.bind (run row30243Orientation.signs 23 0x6084406364a860848453648143818031217064bab497817574537153a681a1847483718384538153543140316130) = box30243_11_gram3_run0 :=
  box30243_11_gram3_run0_eq

private def box30243_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram3_run0 0 0 3 4 (-36373431030873) false).map Grid.toRows)
private def box30243_11_gram3_left : Option (Grid 12) := box30243_11_gram3_leftRows.map Grid.ofRows
private theorem box30243_11_gram3_left_eq : splitChild? row30243Orientation.signs box30243_11_gram3_run0 0 0 3 4 (-36373431030873) false = box30243_11_gram3_left := by decide +kernel

private def box30243_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram3_run0 0 0 3 4 (-36373431030873) true).map Grid.toRows)
private def box30243_11_gram3_right : Option (Grid 12) := box30243_11_gram3_rightRows.map Grid.ofRows
private theorem box30243_11_gram3_right_eq : splitChild? row30243Orientation.signs box30243_11_gram3_run0 0 0 3 4 (-36373431030873) true = box30243_11_gram3_right := by decide +kernel

private def box30243_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram3_left.bind (run row30243Orientation.signs 11 0x43616431612064a861a8a186a1846084406384314031))).map Grid.toRows)
private def box30243_11_gram4_run0 : Option (Grid 12) := box30243_11_gram4_run0Rows.map Grid.ofRows
private theorem box30243_11_gram4_run0_eq : (box30243_11_gram3_left.bind (run row30243Orientation.signs 11 0x43616431612064a861a8a186a1846084406384314031)) = box30243_11_gram4_run0 := by decide +kernel

private theorem box30243_11_gram4_run : box30243_11_gram3_left.bind (run row30243Orientation.signs 11 0x43616431612064a861a8a186a1846084406384314031) = box30243_11_gram4_run0 :=
  box30243_11_gram4_run0_eq

def box30243_11_gram4 : Tree 12 := .close 11 0x43616431612064a861a8a186a1846084406384314031
private theorem box30243_11_gram4_checked : box30243_11_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box30243_11_gram4_run (by decide +kernel)

private def box30243_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram3_right.bind (run row30243Orientation.signs 21 0x615265424251653164315431215031646143506261526531612064a88453864365436043643154316120))).map Grid.toRows)
private def box30243_11_gram5_run0 : Option (Grid 12) := box30243_11_gram5_run0Rows.map Grid.ofRows
private theorem box30243_11_gram5_run0_eq : (box30243_11_gram3_right.bind (run row30243Orientation.signs 21 0x615265424251653164315431215031646143506261526531612064a88453864365436043643154316120)) = box30243_11_gram5_run0 := by decide +kernel

private theorem box30243_11_gram5_run : box30243_11_gram3_right.bind (run row30243Orientation.signs 21 0x615265424251653164315431215031646143506261526531612064a88453864365436043643154316120) = box30243_11_gram5_run0 :=
  box30243_11_gram5_run0_eq

def box30243_11_gram5 : Tree 12 := .close 21 0x615265424251653164315431215031646143506261526531612064a88453864365436043643154316120
private theorem box30243_11_gram5_checked : box30243_11_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram5_run (by decide +kernel)

def box30243_11_gram3 : Tree 12 := .split 23 0x6084406364a860848453648143818031217064bab497817574537153a681a1847483718384538153543140316130 3 4 (-36373431030873) box30243_11_gram4 box30243_11_gram5
private theorem box30243_11_gram3_checked : box30243_11_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram3_run box30243_11_gram3_left_eq box30243_11_gram3_right_eq box30243_11_gram4_checked box30243_11_gram5_checked

private def box30243_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram2_right.bind (run row30243Orientation.signs 13 0xa18686a4a684a184865364538143a68143816531843154316130))).map Grid.toRows)
private def box30243_11_gram6_run0 : Option (Grid 12) := box30243_11_gram6_run0Rows.map Grid.ofRows
private theorem box30243_11_gram6_run0_eq : (box30243_11_gram2_right.bind (run row30243Orientation.signs 13 0xa18686a4a684a184865364538143a68143816531843154316130)) = box30243_11_gram6_run0 := by decide +kernel

private theorem box30243_11_gram6_run : box30243_11_gram2_right.bind (run row30243Orientation.signs 13 0xa18686a4a684a184865364538143a68143816531843154316130) = box30243_11_gram6_run0 :=
  box30243_11_gram6_run0_eq

def box30243_11_gram6 : Tree 12 := .close 13 0xa18686a4a684a184865364538143a68143816531843154316130
private theorem box30243_11_gram6_checked : box30243_11_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram6_run (by decide +kernel)

def box30243_11_gram2 : Tree 12 := .split 5 0x31846430548384534031 1 3 (61379316150313) box30243_11_gram3 box30243_11_gram6
private theorem box30243_11_gram2_checked : box30243_11_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram2_run box30243_11_gram2_left_eq box30243_11_gram2_right_eq box30243_11_gram3_checked box30243_11_gram6_checked

private theorem box30243_11_gram7_run : box30243_11_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_11_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_11_gram1_right

private def box30243_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram1_right 0 0 1 3 (82842560680352) false).map Grid.toRows)
private def box30243_11_gram7_left : Option (Grid 12) := box30243_11_gram7_leftRows.map Grid.ofRows
private theorem box30243_11_gram7_left_eq : splitChild? row30243Orientation.signs box30243_11_gram1_right 0 0 1 3 (82842560680352) false = box30243_11_gram7_left := by decide +kernel

private def box30243_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram1_right 0 0 1 3 (82842560680352) true).map Grid.toRows)
private def box30243_11_gram7_right : Option (Grid 12) := box30243_11_gram7_rightRows.map Grid.ofRows
private theorem box30243_11_gram7_right_eq : splitChild? row30243Orientation.signs box30243_11_gram1_right 0 0 1 3 (82842560680352) true = box30243_11_gram7_right := by decide +kernel

private def box30243_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram7_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_11_gram8_run0 : Option (Grid 12) := box30243_11_gram8_run0Rows.map Grid.ofRows
private theorem box30243_11_gram8_run0_eq : (box30243_11_gram7_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_11_gram8_run0 := by decide +kernel

private theorem box30243_11_gram8_run : box30243_11_gram7_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_11_gram8_run0 :=
  box30243_11_gram8_run0_eq

private def box30243_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram8_run0 0 0 3 4 (31681022599312) false).map Grid.toRows)
private def box30243_11_gram8_left : Option (Grid 12) := box30243_11_gram8_leftRows.map Grid.ofRows
private theorem box30243_11_gram8_left_eq : splitChild? row30243Orientation.signs box30243_11_gram8_run0 0 0 3 4 (31681022599312) false = box30243_11_gram8_left := by decide +kernel

private def box30243_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram8_run0 0 0 3 4 (31681022599312) true).map Grid.toRows)
private def box30243_11_gram8_right : Option (Grid 12) := box30243_11_gram8_rightRows.map Grid.ofRows
private theorem box30243_11_gram8_right_eq : splitChild? row30243Orientation.signs box30243_11_gram8_run0 0 0 3 4 (31681022599312) true = box30243_11_gram8_right := by decide +kernel

private theorem box30243_11_gram9_run : box30243_11_gram8_left.bind (run row30243Orientation.signs 0 0x0) = box30243_11_gram8_left :=
  run_from_zero row30243Orientation.signs 0 box30243_11_gram8_left

private def box30243_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram8_left 0 0 1 3 (54169265542725) false).map Grid.toRows)
private def box30243_11_gram9_left : Option (Grid 12) := box30243_11_gram9_leftRows.map Grid.ofRows
private theorem box30243_11_gram9_left_eq : splitChild? row30243Orientation.signs box30243_11_gram8_left 0 0 1 3 (54169265542725) false = box30243_11_gram9_left := by decide +kernel

private def box30243_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram8_left 0 0 1 3 (54169265542725) true).map Grid.toRows)
private def box30243_11_gram9_right : Option (Grid 12) := box30243_11_gram9_rightRows.map Grid.ofRows
private theorem box30243_11_gram9_right_eq : splitChild? row30243Orientation.signs box30243_11_gram8_left 0 0 1 3 (54169265542725) true = box30243_11_gram9_right := by decide +kernel

private def box30243_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram9_left.bind (run row30243Orientation.signs 7 0x6430817591848453715340316130))).map Grid.toRows)
private def box30243_11_gram10_run0 : Option (Grid 12) := box30243_11_gram10_run0Rows.map Grid.ofRows
private theorem box30243_11_gram10_run0_eq : (box30243_11_gram9_left.bind (run row30243Orientation.signs 7 0x6430817591848453715340316130)) = box30243_11_gram10_run0 := by decide +kernel

private theorem box30243_11_gram10_run : box30243_11_gram9_left.bind (run row30243Orientation.signs 7 0x6430817591848453715340316130) = box30243_11_gram10_run0 :=
  box30243_11_gram10_run0_eq

private def box30243_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram10_run0 0 0 3 4 (14027013457072) false).map Grid.toRows)
private def box30243_11_gram10_left : Option (Grid 12) := box30243_11_gram10_leftRows.map Grid.ofRows
private theorem box30243_11_gram10_left_eq : splitChild? row30243Orientation.signs box30243_11_gram10_run0 0 0 3 4 (14027013457072) false = box30243_11_gram10_left := by decide +kernel

private def box30243_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram10_run0 0 0 3 4 (14027013457072) true).map Grid.toRows)
private def box30243_11_gram10_right : Option (Grid 12) := box30243_11_gram10_rightRows.map Grid.ofRows
private theorem box30243_11_gram10_right_eq : splitChild? row30243Orientation.signs box30243_11_gram10_run0 0 0 3 4 (14027013457072) true = box30243_11_gram10_right := by decide +kernel

private def box30243_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram10_left.bind (run row30243Orientation.signs 23 0x8130805380435043506260526543604364a8406360538643654364baa681b497a174845374535043643154314031))).map Grid.toRows)
private def box30243_11_gram11_run0 : Option (Grid 12) := box30243_11_gram11_run0Rows.map Grid.ofRows
private theorem box30243_11_gram11_run0_eq : (box30243_11_gram10_left.bind (run row30243Orientation.signs 23 0x8130805380435043506260526543604364a8406360538643654364baa681b497a174845374535043643154314031)) = box30243_11_gram11_run0 := by decide +kernel

private theorem box30243_11_gram11_run : box30243_11_gram10_left.bind (run row30243Orientation.signs 23 0x8130805380435043506260526543604364a8406360538643654364baa681b497a174845374535043643154314031) = box30243_11_gram11_run0 :=
  box30243_11_gram11_run0_eq

def box30243_11_gram11 : Tree 12 := .close 23 0x8130805380435043506260526543604364a8406360538643654364baa681b497a174845374535043643154314031
private theorem box30243_11_gram11_checked : box30243_11_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box30243_11_gram11_run (by decide +kernel)

private def box30243_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram10_right.bind (run row30243Orientation.signs 32 0xa354a5739381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a3549143938161a8a681a574a174a1547453605391435043938154314031))).map Grid.toRows)
private def box30243_11_gram12_run0 : Option (Grid 12) := box30243_11_gram12_run0Rows.map Grid.ofRows
private theorem box30243_11_gram12_run0_eq : (box30243_11_gram10_right.bind (run row30243Orientation.signs 32 0xa354a5739381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a3549143938161a8a681a574a174a1547453605391435043938154314031)) = box30243_11_gram12_run0 := by decide +kernel

private def box30243_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram12_run0.bind (run row30243Orientation.signs 18 0xa354a5739381a354a57391439381a354a57391439381a354a57391439381a354a5739143))).map Grid.toRows)
private def box30243_11_gram12_run32 : Option (Grid 12) := box30243_11_gram12_run32Rows.map Grid.ofRows
private theorem box30243_11_gram12_run32_eq : (box30243_11_gram12_run0.bind (run row30243Orientation.signs 18 0xa354a5739381a354a57391439381a354a57391439381a354a57391439381a354a5739143)) = box30243_11_gram12_run32 := by decide +kernel

private theorem box30243_11_gram12_run : box30243_11_gram10_right.bind (run row30243Orientation.signs 50 0xa354a5739381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a3549143938161a8a681a574a174a1547453605391435043938154314031) = box30243_11_gram12_run32 :=
  run_from_eq row30243Orientation.signs 32 18 0xa354a5739381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a3549143938161a8a681a574a174a1547453605391435043938154314031 box30243_11_gram12_run0_eq (box30243_11_gram12_run32_eq)

private def box30243_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram12_run32 0 0 1 3 (39832617973911) false).map Grid.toRows)
private def box30243_11_gram12_left : Option (Grid 12) := box30243_11_gram12_leftRows.map Grid.ofRows
private theorem box30243_11_gram12_left_eq : splitChild? row30243Orientation.signs box30243_11_gram12_run32 0 0 1 3 (39832617973911) false = box30243_11_gram12_left := by decide +kernel

private def box30243_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram12_run32 0 0 1 3 (39832617973911) true).map Grid.toRows)
private def box30243_11_gram12_right : Option (Grid 12) := box30243_11_gram12_rightRows.map Grid.ofRows
private theorem box30243_11_gram12_right_eq : splitChild? row30243Orientation.signs box30243_11_gram12_run32 0 0 1 3 (39832617973911) true = box30243_11_gram12_right := by decide +kernel

private def box30243_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram12_left.bind (run row30243Orientation.signs 32 0x9163615365429381643142314270612096ba64baa6b9a9b6325491436043a981a681968193816081704196312170421064ba61a8b4978175a174a15474537153654391439381863164315431803140316130))).map Grid.toRows)
private def box30243_11_gram13_run0 : Option (Grid 12) := box30243_11_gram13_run0Rows.map Grid.ofRows
private theorem box30243_11_gram13_run0_eq : (box30243_11_gram12_left.bind (run row30243Orientation.signs 32 0x9163615365429381643142314270612096ba64baa6b9a9b6325491436043a981a681968193816081704196312170421064ba61a8b4978175a174a15474537153654391439381863164315431803140316130)) = box30243_11_gram13_run0 := by decide +kernel

private def box30243_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram13_run0.bind (run row30243Orientation.signs 9 0x9163615365429381643142314270612096ba))).map Grid.toRows)
private def box30243_11_gram13_run32 : Option (Grid 12) := box30243_11_gram13_run32Rows.map Grid.ofRows
private theorem box30243_11_gram13_run32_eq : (box30243_11_gram13_run0.bind (run row30243Orientation.signs 9 0x9163615365429381643142314270612096ba)) = box30243_11_gram13_run32 := by decide +kernel

private theorem box30243_11_gram13_run : box30243_11_gram12_left.bind (run row30243Orientation.signs 41 0x9163615365429381643142314270612096ba64baa6b9a9b6325491436043a981a681968193816081704196312170421064ba61a8b4978175a174a15474537153654391439381863164315431803140316130) = box30243_11_gram13_run32 :=
  run_from_eq row30243Orientation.signs 32 9 0x9163615365429381643142314270612096ba64baa6b9a9b6325491436043a981a681968193816081704196312170421064ba61a8b4978175a174a15474537153654391439381863164315431803140316130 box30243_11_gram13_run0_eq (box30243_11_gram13_run32_eq)

def box30243_11_gram13 : Tree 12 := .close 41 0x9163615365429381643142314270612096ba64baa6b9a9b6325491436043a981a681968193816081704196312170421064ba61a8b4978175a174a15474537153654391439381863164315431803140316130
private theorem box30243_11_gram13_checked : box30243_11_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box30243_11_gram13_run (by decide +kernel)

private def box30243_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram12_right.bind (run row30243Orientation.signs 23 0x91a8a19891a7a197a9b6a18697858175a174a673967386737653715395439143a981768193819631653154316130))).map Grid.toRows)
private def box30243_11_gram14_run0 : Option (Grid 12) := box30243_11_gram14_run0Rows.map Grid.ofRows
private theorem box30243_11_gram14_run0_eq : (box30243_11_gram12_right.bind (run row30243Orientation.signs 23 0x91a8a19891a7a197a9b6a18697858175a174a673967386737653715395439143a981768193819631653154316130)) = box30243_11_gram14_run0 := by decide +kernel

private theorem box30243_11_gram14_run : box30243_11_gram12_right.bind (run row30243Orientation.signs 23 0x91a8a19891a7a197a9b6a18697858175a174a673967386737653715395439143a981768193819631653154316130) = box30243_11_gram14_run0 :=
  box30243_11_gram14_run0_eq

def box30243_11_gram14 : Tree 12 := .close 23 0x91a8a19891a7a197a9b6a18697858175a174a673967386737653715395439143a981768193819631653154316130
private theorem box30243_11_gram14_checked : box30243_11_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram14_run (by decide +kernel)

def box30243_11_gram12 : Tree 12 := .split 50 0xa354a5739381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a3549143938161a8a681a574a174a1547453605391435043938154314031 1 3 (39832617973911) box30243_11_gram13 box30243_11_gram14
private theorem box30243_11_gram12_checked : box30243_11_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box30243_11_gram12_run box30243_11_gram12_left_eq box30243_11_gram12_right_eq box30243_11_gram13_checked box30243_11_gram14_checked

def box30243_11_gram10 : Tree 12 := .split 7 0x6430817591848453715340316130 3 4 (14027013457072) box30243_11_gram11 box30243_11_gram12
private theorem box30243_11_gram10_checked : box30243_11_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram10_run box30243_11_gram10_left_eq box30243_11_gram10_right_eq box30243_11_gram11_checked box30243_11_gram12_checked

private def box30243_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram9_right.bind (run row30243Orientation.signs 31 0x64a774a676a4a673765374a17681a381a341653164316430613064bab497a1868175a18486538453745381537153615360535043a6816531543140316130))).map Grid.toRows)
private def box30243_11_gram15_run0 : Option (Grid 12) := box30243_11_gram15_run0Rows.map Grid.ofRows
private theorem box30243_11_gram15_run0_eq : (box30243_11_gram9_right.bind (run row30243Orientation.signs 31 0x64a774a676a4a673765374a17681a381a341653164316430613064bab497a1868175a18486538453745381537153615360535043a6816531543140316130)) = box30243_11_gram15_run0 := by decide +kernel

private theorem box30243_11_gram15_run : box30243_11_gram9_right.bind (run row30243Orientation.signs 31 0x64a774a676a4a673765374a17681a381a341653164316430613064bab497a1868175a18486538453745381537153615360535043a6816531543140316130) = box30243_11_gram15_run0 :=
  box30243_11_gram15_run0_eq

def box30243_11_gram15 : Tree 12 := .close 31 0x64a774a676a4a673765374a17681a381a341653164316430613064bab497a1868175a18486538453745381537153615360535043a6816531543140316130
private theorem box30243_11_gram15_checked : box30243_11_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram15_run (by decide +kernel)

def box30243_11_gram9 : Tree 12 := .split 0 0x0 1 3 (54169265542725) box30243_11_gram10 box30243_11_gram15
private theorem box30243_11_gram9_checked : box30243_11_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram9_run box30243_11_gram9_left_eq box30243_11_gram9_right_eq box30243_11_gram10_checked box30243_11_gram15_checked

private def box30243_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram8_right.bind (run row30243Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box30243_11_gram16_run0 : Option (Grid 12) := box30243_11_gram16_run0Rows.map Grid.ofRows
private theorem box30243_11_gram16_run0_eq : (box30243_11_gram8_right.bind (run row30243Orientation.signs 2 0x64304031)) = box30243_11_gram16_run0 := by decide +kernel

private theorem box30243_11_gram16_run : box30243_11_gram8_right.bind (run row30243Orientation.signs 2 0x64304031) = box30243_11_gram16_run0 :=
  box30243_11_gram16_run0_eq

private def box30243_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram16_run0 0 0 1 3 (54169265542725) false).map Grid.toRows)
private def box30243_11_gram16_left : Option (Grid 12) := box30243_11_gram16_leftRows.map Grid.ofRows
private theorem box30243_11_gram16_left_eq : splitChild? row30243Orientation.signs box30243_11_gram16_run0 0 0 1 3 (54169265542725) false = box30243_11_gram16_left := by decide +kernel

private def box30243_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram16_run0 0 0 1 3 (54169265542725) true).map Grid.toRows)
private def box30243_11_gram16_right : Option (Grid 12) := box30243_11_gram16_rightRows.map Grid.ofRows
private theorem box30243_11_gram16_right_eq : splitChild? row30243Orientation.signs box30243_11_gram16_run0 0 0 1 3 (54169265542725) true = box30243_11_gram16_right := by decide +kernel

private def box30243_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram16_left.bind (run row30243Orientation.signs 6 0x217064308175918471534031))).map Grid.toRows)
private def box30243_11_gram17_run0 : Option (Grid 12) := box30243_11_gram17_run0Rows.map Grid.ofRows
private theorem box30243_11_gram17_run0_eq : (box30243_11_gram16_left.bind (run row30243Orientation.signs 6 0x217064308175918471534031)) = box30243_11_gram17_run0 := by decide +kernel

private theorem box30243_11_gram17_run : box30243_11_gram16_left.bind (run row30243Orientation.signs 6 0x217064308175918471534031) = box30243_11_gram17_run0 :=
  box30243_11_gram17_run0_eq

private def box30243_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram17_run0 0 0 3 4 (49335031741551) false).map Grid.toRows)
private def box30243_11_gram17_left : Option (Grid 12) := box30243_11_gram17_leftRows.map Grid.ofRows
private theorem box30243_11_gram17_left_eq : splitChild? row30243Orientation.signs box30243_11_gram17_run0 0 0 3 4 (49335031741551) false = box30243_11_gram17_left := by decide +kernel

private def box30243_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram17_run0 0 0 3 4 (49335031741551) true).map Grid.toRows)
private def box30243_11_gram17_right : Option (Grid 12) := box30243_11_gram17_rightRows.map Grid.ofRows
private theorem box30243_11_gram17_right_eq : splitChild? row30243Orientation.signs box30243_11_gram17_run0 0 0 3 4 (49335031741551) true = box30243_11_gram17_right := by decide +kernel

private def box30243_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram17_left.bind (run row30243Orientation.signs 24 0x914393819143938191439381914393819143938191439381a35491439381a574a1747453605391435043938154314031))).map Grid.toRows)
private def box30243_11_gram18_run0 : Option (Grid 12) := box30243_11_gram18_run0Rows.map Grid.ofRows
private theorem box30243_11_gram18_run0_eq : (box30243_11_gram17_left.bind (run row30243Orientation.signs 24 0x914393819143938191439381914393819143938191439381a35491439381a574a1747453605391435043938154314031)) = box30243_11_gram18_run0 := by decide +kernel

private theorem box30243_11_gram18_run : box30243_11_gram17_left.bind (run row30243Orientation.signs 24 0x914393819143938191439381914393819143938191439381a35491439381a574a1747453605391435043938154314031) = box30243_11_gram18_run0 :=
  box30243_11_gram18_run0_eq

private def box30243_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram18_run0 0 0 1 3 (39832617973911) false).map Grid.toRows)
private def box30243_11_gram18_left : Option (Grid 12) := box30243_11_gram18_leftRows.map Grid.ofRows
private theorem box30243_11_gram18_left_eq : splitChild? row30243Orientation.signs box30243_11_gram18_run0 0 0 1 3 (39832617973911) false = box30243_11_gram18_left := by decide +kernel

private def box30243_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram18_run0 0 0 1 3 (39832617973911) true).map Grid.toRows)
private def box30243_11_gram18_right : Option (Grid 12) := box30243_11_gram18_rightRows.map Grid.ofRows
private theorem box30243_11_gram18_right_eq : splitChild? row30243Orientation.signs box30243_11_gram18_run0 0 0 1 3 (39832617973911) true = box30243_11_gram18_right := by decide +kernel

private def box30243_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram18_left.bind (run row30243Orientation.signs 32 0xa9b6a654a973a573645365429781938196316431427096ba64baa6b9a9b6a3547093a973654391439781a68193819081a341963186314210b4a861a88175a574a174a3548453745371539143a681938186315431803140316130))).map Grid.toRows)
private def box30243_11_gram19_run0 : Option (Grid 12) := box30243_11_gram19_run0Rows.map Grid.ofRows
private theorem box30243_11_gram19_run0_eq : (box30243_11_gram18_left.bind (run row30243Orientation.signs 32 0xa9b6a654a973a573645365429781938196316431427096ba64baa6b9a9b6a3547093a973654391439781a68193819081a341963186314210b4a861a88175a574a174a3548453745371539143a681938186315431803140316130)) = box30243_11_gram19_run0 := by decide +kernel

private def box30243_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram19_run0.bind (run row30243Orientation.signs 13 0xa9b6a654a973a573645365429781938196316431427096ba64ba))).map Grid.toRows)
private def box30243_11_gram19_run32 : Option (Grid 12) := box30243_11_gram19_run32Rows.map Grid.ofRows
private theorem box30243_11_gram19_run32_eq : (box30243_11_gram19_run0.bind (run row30243Orientation.signs 13 0xa9b6a654a973a573645365429781938196316431427096ba64ba)) = box30243_11_gram19_run32 := by decide +kernel

private theorem box30243_11_gram19_run : box30243_11_gram18_left.bind (run row30243Orientation.signs 45 0xa9b6a654a973a573645365429781938196316431427096ba64baa6b9a9b6a3547093a973654391439781a68193819081a341963186314210b4a861a88175a574a174a3548453745371539143a681938186315431803140316130) = box30243_11_gram19_run32 :=
  run_from_eq row30243Orientation.signs 32 13 0xa9b6a654a973a573645365429781938196316431427096ba64baa6b9a9b6a3547093a973654391439781a68193819081a341963186314210b4a861a88175a574a174a3548453745371539143a681938186315431803140316130 box30243_11_gram19_run0_eq (box30243_11_gram19_run32_eq)

def box30243_11_gram19 : Tree 12 := .close 45 0xa9b6a654a973a573645365429781938196316431427096ba64baa6b9a9b6a3547093a973654391439781a68193819081a341963186314210b4a861a88175a574a174a3548453745371539143a681938186315431803140316130
private theorem box30243_11_gram19_checked : box30243_11_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box30243_11_gram19_run (by decide +kernel)

private def box30243_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram18_right.bind (run row30243Orientation.signs 13 0x64baa6b9b4a9a9b6a673967376537643a9819381653164316130))).map Grid.toRows)
private def box30243_11_gram20_run0 : Option (Grid 12) := box30243_11_gram20_run0Rows.map Grid.ofRows
private theorem box30243_11_gram20_run0_eq : (box30243_11_gram18_right.bind (run row30243Orientation.signs 13 0x64baa6b9b4a9a9b6a673967376537643a9819381653164316130)) = box30243_11_gram20_run0 := by decide +kernel

private theorem box30243_11_gram20_run : box30243_11_gram18_right.bind (run row30243Orientation.signs 13 0x64baa6b9b4a9a9b6a673967376537643a9819381653164316130) = box30243_11_gram20_run0 :=
  box30243_11_gram20_run0_eq

def box30243_11_gram20 : Tree 12 := .close 13 0x64baa6b9b4a9a9b6a673967376537643a9819381653164316130
private theorem box30243_11_gram20_checked : box30243_11_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram20_run (by decide +kernel)

def box30243_11_gram18 : Tree 12 := .split 24 0x914393819143938191439381914393819143938191439381a35491439381a574a1747453605391435043938154314031 1 3 (39832617973911) box30243_11_gram19 box30243_11_gram20
private theorem box30243_11_gram18_checked : box30243_11_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram18_run box30243_11_gram18_left_eq box30243_11_gram18_right_eq box30243_11_gram19_checked box30243_11_gram20_checked

private def box30243_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram17_right.bind (run row30243Orientation.signs 21 0xa98191439381914393819143938191439381a35491439381a574a1747453605391435043938154314031))).map Grid.toRows)
private def box30243_11_gram21_run0 : Option (Grid 12) := box30243_11_gram21_run0Rows.map Grid.ofRows
private theorem box30243_11_gram21_run0_eq : (box30243_11_gram17_right.bind (run row30243Orientation.signs 21 0xa98191439381914393819143938191439381a35491439381a574a1747453605391435043938154314031)) = box30243_11_gram21_run0 := by decide +kernel

private theorem box30243_11_gram21_run : box30243_11_gram17_right.bind (run row30243Orientation.signs 21 0xa98191439381914393819143938191439381a35491439381a574a1747453605391435043938154314031) = box30243_11_gram21_run0 :=
  box30243_11_gram21_run0_eq

private def box30243_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram21_run0 0 0 1 3 (39832617973911) false).map Grid.toRows)
private def box30243_11_gram21_left : Option (Grid 12) := box30243_11_gram21_leftRows.map Grid.ofRows
private theorem box30243_11_gram21_left_eq : splitChild? row30243Orientation.signs box30243_11_gram21_run0 0 0 1 3 (39832617973911) false = box30243_11_gram21_left := by decide +kernel

private def box30243_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram21_run0 0 0 1 3 (39832617973911) true).map Grid.toRows)
private def box30243_11_gram21_right : Option (Grid 12) := box30243_11_gram21_rightRows.map Grid.ofRows
private theorem box30243_11_gram21_right_eq : splitChild? row30243Orientation.signs box30243_11_gram21_run0 0 0 1 3 (39832617973911) true = box30243_11_gram21_right := by decide +kernel

private def box30243_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram21_left.bind (run row30243Orientation.signs 32 0xa673765376436543654265316431427064baa6b9b4a961a8a9b6963196baa6b9a9b6a394a984a9747093a97384919781a6819381a3419631863142108175a174845374537153914390439381543140316130))).map Grid.toRows)
private def box30243_11_gram22_run0 : Option (Grid 12) := box30243_11_gram22_run0Rows.map Grid.ofRows
private theorem box30243_11_gram22_run0_eq : (box30243_11_gram21_left.bind (run row30243Orientation.signs 32 0xa673765376436543654265316431427064baa6b9b4a961a8a9b6963196baa6b9a9b6a394a984a9747093a97384919781a6819381a3419631863142108175a174845374537153914390439381543140316130)) = box30243_11_gram22_run0 := by decide +kernel

private def box30243_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram22_run0.bind (run row30243Orientation.signs 9 0xa673765376436543654265316431427064ba))).map Grid.toRows)
private def box30243_11_gram22_run32 : Option (Grid 12) := box30243_11_gram22_run32Rows.map Grid.ofRows
private theorem box30243_11_gram22_run32_eq : (box30243_11_gram22_run0.bind (run row30243Orientation.signs 9 0xa673765376436543654265316431427064ba)) = box30243_11_gram22_run32 := by decide +kernel

private theorem box30243_11_gram22_run : box30243_11_gram21_left.bind (run row30243Orientation.signs 41 0xa673765376436543654265316431427064baa6b9b4a961a8a9b6963196baa6b9a9b6a394a984a9747093a97384919781a6819381a3419631863142108175a174845374537153914390439381543140316130) = box30243_11_gram22_run32 :=
  run_from_eq row30243Orientation.signs 32 9 0xa673765376436543654265316431427064baa6b9b4a961a8a9b6963196baa6b9a9b6a394a984a9747093a97384919781a6819381a3419631863142108175a174845374537153914390439381543140316130 box30243_11_gram22_run0_eq (box30243_11_gram22_run32_eq)

def box30243_11_gram22 : Tree 12 := .close 41 0xa673765376436543654265316431427064baa6b9b4a961a8a9b6963196baa6b9a9b6a394a984a9747093a97384919781a6819381a3419631863142108175a174845374537153914390439381543140316130
private theorem box30243_11_gram22_checked : box30243_11_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box30243_11_gram22_run (by decide +kernel)

private def box30243_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram21_right.bind (run row30243Orientation.signs 25 0x76a476536543a68165316431613064baa6b9b4a9a9b6a6739673867376537453615376439381608165316431543180316130))).map Grid.toRows)
private def box30243_11_gram23_run0 : Option (Grid 12) := box30243_11_gram23_run0Rows.map Grid.ofRows
private theorem box30243_11_gram23_run0_eq : (box30243_11_gram21_right.bind (run row30243Orientation.signs 25 0x76a476536543a68165316431613064baa6b9b4a9a9b6a6739673867376537453615376439381608165316431543180316130)) = box30243_11_gram23_run0 := by decide +kernel

private theorem box30243_11_gram23_run : box30243_11_gram21_right.bind (run row30243Orientation.signs 25 0x76a476536543a68165316431613064baa6b9b4a9a9b6a6739673867376537453615376439381608165316431543180316130) = box30243_11_gram23_run0 :=
  box30243_11_gram23_run0_eq

def box30243_11_gram23 : Tree 12 := .close 25 0x76a476536543a68165316431613064baa6b9b4a9a9b6a6739673867376537453615376439381608165316431543180316130
private theorem box30243_11_gram23_checked : box30243_11_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram23_run (by decide +kernel)

def box30243_11_gram21 : Tree 12 := .split 21 0xa98191439381914393819143938191439381a35491439381a574a1747453605391435043938154314031 1 3 (39832617973911) box30243_11_gram22 box30243_11_gram23
private theorem box30243_11_gram21_checked : box30243_11_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box30243_11_gram21_run box30243_11_gram21_left_eq box30243_11_gram21_right_eq box30243_11_gram22_checked box30243_11_gram23_checked

def box30243_11_gram17 : Tree 12 := .split 6 0x217064308175918471534031 3 4 (49335031741551) box30243_11_gram18 box30243_11_gram21
private theorem box30243_11_gram17_checked : box30243_11_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram17_run box30243_11_gram17_left_eq box30243_11_gram17_right_eq box30243_11_gram18_checked box30243_11_gram21_checked

private def box30243_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram16_right.bind (run row30243Orientation.signs 21 0xb7a6a673a341a1868673807370637653a681768165316130b49781757153615360535043543180314031))).map Grid.toRows)
private def box30243_11_gram24_run0 : Option (Grid 12) := box30243_11_gram24_run0Rows.map Grid.ofRows
private theorem box30243_11_gram24_run0_eq : (box30243_11_gram16_right.bind (run row30243Orientation.signs 21 0xb7a6a673a341a1868673807370637653a681768165316130b49781757153615360535043543180314031)) = box30243_11_gram24_run0 := by decide +kernel

private theorem box30243_11_gram24_run : box30243_11_gram16_right.bind (run row30243Orientation.signs 21 0xb7a6a673a341a1868673807370637653a681768165316130b49781757153615360535043543180314031) = box30243_11_gram24_run0 :=
  box30243_11_gram24_run0_eq

private def box30243_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram24_run0 0 0 3 4 (49335031741551) false).map Grid.toRows)
private def box30243_11_gram24_left : Option (Grid 12) := box30243_11_gram24_leftRows.map Grid.ofRows
private theorem box30243_11_gram24_left_eq : splitChild? row30243Orientation.signs box30243_11_gram24_run0 0 0 3 4 (49335031741551) false = box30243_11_gram24_left := by decide +kernel

private def box30243_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_11_gram24_run0 0 0 3 4 (49335031741551) true).map Grid.toRows)
private def box30243_11_gram24_right : Option (Grid 12) := box30243_11_gram24_rightRows.map Grid.ofRows
private theorem box30243_11_gram24_right_eq : splitChild? row30243Orientation.signs box30243_11_gram24_run0 0 0 3 4 (49335031741551) true = box30243_11_gram24_right := by decide +kernel

private def box30243_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram24_left.bind (run row30243Orientation.signs 13 0x76a4745364315431613064a7317571a4a174a6737453a3415431))).map Grid.toRows)
private def box30243_11_gram25_run0 : Option (Grid 12) := box30243_11_gram25_run0Rows.map Grid.ofRows
private theorem box30243_11_gram25_run0_eq : (box30243_11_gram24_left.bind (run row30243Orientation.signs 13 0x76a4745364315431613064a7317571a4a174a6737453a3415431)) = box30243_11_gram25_run0 := by decide +kernel

private theorem box30243_11_gram25_run : box30243_11_gram24_left.bind (run row30243Orientation.signs 13 0x76a4745364315431613064a7317571a4a174a6737453a3415431) = box30243_11_gram25_run0 :=
  box30243_11_gram25_run0_eq

def box30243_11_gram25 : Tree 12 := .close 13 0x76a4745364315431613064a7317571a4a174a6737453a3415431
private theorem box30243_11_gram25_checked : box30243_11_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box30243_11_gram25_run (by decide +kernel)

private def box30243_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram24_right.bind (run row30243Orientation.signs 32 0x64b9b4a9b498a9b6b896a67384539681b8615461a341a97096ba64baa9b6a186a086b476b1a4a6739673914390436043a981968193819081a341a04164baa186b4769184a174a673845374536453a341643154314031))).map Grid.toRows)
private def box30243_11_gram26_run0 : Option (Grid 12) := box30243_11_gram26_run0Rows.map Grid.ofRows
private theorem box30243_11_gram26_run0_eq : (box30243_11_gram24_right.bind (run row30243Orientation.signs 32 0x64b9b4a9b498a9b6b896a67384539681b8615461a341a97096ba64baa9b6a186a086b476b1a4a6739673914390436043a981968193819081a341a04164baa186b4769184a174a673845374536453a341643154314031)) = box30243_11_gram26_run0 := by decide +kernel

private def box30243_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram26_run0.bind (run row30243Orientation.signs 11 0x64b9b4a9b498a9b6b896a67384539681b8615461a341))).map Grid.toRows)
private def box30243_11_gram26_run32 : Option (Grid 12) := box30243_11_gram26_run32Rows.map Grid.ofRows
private theorem box30243_11_gram26_run32_eq : (box30243_11_gram26_run0.bind (run row30243Orientation.signs 11 0x64b9b4a9b498a9b6b896a67384539681b8615461a341)) = box30243_11_gram26_run32 := by decide +kernel

private theorem box30243_11_gram26_run : box30243_11_gram24_right.bind (run row30243Orientation.signs 43 0x64b9b4a9b498a9b6b896a67384539681b8615461a341a97096ba64baa9b6a186a086b476b1a4a6739673914390436043a981968193819081a341a04164baa186b4769184a174a673845374536453a341643154314031) = box30243_11_gram26_run32 :=
  run_from_eq row30243Orientation.signs 32 11 0x64b9b4a9b498a9b6b896a67384539681b8615461a341a97096ba64baa9b6a186a086b476b1a4a6739673914390436043a981968193819081a341a04164baa186b4769184a174a673845374536453a341643154314031 box30243_11_gram26_run0_eq (box30243_11_gram26_run32_eq)

def box30243_11_gram26 : Tree 12 := .close 43 0x64b9b4a9b498a9b6b896a67384539681b8615461a341a97096ba64baa9b6a186a086b476b1a4a6739673914390436043a981968193819081a341a04164baa186b4769184a174a673845374536453a341643154314031
private theorem box30243_11_gram26_checked : box30243_11_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram26_run (by decide +kernel)

def box30243_11_gram24 : Tree 12 := .split 21 0xb7a6a673a341a1868673807370637653a681768165316130b49781757153615360535043543180314031 3 4 (49335031741551) box30243_11_gram25 box30243_11_gram26
private theorem box30243_11_gram24_checked : box30243_11_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box30243_11_gram24_run box30243_11_gram24_left_eq box30243_11_gram24_right_eq box30243_11_gram25_checked box30243_11_gram26_checked

def box30243_11_gram16 : Tree 12 := .split 2 0x64304031 1 3 (54169265542725) box30243_11_gram17 box30243_11_gram24
private theorem box30243_11_gram16_checked : box30243_11_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box30243_11_gram16_run box30243_11_gram16_left_eq box30243_11_gram16_right_eq box30243_11_gram17_checked box30243_11_gram24_checked

def box30243_11_gram8 : Tree 12 := .split 1 0x7183 3 4 (31681022599312) box30243_11_gram9 box30243_11_gram16
private theorem box30243_11_gram8_checked : box30243_11_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram8_run box30243_11_gram8_left_eq box30243_11_gram8_right_eq box30243_11_gram9_checked box30243_11_gram16_checked

private def box30243_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_11_gram7_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210))).map Grid.toRows)
private def box30243_11_gram27_run0 : Option (Grid 12) := box30243_11_gram27_run0Rows.map Grid.ofRows
private theorem box30243_11_gram27_run0_eq : (box30243_11_gram7_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210)) = box30243_11_gram27_run0 := by decide +kernel

private theorem box30243_11_gram27_run : box30243_11_gram7_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210) = box30243_11_gram27_run0 :=
  box30243_11_gram27_run0_eq

def box30243_11_gram27 : Tree 12 := .close 7 0x6130316561536032653161303210
private theorem box30243_11_gram27_checked : box30243_11_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_11_gram27_run (by decide +kernel)

def box30243_11_gram7 : Tree 12 := .split 0 0x0 1 3 (82842560680352) box30243_11_gram8 box30243_11_gram27
private theorem box30243_11_gram7_checked : box30243_11_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_11_gram7_run box30243_11_gram7_left_eq box30243_11_gram7_right_eq box30243_11_gram8_checked box30243_11_gram27_checked

def box30243_11_gram1 : Tree 12 := .split 0 0x0 3 4 (-3626995685167) box30243_11_gram2 box30243_11_gram7
theorem box30243_11_gram1_checked : box30243_11_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_11_gram1_run box30243_11_gram1_left_eq box30243_11_gram1_right_eq box30243_11_gram2_checked box30243_11_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
