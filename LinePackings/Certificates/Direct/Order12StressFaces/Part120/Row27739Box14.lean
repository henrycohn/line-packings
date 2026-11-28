module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27739_14_start : Option (Grid 12) := box27739_14_startRows.map Grid.ofRows
private theorem box27739_14_start_eq : (some (angleStart row27739Pattern row27739Cuts (208959985835573, 209329421742506))) = box27739_14_start := by decide +kernel

private def box27739_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_start.bind (run row27739Orientation.signs 6 0x3210b1848571847143718541))).map Grid.toRows)
private def box27739_14_gram0_run0 : Option (Grid 12) := box27739_14_gram0_run0Rows.map Grid.ofRows
private theorem box27739_14_gram0_run0_eq : (box27739_14_start.bind (run row27739Orientation.signs 6 0x3210b1848571847143718541)) = box27739_14_gram0_run0 := by decide +kernel

private theorem box27739_14_gram0_run : box27739_14_start.bind (run row27739Orientation.signs 6 0x3210b1848571847143718541) = box27739_14_gram0_run0 :=
  box27739_14_gram0_run0_eq

private def box27739_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram0_run0 0 0 0 7 (94065559810084) false).map Grid.toRows)
private def box27739_14_gram0_left : Option (Grid 12) := box27739_14_gram0_leftRows.map Grid.ofRows
private theorem box27739_14_gram0_left_eq : splitChild? row27739Orientation.signs box27739_14_gram0_run0 0 0 0 7 (94065559810084) false = box27739_14_gram0_left := by decide +kernel

private def box27739_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram0_run0 0 0 0 7 (94065559810084) true).map Grid.toRows)
private def box27739_14_gram0_right : Option (Grid 12) := box27739_14_gram0_rightRows.map Grid.ofRows
private theorem box27739_14_gram0_right_eq : splitChild? row27739Orientation.signs box27739_14_gram0_run0 0 0 0 7 (94065559810084) true = box27739_14_gram0_right := by decide +kernel

private def box27739_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram0_left.bind (run row27739Orientation.signs 32 0x6497b397b296b284645392539053b642437182714271705140517621502132704350974095402130731053103210b296b284645392539053b64243718271427170514051502132704350954021307310531032106497b296b28482714271705140517621502132709740213073103210645392539053b643b28143718271705140515021b2903270b1402130731053103210b084b0836173807376536453925380717051405150213270217073105310b39761524371705152715071425121303210507470544071502132704350213073103210705450212130407132707310))).map Grid.toRows)
private def box27739_14_gram1_run0 : Option (Grid 12) := box27739_14_gram1_run0Rows.map Grid.ofRows
private theorem box27739_14_gram1_run0_eq : (box27739_14_gram0_left.bind (run row27739Orientation.signs 32 0x6497b397b296b284645392539053b642437182714271705140517621502132704350974095402130731053103210b296b284645392539053b64243718271427170514051502132704350954021307310531032106497b296b28482714271705140517621502132709740213073103210645392539053b643b28143718271705140515021b2903270b1402130731053103210b084b0836173807376536453925380717051405150213270217073105310b39761524371705152715071425121303210507470544071502132704350213073103210705450212130407132707310)) = box27739_14_gram1_run0 := by decide +kernel

private def box27739_14_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram1_run0.bind (run row27739Orientation.signs 32 0x6497b397b296b284645392539053b642437182714271705140517621502132704350974095402130731053103210b296b284645392539053b64243718271427170514051502132704350954021307310531032106497b296b28482714271705140517621502132709740213073103210645392539053b643b28143718271705140515021b2903270b1402130731053103210b084b08361738073765364539253))).map Grid.toRows)
private def box27739_14_gram1_run32 : Option (Grid 12) := box27739_14_gram1_run32Rows.map Grid.ofRows
private theorem box27739_14_gram1_run32_eq : (box27739_14_gram1_run0.bind (run row27739Orientation.signs 32 0x6497b397b296b284645392539053b642437182714271705140517621502132704350974095402130731053103210b296b284645392539053b64243718271427170514051502132704350954021307310531032106497b296b28482714271705140517621502132709740213073103210645392539053b643b28143718271705140515021b2903270b1402130731053103210b084b08361738073765364539253)) = box27739_14_gram1_run32 := by decide +kernel

private def box27739_14_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram1_run32.bind (run row27739Orientation.signs 32 0x6497b397b296b284645392539053b642437182714271705140517621502132704350974095402130731053103210b296b284645392539053b64243718271427170514051502132704350954021307310531032106497b296b284827142717051))).map Grid.toRows)
private def box27739_14_gram1_run64 : Option (Grid 12) := box27739_14_gram1_run64Rows.map Grid.ofRows
private theorem box27739_14_gram1_run64_eq : (box27739_14_gram1_run32.bind (run row27739Orientation.signs 32 0x6497b397b296b284645392539053b642437182714271705140517621502132704350974095402130731053103210b296b284645392539053b64243718271427170514051502132704350954021307310531032106497b296b284827142717051)) = box27739_14_gram1_run64 := by decide +kernel

private def box27739_14_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram1_run64.bind (run row27739Orientation.signs 16 0x6497b397b296b284645392539053b64243718271427170514051762150213270))).map Grid.toRows)
private def box27739_14_gram1_run96 : Option (Grid 12) := box27739_14_gram1_run96Rows.map Grid.ofRows
private theorem box27739_14_gram1_run96_eq : (box27739_14_gram1_run64.bind (run row27739Orientation.signs 16 0x6497b397b296b284645392539053b64243718271427170514051762150213270)) = box27739_14_gram1_run96 := by decide +kernel

private theorem box27739_14_gram1_run : box27739_14_gram0_left.bind (run row27739Orientation.signs 112 0x6497b397b296b284645392539053b642437182714271705140517621502132704350974095402130731053103210b296b284645392539053b64243718271427170514051502132704350954021307310531032106497b296b28482714271705140517621502132709740213073103210645392539053b643b28143718271705140515021b2903270b1402130731053103210b084b0836173807376536453925380717051405150213270217073105310b39761524371705152715071425121303210507470544071502132704350213073103210705450212130407132707310) = box27739_14_gram1_run96 :=
  run_from_eq row27739Orientation.signs 32 80 0x6497b397b296b284645392539053b642437182714271705140517621502132704350974095402130731053103210b296b284645392539053b64243718271427170514051502132704350954021307310531032106497b296b28482714271705140517621502132709740213073103210645392539053b643b28143718271705140515021b2903270b1402130731053103210b084b0836173807376536453925380717051405150213270217073105310b39761524371705152715071425121303210507470544071502132704350213073103210705450212130407132707310 box27739_14_gram1_run0_eq (run_from_eq row27739Orientation.signs 32 48 0x6497b397b296b284645392539053b642437182714271705140517621502132704350974095402130731053103210b296b284645392539053b64243718271427170514051502132704350954021307310531032106497b296b28482714271705140517621502132709740213073103210645392539053b643b28143718271705140515021b2903270b1402130731053103210b084b08361738073765364539253 box27739_14_gram1_run32_eq (run_from_eq row27739Orientation.signs 32 16 0x6497b397b296b284645392539053b642437182714271705140517621502132704350974095402130731053103210b296b284645392539053b64243718271427170514051502132704350954021307310531032106497b296b284827142717051 box27739_14_gram1_run64_eq (box27739_14_gram1_run96_eq)))

private def box27739_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram1_run96 0 0 0 7 (80649545737856) false).map Grid.toRows)
private def box27739_14_gram1_left : Option (Grid 12) := box27739_14_gram1_leftRows.map Grid.ofRows
private theorem box27739_14_gram1_left_eq : splitChild? row27739Orientation.signs box27739_14_gram1_run96 0 0 0 7 (80649545737856) false = box27739_14_gram1_left := by decide +kernel

private def box27739_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram1_run96 0 0 0 7 (80649545737856) true).map Grid.toRows)
private def box27739_14_gram1_right : Option (Grid 12) := box27739_14_gram1_rightRows.map Grid.ofRows
private theorem box27739_14_gram1_right_eq : splitChild? row27739Orientation.signs box27739_14_gram1_run96 0 0 0 7 (80649545737856) true = box27739_14_gram1_right := by decide +kernel

private def box27739_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram1_left.bind (run row27739Orientation.signs 4 0x7031732073103210))).map Grid.toRows)
private def box27739_14_gram2_run0 : Option (Grid 12) := box27739_14_gram2_run0Rows.map Grid.ofRows
private theorem box27739_14_gram2_run0_eq : (box27739_14_gram1_left.bind (run row27739Orientation.signs 4 0x7031732073103210)) = box27739_14_gram2_run0 := by decide +kernel

private theorem box27739_14_gram2_run : box27739_14_gram1_left.bind (run row27739Orientation.signs 4 0x7031732073103210) = box27739_14_gram2_run0 :=
  box27739_14_gram2_run0_eq

def box27739_14_gram2 : Tree 12 := .close 4 0x7031732073103210
private theorem box27739_14_gram2_checked : box27739_14_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box27739_14_gram2_run (by decide +kernel)

private def box27739_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram1_right.bind (run row27739Orientation.signs 32 0xb281827121b8b187b29682b4b1848174925384b2b482b2818471827152714271b721954021303210b296b18492539053b152b6428132847182715271427140519540b140213053103210b296b284b084b5938073925390536452b642813282715271427150714071327021709540731053103210))).map Grid.toRows)
private def box27739_14_gram3_run0 : Option (Grid 12) := box27739_14_gram3_run0Rows.map Grid.ofRows
private theorem box27739_14_gram3_run0_eq : (box27739_14_gram1_right.bind (run row27739Orientation.signs 32 0xb281827121b8b187b29682b4b1848174925384b2b482b2818471827152714271b721954021303210b296b18492539053b152b6428132847182715271427140519540b140213053103210b296b284b084b5938073925390536452b642813282715271427150714071327021709540731053103210)) = box27739_14_gram3_run0 := by decide +kernel

private def box27739_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram3_run0.bind (run row27739Orientation.signs 26 0xb281827121b8b187b29682b4b1848174925384b2b482b2818471827152714271b721954021303210b296b18492539053b152b642))).map Grid.toRows)
private def box27739_14_gram3_run32 : Option (Grid 12) := box27739_14_gram3_run32Rows.map Grid.ofRows
private theorem box27739_14_gram3_run32_eq : (box27739_14_gram3_run0.bind (run row27739Orientation.signs 26 0xb281827121b8b187b29682b4b1848174925384b2b482b2818471827152714271b721954021303210b296b18492539053b152b642)) = box27739_14_gram3_run32 := by decide +kernel

private theorem box27739_14_gram3_run : box27739_14_gram1_right.bind (run row27739Orientation.signs 58 0xb281827121b8b187b29682b4b1848174925384b2b482b2818471827152714271b721954021303210b296b18492539053b152b6428132847182715271427140519540b140213053103210b296b284b084b5938073925390536452b642813282715271427150714071327021709540731053103210) = box27739_14_gram3_run32 :=
  run_from_eq row27739Orientation.signs 32 26 0xb281827121b8b187b29682b4b1848174925384b2b482b2818471827152714271b721954021303210b296b18492539053b152b6428132847182715271427140519540b140213053103210b296b284b084b5938073925390536452b642813282715271427150714071327021709540731053103210 box27739_14_gram3_run0_eq (box27739_14_gram3_run32_eq)

def box27739_14_gram3 : Tree 12 := .close 58 0xb281827121b8b187b29682b4b1848174925384b2b482b2818471827152714271b721954021303210b296b18492539053b152b6428132847182715271427140519540b140213053103210b296b284b084b5938073925390536452b642813282715271427150714071327021709540731053103210
private theorem box27739_14_gram3_checked : box27739_14_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27739_14_gram3_run (by decide +kernel)

def box27739_14_gram1 : Tree 12 := .split 112 0x6497b397b296b284645392539053b642437182714271705140517621502132704350974095402130731053103210b296b284645392539053b64243718271427170514051502132704350954021307310531032106497b296b28482714271705140517621502132709740213073103210645392539053b643b28143718271705140515021b2903270b1402130731053103210b084b0836173807376536453925380717051405150213270217073105310b39761524371705152715071425121303210507470544071502132704350213073103210705450212130407132707310 0 7 (80649545737856) box27739_14_gram2 box27739_14_gram3
private theorem box27739_14_gram1_checked : box27739_14_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27739_14_gram1_run box27739_14_gram1_left_eq box27739_14_gram1_right_eq box27739_14_gram2_checked box27739_14_gram3_checked

private def box27739_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram0_right.bind (run row27739Orientation.signs 7 0xb384705476534031435080715071))).map Grid.toRows)
private def box27739_14_gram4_run0 : Option (Grid 12) := box27739_14_gram4_run0Rows.map Grid.ofRows
private theorem box27739_14_gram4_run0_eq : (box27739_14_gram0_right.bind (run row27739Orientation.signs 7 0xb384705476534031435080715071)) = box27739_14_gram4_run0 := by decide +kernel

private theorem box27739_14_gram4_run : box27739_14_gram0_right.bind (run row27739Orientation.signs 7 0xb384705476534031435080715071) = box27739_14_gram4_run0 :=
  box27739_14_gram4_run0_eq

private def box27739_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram4_run0 0 0 0 7 (125599988217853) false).map Grid.toRows)
private def box27739_14_gram4_left : Option (Grid 12) := box27739_14_gram4_leftRows.map Grid.ofRows
private theorem box27739_14_gram4_left_eq : splitChild? row27739Orientation.signs box27739_14_gram4_run0 0 0 0 7 (125599988217853) false = box27739_14_gram4_left := by decide +kernel

private def box27739_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram4_run0 0 0 0 7 (125599988217853) true).map Grid.toRows)
private def box27739_14_gram4_right : Option (Grid 12) := box27739_14_gram4_rightRows.map Grid.ofRows
private theorem box27739_14_gram4_right_eq : splitChild? row27739Orientation.signs box27739_14_gram4_run0 0 0 0 7 (125599988217853) true = box27739_14_gram4_right := by decide +kernel

private theorem box27739_14_gram5_run : box27739_14_gram4_left.bind (run row27739Orientation.signs 0 0x0) = box27739_14_gram4_left :=
  run_from_zero row27739Orientation.signs 0 box27739_14_gram4_left

private def box27739_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram4_left 0 0 0 7 (109832774013968) false).map Grid.toRows)
private def box27739_14_gram5_left : Option (Grid 12) := box27739_14_gram5_leftRows.map Grid.ofRows
private theorem box27739_14_gram5_left_eq : splitChild? row27739Orientation.signs box27739_14_gram4_left 0 0 0 7 (109832774013968) false = box27739_14_gram5_left := by decide +kernel

private def box27739_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram4_left 0 0 0 7 (109832774013968) true).map Grid.toRows)
private def box27739_14_gram5_right : Option (Grid 12) := box27739_14_gram5_rightRows.map Grid.ofRows
private theorem box27739_14_gram5_right_eq : splitChild? row27739Orientation.signs box27739_14_gram4_left 0 0 0 7 (109832774013968) true = box27739_14_gram5_right := by decide +kernel

private def box27739_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram5_left.bind (run row27739Orientation.signs 32 0x86b9b62198406197b296b184b1939053b6429540b296b384917491549253905376214350974095405310b284645390536152b28182715271427150715341b29092702170435095402130b6a450746493b193b08361738073975342539053914353714371407132707310))).map Grid.toRows)
private def box27739_14_gram6_run0 : Option (Grid 12) := box27739_14_gram6_run0Rows.map Grid.ofRows
private theorem box27739_14_gram6_run0_eq : (box27739_14_gram5_left.bind (run row27739Orientation.signs 32 0x86b9b62198406197b296b184b1939053b6429540b296b384917491549253905376214350974095405310b284645390536152b28182715271427150715341b29092702170435095402130b6a450746493b193b08361738073975342539053914353714371407132707310)) = box27739_14_gram6_run0 := by decide +kernel

private def box27739_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram6_run0.bind (run row27739Orientation.signs 21 0x86b9b62198406197b296b184b1939053b6429540b296b384917491549253905376214350974095405310))).map Grid.toRows)
private def box27739_14_gram6_run32 : Option (Grid 12) := box27739_14_gram6_run32Rows.map Grid.ofRows
private theorem box27739_14_gram6_run32_eq : (box27739_14_gram6_run0.bind (run row27739Orientation.signs 21 0x86b9b62198406197b296b184b1939053b6429540b296b384917491549253905376214350974095405310)) = box27739_14_gram6_run32 := by decide +kernel

private theorem box27739_14_gram6_run : box27739_14_gram5_left.bind (run row27739Orientation.signs 53 0x86b9b62198406197b296b184b1939053b6429540b296b384917491549253905376214350974095405310b284645390536152b28182715271427150715341b29092702170435095402130b6a450746493b193b08361738073975342539053914353714371407132707310) = box27739_14_gram6_run32 :=
  run_from_eq row27739Orientation.signs 32 21 0x86b9b62198406197b296b184b1939053b6429540b296b384917491549253905376214350974095405310b284645390536152b28182715271427150715341b29092702170435095402130b6a450746493b193b08361738073975342539053914353714371407132707310 box27739_14_gram6_run0_eq (box27739_14_gram6_run32_eq)

private def box27739_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram6_run32 0 0 0 7 (101949166912026) false).map Grid.toRows)
private def box27739_14_gram6_left : Option (Grid 12) := box27739_14_gram6_leftRows.map Grid.ofRows
private theorem box27739_14_gram6_left_eq : splitChild? row27739Orientation.signs box27739_14_gram6_run32 0 0 0 7 (101949166912026) false = box27739_14_gram6_left := by decide +kernel

private def box27739_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram6_run32 0 0 0 7 (101949166912026) true).map Grid.toRows)
private def box27739_14_gram6_right : Option (Grid 12) := box27739_14_gram6_rightRows.map Grid.ofRows
private theorem box27739_14_gram6_right_eq : splitChild? row27739Orientation.signs box27739_14_gram6_run32 0 0 0 7 (101949166912026) true = box27739_14_gram6_right := by decide +kernel

private def box27739_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram6_left.bind (run row27739Orientation.signs 18 0x108381b2b152b28182718130b296b184b59381738073925353715271b621327021707310))).map Grid.toRows)
private def box27739_14_gram7_run0 : Option (Grid 12) := box27739_14_gram7_run0Rows.map Grid.ofRows
private theorem box27739_14_gram7_run0_eq : (box27739_14_gram6_left.bind (run row27739Orientation.signs 18 0x108381b2b152b28182718130b296b184b59381738073925353715271b621327021707310)) = box27739_14_gram7_run0 := by decide +kernel

private theorem box27739_14_gram7_run : box27739_14_gram6_left.bind (run row27739Orientation.signs 18 0x108381b2b152b28182718130b296b184b59381738073925353715271b621327021707310) = box27739_14_gram7_run0 :=
  box27739_14_gram7_run0_eq

def box27739_14_gram7 : Tree 12 := .close 18 0x108381b2b152b28182718130b296b184b59381738073925353715271b621327021707310
private theorem box27739_14_gram7_checked : box27739_14_gram7.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box27739_14_gram7_run (by decide +kernel)

private def box27739_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram6_right.bind (run row27739Orientation.signs 22 0x817484b2b28182718130b296b184b68386738173807392537632537152714271807186213270217095407310))).map Grid.toRows)
private def box27739_14_gram8_run0 : Option (Grid 12) := box27739_14_gram8_run0Rows.map Grid.ofRows
private theorem box27739_14_gram8_run0_eq : (box27739_14_gram6_right.bind (run row27739Orientation.signs 22 0x817484b2b28182718130b296b184b68386738173807392537632537152714271807186213270217095407310)) = box27739_14_gram8_run0 := by decide +kernel

private theorem box27739_14_gram8_run : box27739_14_gram6_right.bind (run row27739Orientation.signs 22 0x817484b2b28182718130b296b184b68386738173807392537632537152714271807186213270217095407310) = box27739_14_gram8_run0 :=
  box27739_14_gram8_run0_eq

def box27739_14_gram8 : Tree 12 := .close 22 0x817484b2b28182718130b296b184b68386738173807392537632537152714271807186213270217095407310
private theorem box27739_14_gram8_checked : box27739_14_gram8.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box27739_14_gram8_run (by decide +kernel)

def box27739_14_gram6 : Tree 12 := .split 53 0x86b9b62198406197b296b184b1939053b6429540b296b384917491549253905376214350974095405310b284645390536152b28182715271427150715341b29092702170435095402130b6a450746493b193b08361738073975342539053914353714371407132707310 0 7 (101949166912026) box27739_14_gram7 box27739_14_gram8
private theorem box27739_14_gram6_checked : box27739_14_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box27739_14_gram6_run box27739_14_gram6_left_eq box27739_14_gram6_right_eq box27739_14_gram7_checked box27739_14_gram8_checked

private def box27739_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram5_right.bind (run row27739Orientation.signs 3 0x954090535071))).map Grid.toRows)
private def box27739_14_gram9_run0 : Option (Grid 12) := box27739_14_gram9_run0Rows.map Grid.ofRows
private theorem box27739_14_gram9_run0_eq : (box27739_14_gram5_right.bind (run row27739Orientation.signs 3 0x954090535071)) = box27739_14_gram9_run0 := by decide +kernel

private theorem box27739_14_gram9_run : box27739_14_gram5_right.bind (run row27739Orientation.signs 3 0x954090535071) = box27739_14_gram9_run0 :=
  box27739_14_gram9_run0_eq

private def box27739_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram9_run0 0 0 0 7 (117716381115910) false).map Grid.toRows)
private def box27739_14_gram9_left : Option (Grid 12) := box27739_14_gram9_leftRows.map Grid.ofRows
private theorem box27739_14_gram9_left_eq : splitChild? row27739Orientation.signs box27739_14_gram9_run0 0 0 0 7 (117716381115910) false = box27739_14_gram9_left := by decide +kernel

private def box27739_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram9_run0 0 0 0 7 (117716381115910) true).map Grid.toRows)
private def box27739_14_gram9_right : Option (Grid 12) := box27739_14_gram9_rightRows.map Grid.ofRows
private theorem box27739_14_gram9_right_eq : splitChild? row27739Orientation.signs box27739_14_gram9_run0 0 0 0 7 (117716381115910) true = box27739_14_gram9_right := by decide +kernel

private def box27739_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram9_left.bind (run row27739Orientation.signs 32 0x21b8b296b6a59265b593b6839253b35265ba86b96597b2969875b593b3525341b621862143509740954086b96197b296b6959875b284b1849174b593925390536532b2818471827152714271507153412170974095402130b3845074b193b283827381734253905391436172763253714371407132707310))).map Grid.toRows)
private def box27739_14_gram10_run0 : Option (Grid 12) := box27739_14_gram10_run0Rows.map Grid.ofRows
private theorem box27739_14_gram10_run0_eq : (box27739_14_gram9_left.bind (run row27739Orientation.signs 32 0x21b8b296b6a59265b593b6839253b35265ba86b96597b2969875b593b3525341b621862143509740954086b96197b296b6959875b284b1849174b593925390536532b2818471827152714271507153412170974095402130b3845074b193b283827381734253905391436172763253714371407132707310)) = box27739_14_gram10_run0 := by decide +kernel

private def box27739_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram10_run0.bind (run row27739Orientation.signs 28 0x21b8b296b6a59265b593b6839253b35265ba86b96597b2969875b593b3525341b621862143509740954086b96197b296b6959875b284b184))).map Grid.toRows)
private def box27739_14_gram10_run32 : Option (Grid 12) := box27739_14_gram10_run32Rows.map Grid.ofRows
private theorem box27739_14_gram10_run32_eq : (box27739_14_gram10_run0.bind (run row27739Orientation.signs 28 0x21b8b296b6a59265b593b6839253b35265ba86b96597b2969875b593b3525341b621862143509740954086b96197b296b6959875b284b184)) = box27739_14_gram10_run32 := by decide +kernel

private theorem box27739_14_gram10_run : box27739_14_gram9_left.bind (run row27739Orientation.signs 60 0x21b8b296b6a59265b593b6839253b35265ba86b96597b2969875b593b3525341b621862143509740954086b96197b296b6959875b284b1849174b593925390536532b2818471827152714271507153412170974095402130b3845074b193b283827381734253905391436172763253714371407132707310) = box27739_14_gram10_run32 :=
  run_from_eq row27739Orientation.signs 32 28 0x21b8b296b6a59265b593b6839253b35265ba86b96597b2969875b593b3525341b621862143509740954086b96197b296b6959875b284b1849174b593925390536532b2818471827152714271507153412170974095402130b3845074b193b283827381734253905391436172763253714371407132707310 box27739_14_gram10_run0_eq (box27739_14_gram10_run32_eq)

def box27739_14_gram10 : Tree 12 := .close 60 0x21b8b296b6a59265b593b6839253b35265ba86b96597b2969875b593b3525341b621862143509740954086b96197b296b6959875b284b1849174b593925390536532b2818471827152714271507153412170974095402130b3845074b193b283827381734253905391436172763253714371407132707310
private theorem box27739_14_gram10_checked : box27739_14_gram10.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box27739_14_gram10_run (by decide +kernel)

private def box27739_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram9_right.bind (run row27739Orientation.signs 15 0x65bab695b593b7409540b0839053534140319540b3844371807150717310))).map Grid.toRows)
private def box27739_14_gram11_run0 : Option (Grid 12) := box27739_14_gram11_run0Rows.map Grid.ofRows
private theorem box27739_14_gram11_run0_eq : (box27739_14_gram9_right.bind (run row27739Orientation.signs 15 0x65bab695b593b7409540b0839053534140319540b3844371807150717310)) = box27739_14_gram11_run0 := by decide +kernel

private theorem box27739_14_gram11_run : box27739_14_gram9_right.bind (run row27739Orientation.signs 15 0x65bab695b593b7409540b0839053534140319540b3844371807150717310) = box27739_14_gram11_run0 :=
  box27739_14_gram11_run0_eq

private def box27739_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram11_run0 0 0 0 7 (121658184666881) false).map Grid.toRows)
private def box27739_14_gram11_left : Option (Grid 12) := box27739_14_gram11_leftRows.map Grid.ofRows
private theorem box27739_14_gram11_left_eq : splitChild? row27739Orientation.signs box27739_14_gram11_run0 0 0 0 7 (121658184666881) false = box27739_14_gram11_left := by decide +kernel

private def box27739_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_14_gram11_run0 0 0 0 7 (121658184666881) true).map Grid.toRows)
private def box27739_14_gram11_right : Option (Grid 12) := box27739_14_gram11_rightRows.map Grid.ofRows
private theorem box27739_14_gram11_right_eq : splitChild? row27739Orientation.signs box27739_14_gram11_run0 0 0 0 7 (121658184666881) true = box27739_14_gram11_right := by decide +kernel

private def box27739_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram11_left.bind (run row27739Orientation.signs 28 0xa065a0b46053a05260526532527150715341b4902170213065bab695a265b0845074b593b083657352738073763253714371407132707310))).map Grid.toRows)
private def box27739_14_gram12_run0 : Option (Grid 12) := box27739_14_gram12_run0Rows.map Grid.ofRows
private theorem box27739_14_gram12_run0_eq : (box27739_14_gram11_left.bind (run row27739Orientation.signs 28 0xa065a0b46053a05260526532527150715341b4902170213065bab695a265b0845074b593b083657352738073763253714371407132707310)) = box27739_14_gram12_run0 := by decide +kernel

private theorem box27739_14_gram12_run : box27739_14_gram11_left.bind (run row27739Orientation.signs 28 0xa065a0b46053a05260526532527150715341b4902170213065bab695a265b0845074b593b083657352738073763253714371407132707310) = box27739_14_gram12_run0 :=
  box27739_14_gram12_run0_eq

def box27739_14_gram12 : Tree 12 := .close 28 0xa065a0b46053a05260526532527150715341b4902170213065bab695a265b0845074b593b083657352738073763253714371407132707310
private theorem box27739_14_gram12_checked : box27739_14_gram12.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box27739_14_gram12_run (by decide +kernel)

private def box27739_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram11_right.bind (run row27739Orientation.signs 32 0xb186b176b6a586a586756175a8b4b5937632653253418621954065ba63b9b6a5b695b384b1938673657352736173217361539053914376324371827150714071827032707310))).map Grid.toRows)
private def box27739_14_gram13_run0 : Option (Grid 12) := box27739_14_gram13_run0Rows.map Grid.ofRows
private theorem box27739_14_gram13_run0_eq : (box27739_14_gram11_right.bind (run row27739Orientation.signs 32 0xb186b176b6a586a586756175a8b4b5937632653253418621954065ba63b9b6a5b695b384b1938673657352736173217361539053914376324371827150714071827032707310)) = box27739_14_gram13_run0 := by decide +kernel

private def box27739_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram13_run0.bind (run row27739Orientation.signs 3 0xb186b176b6a5))).map Grid.toRows)
private def box27739_14_gram13_run32 : Option (Grid 12) := box27739_14_gram13_run32Rows.map Grid.ofRows
private theorem box27739_14_gram13_run32_eq : (box27739_14_gram13_run0.bind (run row27739Orientation.signs 3 0xb186b176b6a5)) = box27739_14_gram13_run32 := by decide +kernel

private theorem box27739_14_gram13_run : box27739_14_gram11_right.bind (run row27739Orientation.signs 35 0xb186b176b6a586a586756175a8b4b5937632653253418621954065ba63b9b6a5b695b384b1938673657352736173217361539053914376324371827150714071827032707310) = box27739_14_gram13_run32 :=
  run_from_eq row27739Orientation.signs 32 3 0xb186b176b6a586a586756175a8b4b5937632653253418621954065ba63b9b6a5b695b384b1938673657352736173217361539053914376324371827150714071827032707310 box27739_14_gram13_run0_eq (box27739_14_gram13_run32_eq)

def box27739_14_gram13 : Tree 12 := .close 35 0xb186b176b6a586a586756175a8b4b5937632653253418621954065ba63b9b6a5b695b384b1938673657352736173217361539053914376324371827150714071827032707310
private theorem box27739_14_gram13_checked : box27739_14_gram13.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box27739_14_gram13_run (by decide +kernel)

def box27739_14_gram11 : Tree 12 := .split 15 0x65bab695b593b7409540b0839053534140319540b3844371807150717310 0 7 (121658184666881) box27739_14_gram12 box27739_14_gram13
private theorem box27739_14_gram11_checked : box27739_14_gram11.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box27739_14_gram11_run box27739_14_gram11_left_eq box27739_14_gram11_right_eq box27739_14_gram12_checked box27739_14_gram13_checked

def box27739_14_gram9 : Tree 12 := .split 3 0x954090535071 0 7 (117716381115910) box27739_14_gram10 box27739_14_gram11
private theorem box27739_14_gram9_checked : box27739_14_gram9.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27739_14_gram9_run box27739_14_gram9_left_eq box27739_14_gram9_right_eq box27739_14_gram10_checked box27739_14_gram11_checked

def box27739_14_gram5 : Tree 12 := .split 0 0x0 0 7 (109832774013968) box27739_14_gram6 box27739_14_gram9
private theorem box27739_14_gram5_checked : box27739_14_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27739_14_gram5_run box27739_14_gram5_left_eq box27739_14_gram5_right_eq box27739_14_gram6_checked box27739_14_gram9_checked

private def box27739_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_14_gram4_right.bind (run row27739Orientation.signs 17 0x65bab6a5b695b593657376325341327095407310b384905343715071407170317310))).map Grid.toRows)
private def box27739_14_gram14_run0 : Option (Grid 12) := box27739_14_gram14_run0Rows.map Grid.ofRows
private theorem box27739_14_gram14_run0_eq : (box27739_14_gram4_right.bind (run row27739Orientation.signs 17 0x65bab6a5b695b593657376325341327095407310b384905343715071407170317310)) = box27739_14_gram14_run0 := by decide +kernel

private theorem box27739_14_gram14_run : box27739_14_gram4_right.bind (run row27739Orientation.signs 17 0x65bab6a5b695b593657376325341327095407310b384905343715071407170317310) = box27739_14_gram14_run0 :=
  box27739_14_gram14_run0_eq

def box27739_14_gram14 : Tree 12 := .close 17 0x65bab6a5b695b593657376325341327095407310b384905343715071407170317310
private theorem box27739_14_gram14_checked : box27739_14_gram14.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27739_14_gram14_run (by decide +kernel)

def box27739_14_gram4 : Tree 12 := .split 7 0xb384705476534031435080715071 0 7 (125599988217853) box27739_14_gram5 box27739_14_gram14
private theorem box27739_14_gram4_checked : box27739_14_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_14_gram4_run box27739_14_gram4_left_eq box27739_14_gram4_right_eq box27739_14_gram5_checked box27739_14_gram14_checked

def box27739_14_gram0 : Tree 12 := .split 6 0x3210b1848571847143718541 0 7 (94065559810084) box27739_14_gram1 box27739_14_gram4
private theorem box27739_14_gram0_checked : box27739_14_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_14_start = true :=
  Tree.checkToFrom_split_eq box27739_14_gram0_run box27739_14_gram0_left_eq box27739_14_gram0_right_eq box27739_14_gram1_checked box27739_14_gram4_checked

def box27739_14 : CoherenceTree 12 := .box box27739_14_gram0

theorem box27739_14_checked : box27739_14.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27739_14_gram0)
    box27739_14_start_eq box27739_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
