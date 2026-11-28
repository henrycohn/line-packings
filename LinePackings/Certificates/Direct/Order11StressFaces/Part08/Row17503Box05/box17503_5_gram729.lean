module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram728_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_5_gram729_run0 : Option (Grid 11) := box17503_5_gram729_run0Rows.map Grid.ofRows
private theorem box17503_5_gram729_run0_eq : (box17503_5_gram728_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_5_gram729_run0 := by decide +kernel

private theorem box17503_5_gram729_run : box17503_5_gram728_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_5_gram729_run0 :=
  box17503_5_gram729_run0_eq

private def box17503_5_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram729_run0 0 0 1 10 (145725307807677) false).map Grid.toRows)
private def box17503_5_gram729_left : Option (Grid 11) := box17503_5_gram729_leftRows.map Grid.ofRows
private theorem box17503_5_gram729_left_eq : splitChild? row17503Orientation.signs box17503_5_gram729_run0 0 0 1 10 (145725307807677) false = box17503_5_gram729_left := by decide +kernel

private def box17503_5_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram729_run0 0 0 1 10 (145725307807677) true).map Grid.toRows)
private def box17503_5_gram729_right : Option (Grid 11) := box17503_5_gram729_rightRows.map Grid.ofRows
private theorem box17503_5_gram729_right_eq : splitChild? row17503Orientation.signs box17503_5_gram729_run0 0 0 1 10 (145725307807677) true = box17503_5_gram729_right := by decide +kernel

private theorem box17503_5_gram730_run : box17503_5_gram729_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram729_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram729_left

private def box17503_5_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram729_left 0 0 8 10 (-43582074770383) false).map Grid.toRows)
private def box17503_5_gram730_left : Option (Grid 11) := box17503_5_gram730_leftRows.map Grid.ofRows
private theorem box17503_5_gram730_left_eq : splitChild? row17503Orientation.signs box17503_5_gram729_left 0 0 8 10 (-43582074770383) false = box17503_5_gram730_left := by decide +kernel

private def box17503_5_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram729_left 0 0 8 10 (-43582074770383) true).map Grid.toRows)
private def box17503_5_gram730_right : Option (Grid 11) := box17503_5_gram730_rightRows.map Grid.ofRows
private theorem box17503_5_gram730_right_eq : splitChild? row17503Orientation.signs box17503_5_gram729_left 0 0 8 10 (-43582074770383) true = box17503_5_gram730_right := by decide +kernel

private theorem box17503_5_gram731_run : box17503_5_gram730_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram730_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram730_left

private def box17503_5_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram730_left 0 0 1 8 (48432248166740) false).map Grid.toRows)
private def box17503_5_gram731_left : Option (Grid 11) := box17503_5_gram731_leftRows.map Grid.ofRows
private theorem box17503_5_gram731_left_eq : splitChild? row17503Orientation.signs box17503_5_gram730_left 0 0 1 8 (48432248166740) false = box17503_5_gram731_left := by decide +kernel

private def box17503_5_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram730_left 0 0 1 8 (48432248166740) true).map Grid.toRows)
private def box17503_5_gram731_right : Option (Grid 11) := box17503_5_gram731_rightRows.map Grid.ofRows
private theorem box17503_5_gram731_right_eq : splitChild? row17503Orientation.signs box17503_5_gram730_left 0 0 1 8 (48432248166740) true = box17503_5_gram731_right := by decide +kernel

private def box17503_5_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram731_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a1804310a081a071403143817081a8718731))).map Grid.toRows)
private def box17503_5_gram732_run0 : Option (Grid 11) := box17503_5_gram732_run0Rows.map Grid.ofRows
private theorem box17503_5_gram732_run0_eq : (box17503_5_gram731_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a1804310a081a071403143817081a8718731)) = box17503_5_gram732_run0 := by decide +kernel

private def box17503_5_gram732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram732_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a180))).map Grid.toRows)
private def box17503_5_gram732_run8 : Option (Grid 11) := box17503_5_gram732_run8Rows.map Grid.ofRows
private theorem box17503_5_gram732_run8_eq : (box17503_5_gram732_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a180)) = box17503_5_gram732_run8 := by decide +kernel

private def box17503_5_gram732_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram732_run8.bind (run row17503Orientation.signs 1 0x8041))).map Grid.toRows)
private def box17503_5_gram732_run16 : Option (Grid 11) := box17503_5_gram732_run16Rows.map Grid.ofRows
private theorem box17503_5_gram732_run16_eq : (box17503_5_gram732_run8.bind (run row17503Orientation.signs 1 0x8041)) = box17503_5_gram732_run16 := by decide +kernel

private theorem box17503_5_gram732_run : box17503_5_gram731_left.bind (run row17503Orientation.signs 17 0x8041403184a043104381a041403184a0a1804310a081a071403143817081a8718731) = box17503_5_gram732_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8041403184a043104381a041403184a0a1804310a081a071403143817081a8718731 box17503_5_gram732_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8041403184a043104381a041403184a0a180 box17503_5_gram732_run8_eq (box17503_5_gram732_run16_eq))

def box17503_5_gram732 : Tree 11 := .close 17 0x8041403184a043104381a041403184a0a1804310a081a071403143817081a8718731
private theorem box17503_5_gram732_checked : box17503_5_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram731_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram732_run (by decide +kernel)

private def box17503_5_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram731_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram733_run0 : Option (Grid 11) := box17503_5_gram733_run0Rows.map Grid.ofRows
private theorem box17503_5_gram733_run0_eq : (box17503_5_gram731_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram733_run0 := by decide +kernel

private theorem box17503_5_gram733_run : box17503_5_gram731_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram733_run0 :=
  box17503_5_gram733_run0_eq

private def box17503_5_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram733_run0 0 0 1 10 (120189499548353) false).map Grid.toRows)
private def box17503_5_gram733_left : Option (Grid 11) := box17503_5_gram733_leftRows.map Grid.ofRows
private theorem box17503_5_gram733_left_eq : splitChild? row17503Orientation.signs box17503_5_gram733_run0 0 0 1 10 (120189499548353) false = box17503_5_gram733_left := by decide +kernel

private def box17503_5_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram733_run0 0 0 1 10 (120189499548353) true).map Grid.toRows)
private def box17503_5_gram733_right : Option (Grid 11) := box17503_5_gram733_rightRows.map Grid.ofRows
private theorem box17503_5_gram733_right_eq : splitChild? row17503Orientation.signs box17503_5_gram733_run0 0 0 1 10 (120189499548353) true = box17503_5_gram733_right := by decide +kernel

private def box17503_5_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram733_left.bind (run row17503Orientation.signs 2 0x81a787a1))).map Grid.toRows)
private def box17503_5_gram734_run0 : Option (Grid 11) := box17503_5_gram734_run0Rows.map Grid.ofRows
private theorem box17503_5_gram734_run0_eq : (box17503_5_gram733_left.bind (run row17503Orientation.signs 2 0x81a787a1)) = box17503_5_gram734_run0 := by decide +kernel

private theorem box17503_5_gram734_run : box17503_5_gram733_left.bind (run row17503Orientation.signs 2 0x81a787a1) = box17503_5_gram734_run0 :=
  box17503_5_gram734_run0_eq

def box17503_5_gram734 : Tree 11 := .close 2 0x81a787a1
private theorem box17503_5_gram734_checked : box17503_5_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram733_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram734_run (by decide +kernel)

private def box17503_5_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram733_right.bind (run row17503Orientation.signs 2 0x91a4a041))).map Grid.toRows)
private def box17503_5_gram735_run0 : Option (Grid 11) := box17503_5_gram735_run0Rows.map Grid.ofRows
private theorem box17503_5_gram735_run0_eq : (box17503_5_gram733_right.bind (run row17503Orientation.signs 2 0x91a4a041)) = box17503_5_gram735_run0 := by decide +kernel

private theorem box17503_5_gram735_run : box17503_5_gram733_right.bind (run row17503Orientation.signs 2 0x91a4a041) = box17503_5_gram735_run0 :=
  box17503_5_gram735_run0_eq

private def box17503_5_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram735_run0 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram735_left : Option (Grid 11) := box17503_5_gram735_leftRows.map Grid.ofRows
private theorem box17503_5_gram735_left_eq : splitChild? row17503Orientation.signs box17503_5_gram735_run0 0 0 8 10 (-69117883029707) false = box17503_5_gram735_left := by decide +kernel

private def box17503_5_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram735_run0 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram735_right : Option (Grid 11) := box17503_5_gram735_rightRows.map Grid.ofRows
private theorem box17503_5_gram735_right_eq : splitChild? row17503Orientation.signs box17503_5_gram735_run0 0 0 8 10 (-69117883029707) true = box17503_5_gram735_right := by decide +kernel

private theorem box17503_5_gram736_run : box17503_5_gram735_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram735_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram735_left

private def box17503_5_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram735_left 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram736_left : Option (Grid 11) := box17503_5_gram736_leftRows.map Grid.ofRows
private theorem box17503_5_gram736_left_eq : splitChild? row17503Orientation.signs box17503_5_gram735_left 0 0 1 8 (73159694193337) false = box17503_5_gram736_left := by decide +kernel

private def box17503_5_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram735_left 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram736_right : Option (Grid 11) := box17503_5_gram736_rightRows.map Grid.ofRows
private theorem box17503_5_gram736_right_eq : splitChild? row17503Orientation.signs box17503_5_gram735_left 0 0 1 8 (73159694193337) true = box17503_5_gram736_right := by decide +kernel

private def box17503_5_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram736_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_5_gram737_run0 : Option (Grid 11) := box17503_5_gram737_run0Rows.map Grid.ofRows
private theorem box17503_5_gram737_run0_eq : (box17503_5_gram736_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_5_gram737_run0 := by decide +kernel

private theorem box17503_5_gram737_run : box17503_5_gram736_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_5_gram737_run0 :=
  box17503_5_gram737_run0_eq

def box17503_5_gram737 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_5_gram737_checked : box17503_5_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram736_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram737_run (by decide +kernel)

private def box17503_5_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram736_right.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a043104381403184a043104031431070a84381403184a043104381403184a043104381408184a0408184a021a040a1a0818031))).map Grid.toRows)
private def box17503_5_gram738_run0 : Option (Grid 11) := box17503_5_gram738_run0Rows.map Grid.ofRows
private theorem box17503_5_gram738_run0_eq : (box17503_5_gram736_right.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a043104381403184a043104031431070a84381403184a043104381403184a043104381408184a0408184a021a040a1a0818031)) = box17503_5_gram738_run0 := by decide +kernel

private def box17503_5_gram738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram738_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a043104381403184a043104031431070a84381403184a043104381403184a043104381))).map Grid.toRows)
private def box17503_5_gram738_run8 : Option (Grid 11) := box17503_5_gram738_run8Rows.map Grid.ofRows
private theorem box17503_5_gram738_run8_eq : (box17503_5_gram738_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a043104381403184a043104031431070a84381403184a043104381403184a043104381)) = box17503_5_gram738_run8 := by decide +kernel

private def box17503_5_gram738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram738_run8.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a043104381403184a043104031431070a84381))).map Grid.toRows)
private def box17503_5_gram738_run16 : Option (Grid 11) := box17503_5_gram738_run16Rows.map Grid.ofRows
private theorem box17503_5_gram738_run16_eq : (box17503_5_gram738_run8.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a043104381403184a043104031431070a84381)) = box17503_5_gram738_run16 := by decide +kernel

private def box17503_5_gram738_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram738_run16.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a04310))).map Grid.toRows)
private def box17503_5_gram738_run24 : Option (Grid 11) := box17503_5_gram738_run24Rows.map Grid.ofRows
private theorem box17503_5_gram738_run24_eq : (box17503_5_gram738_run16.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a04310)) = box17503_5_gram738_run24 := by decide +kernel

private def box17503_5_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram738_run24.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381))).map Grid.toRows)
private def box17503_5_gram738_run32 : Option (Grid 11) := box17503_5_gram738_run32Rows.map Grid.ofRows
private theorem box17503_5_gram738_run32_eq : (box17503_5_gram738_run24.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381)) = box17503_5_gram738_run32 := by decide +kernel

private def box17503_5_gram738_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram738_run32.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a1))).map Grid.toRows)
private def box17503_5_gram738_run40 : Option (Grid 11) := box17503_5_gram738_run40Rows.map Grid.ofRows
private theorem box17503_5_gram738_run40_eq : (box17503_5_gram738_run32.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a1)) = box17503_5_gram738_run40 := by decide +kernel

private def box17503_5_gram738_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram738_run40.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270))).map Grid.toRows)
private def box17503_5_gram738_run48 : Option (Grid 11) := box17503_5_gram738_run48Rows.map Grid.ofRows
private theorem box17503_5_gram738_run48_eq : (box17503_5_gram738_run40.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597819271923121a082703270)) = box17503_5_gram738_run48 := by decide +kernel

private def box17503_5_gram738_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram738_run48.bind (run row17503Orientation.signs 4 0x21a72197a2877296))).map Grid.toRows)
private def box17503_5_gram738_run56 : Option (Grid 11) := box17503_5_gram738_run56Rows.map Grid.ofRows
private theorem box17503_5_gram738_run56_eq : (box17503_5_gram738_run48.bind (run row17503Orientation.signs 4 0x21a72197a2877296)) = box17503_5_gram738_run56 := by decide +kernel

private theorem box17503_5_gram738_run : box17503_5_gram736_right.bind (run row17503Orientation.signs 60 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a043104381403184a043104031431070a84381403184a043104381403184a043104381408184a0408184a021a040a1a0818031) = box17503_5_gram738_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a043104381403184a043104031431070a84381403184a043104381403184a043104381408184a0408184a021a040a1a0818031 box17503_5_gram738_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a043104381403184a043104031431070a84381403184a043104381403184a043104381 box17503_5_gram738_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a043104381403184a043104031431070a84381 box17503_5_gram738_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a04310 box17503_5_gram738_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381 box17503_5_gram738_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a1 box17503_5_gram738_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x21a72197a28772969276a28597819271923121a082703270 box17503_5_gram738_run48_eq (box17503_5_gram738_run56_eq)))))))

def box17503_5_gram738 : Tree 11 := .close 60 0x21a72197a28772969276a28597819271923121a082703270723070a8a087729693849184718387a197814381923184a09384918487a34381a341403184a043104381403184a043104381403184a043104031431070a84381403184a043104381403184a043104381408184a0408184a021a040a1a0818031
private theorem box17503_5_gram738_checked : box17503_5_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram736_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram738_run (by decide +kernel)

def box17503_5_gram736 : Tree 11 := .split 0 0x0 1 8 (73159694193337) box17503_5_gram737 box17503_5_gram738
private theorem box17503_5_gram736_checked : box17503_5_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram735_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram736_run box17503_5_gram736_left_eq box17503_5_gram736_right_eq box17503_5_gram737_checked box17503_5_gram738_checked

private def box17503_5_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram735_right.bind (run row17503Orientation.signs 8 0xa940a920a285905290819231403182a0958021304310321021a850a8a28591849381438190819041803184a082a081a0a25050a891a440a1a981a081))).map Grid.toRows)
private def box17503_5_gram739_run0 : Option (Grid 11) := box17503_5_gram739_run0Rows.map Grid.ofRows
private theorem box17503_5_gram739_run0_eq : (box17503_5_gram735_right.bind (run row17503Orientation.signs 8 0xa940a920a285905290819231403182a0958021304310321021a850a8a28591849381438190819041803184a082a081a0a25050a891a440a1a981a081)) = box17503_5_gram739_run0 := by decide +kernel

private def box17503_5_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram739_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905290819231403182a0958021304310321021a850a8a28591849381438190819041803184a0))).map Grid.toRows)
private def box17503_5_gram739_run8 : Option (Grid 11) := box17503_5_gram739_run8Rows.map Grid.ofRows
private theorem box17503_5_gram739_run8_eq : (box17503_5_gram739_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905290819231403182a0958021304310321021a850a8a28591849381438190819041803184a0)) = box17503_5_gram739_run8 := by decide +kernel

private def box17503_5_gram739_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram739_run8.bind (run row17503Orientation.signs 8 0xa940a920a285905290819231403182a0958021304310321021a850a8))).map Grid.toRows)
private def box17503_5_gram739_run16 : Option (Grid 11) := box17503_5_gram739_run16Rows.map Grid.ofRows
private theorem box17503_5_gram739_run16_eq : (box17503_5_gram739_run8.bind (run row17503Orientation.signs 8 0xa940a920a285905290819231403182a0958021304310321021a850a8)) = box17503_5_gram739_run16 := by decide +kernel

private def box17503_5_gram739_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram739_run16.bind (run row17503Orientation.signs 6 0xa940a920a285905290819231))).map Grid.toRows)
private def box17503_5_gram739_run24 : Option (Grid 11) := box17503_5_gram739_run24Rows.map Grid.ofRows
private theorem box17503_5_gram739_run24_eq : (box17503_5_gram739_run16.bind (run row17503Orientation.signs 6 0xa940a920a285905290819231)) = box17503_5_gram739_run24 := by decide +kernel

private theorem box17503_5_gram739_run : box17503_5_gram735_right.bind (run row17503Orientation.signs 30 0xa940a920a285905290819231403182a0958021304310321021a850a8a28591849381438190819041803184a082a081a0a25050a891a440a1a981a081) = box17503_5_gram739_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa940a920a285905290819231403182a0958021304310321021a850a8a28591849381438190819041803184a082a081a0a25050a891a440a1a981a081 box17503_5_gram739_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa940a920a285905290819231403182a0958021304310321021a850a8a28591849381438190819041803184a0 box17503_5_gram739_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa940a920a285905290819231403182a0958021304310321021a850a8 box17503_5_gram739_run16_eq (box17503_5_gram739_run24_eq)))

def box17503_5_gram739 : Tree 11 := .close 30 0xa940a920a285905290819231403182a0958021304310321021a850a8a28591849381438190819041803184a082a081a0a25050a891a440a1a981a081
private theorem box17503_5_gram739_checked : box17503_5_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram735_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram739_run (by decide +kernel)

def box17503_5_gram735 : Tree 11 := .split 2 0x91a4a041 8 10 (-69117883029707) box17503_5_gram736 box17503_5_gram739
private theorem box17503_5_gram735_checked : box17503_5_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram733_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram735_run box17503_5_gram735_left_eq box17503_5_gram735_right_eq box17503_5_gram736_checked box17503_5_gram739_checked

def box17503_5_gram733 : Tree 11 := .split 1 0x8031 1 10 (120189499548353) box17503_5_gram734 box17503_5_gram735
private theorem box17503_5_gram733_checked : box17503_5_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram731_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram733_run box17503_5_gram733_left_eq box17503_5_gram733_right_eq box17503_5_gram734_checked box17503_5_gram735_checked

def box17503_5_gram731 : Tree 11 := .split 0 0x0 1 8 (48432248166740) box17503_5_gram732 box17503_5_gram733
private theorem box17503_5_gram731_checked : box17503_5_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram730_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram731_run box17503_5_gram731_left_eq box17503_5_gram731_right_eq box17503_5_gram732_checked box17503_5_gram733_checked

private def box17503_5_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram730_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_5_gram740_run0 : Option (Grid 11) := box17503_5_gram740_run0Rows.map Grid.ofRows
private theorem box17503_5_gram740_run0_eq : (box17503_5_gram730_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_5_gram740_run0 := by decide +kernel

private theorem box17503_5_gram740_run : box17503_5_gram730_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_5_gram740_run0 :=
  box17503_5_gram740_run0_eq

private def box17503_5_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram740_run0 0 0 1 8 (48432248166740) false).map Grid.toRows)
private def box17503_5_gram740_left : Option (Grid 11) := box17503_5_gram740_leftRows.map Grid.ofRows
private theorem box17503_5_gram740_left_eq : splitChild? row17503Orientation.signs box17503_5_gram740_run0 0 0 1 8 (48432248166740) false = box17503_5_gram740_left := by decide +kernel

private def box17503_5_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram740_run0 0 0 1 8 (48432248166740) true).map Grid.toRows)
private def box17503_5_gram740_right : Option (Grid 11) := box17503_5_gram740_rightRows.map Grid.ofRows
private theorem box17503_5_gram740_right_eq : splitChild? row17503Orientation.signs box17503_5_gram740_run0 0 0 1 8 (48432248166740) true = box17503_5_gram740_right := by decide +kernel

private def box17503_5_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram740_left.bind (run row17503Orientation.signs 6 0x8041403184a040a14381a081))).map Grid.toRows)
private def box17503_5_gram741_run0 : Option (Grid 11) := box17503_5_gram741_run0Rows.map Grid.ofRows
private theorem box17503_5_gram741_run0_eq : (box17503_5_gram740_left.bind (run row17503Orientation.signs 6 0x8041403184a040a14381a081)) = box17503_5_gram741_run0 := by decide +kernel

private theorem box17503_5_gram741_run : box17503_5_gram740_left.bind (run row17503Orientation.signs 6 0x8041403184a040a14381a081) = box17503_5_gram741_run0 :=
  box17503_5_gram741_run0_eq

def box17503_5_gram741 : Tree 11 := .close 6 0x8041403184a040a14381a081
private theorem box17503_5_gram741_checked : box17503_5_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram740_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram741_run (by decide +kernel)

private def box17503_5_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram740_right.bind (run row17503Orientation.signs 8 0xa87387a1a180a3404310a0414031a18043104381a04184a0a180a081a0414031431043814081403184a143818031))).map Grid.toRows)
private def box17503_5_gram742_run0 : Option (Grid 11) := box17503_5_gram742_run0Rows.map Grid.ofRows
private theorem box17503_5_gram742_run0_eq : (box17503_5_gram740_right.bind (run row17503Orientation.signs 8 0xa87387a1a180a3404310a0414031a18043104381a04184a0a180a081a0414031431043814081403184a143818031)) = box17503_5_gram742_run0 := by decide +kernel

private def box17503_5_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram742_run0.bind (run row17503Orientation.signs 8 0xa87387a1a180a3404310a0414031a18043104381a04184a0a180a081a041))).map Grid.toRows)
private def box17503_5_gram742_run8 : Option (Grid 11) := box17503_5_gram742_run8Rows.map Grid.ofRows
private theorem box17503_5_gram742_run8_eq : (box17503_5_gram742_run0.bind (run row17503Orientation.signs 8 0xa87387a1a180a3404310a0414031a18043104381a04184a0a180a081a041)) = box17503_5_gram742_run8 := by decide +kernel

private def box17503_5_gram742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram742_run8.bind (run row17503Orientation.signs 7 0xa87387a1a180a3404310a0414031))).map Grid.toRows)
private def box17503_5_gram742_run16 : Option (Grid 11) := box17503_5_gram742_run16Rows.map Grid.ofRows
private theorem box17503_5_gram742_run16_eq : (box17503_5_gram742_run8.bind (run row17503Orientation.signs 7 0xa87387a1a180a3404310a0414031)) = box17503_5_gram742_run16 := by decide +kernel

private theorem box17503_5_gram742_run : box17503_5_gram740_right.bind (run row17503Orientation.signs 23 0xa87387a1a180a3404310a0414031a18043104381a04184a0a180a081a0414031431043814081403184a143818031) = box17503_5_gram742_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa87387a1a180a3404310a0414031a18043104381a04184a0a180a081a0414031431043814081403184a143818031 box17503_5_gram742_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa87387a1a180a3404310a0414031a18043104381a04184a0a180a081a041 box17503_5_gram742_run8_eq (box17503_5_gram742_run16_eq))

def box17503_5_gram742 : Tree 11 := .close 23 0xa87387a1a180a3404310a0414031a18043104381a04184a0a180a081a0414031431043814081403184a143818031
private theorem box17503_5_gram742_checked : box17503_5_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram740_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram742_run (by decide +kernel)

def box17503_5_gram740 : Tree 11 := .split 1 0x84a1 1 8 (48432248166740) box17503_5_gram741 box17503_5_gram742
private theorem box17503_5_gram740_checked : box17503_5_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram730_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram740_run box17503_5_gram740_left_eq box17503_5_gram740_right_eq box17503_5_gram741_checked box17503_5_gram742_checked

def box17503_5_gram730 : Tree 11 := .split 0 0x0 8 10 (-43582074770383) box17503_5_gram731 box17503_5_gram740
private theorem box17503_5_gram730_checked : box17503_5_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram729_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram730_run box17503_5_gram730_left_eq box17503_5_gram730_right_eq box17503_5_gram731_checked box17503_5_gram740_checked

private def box17503_5_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram729_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_5_gram743_run0 : Option (Grid 11) := box17503_5_gram743_run0Rows.map Grid.ofRows
private theorem box17503_5_gram743_run0_eq : (box17503_5_gram729_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram743_run0 := by decide +kernel

private theorem box17503_5_gram743_run : box17503_5_gram729_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram743_run0 :=
  box17503_5_gram743_run0_eq

private def box17503_5_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram743_run0 0 0 8 10 (-43582074770383) false).map Grid.toRows)
private def box17503_5_gram743_left : Option (Grid 11) := box17503_5_gram743_leftRows.map Grid.ofRows
private theorem box17503_5_gram743_left_eq : splitChild? row17503Orientation.signs box17503_5_gram743_run0 0 0 8 10 (-43582074770383) false = box17503_5_gram743_left := by decide +kernel

private def box17503_5_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram743_run0 0 0 8 10 (-43582074770383) true).map Grid.toRows)
private def box17503_5_gram743_right : Option (Grid 11) := box17503_5_gram743_rightRows.map Grid.ofRows
private theorem box17503_5_gram743_right_eq : splitChild? row17503Orientation.signs box17503_5_gram743_run0 0 0 8 10 (-43582074770383) true = box17503_5_gram743_right := by decide +kernel

private theorem box17503_5_gram744_run : box17503_5_gram743_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram743_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram743_left

private def box17503_5_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram743_left 0 0 1 8 (48432248166740) false).map Grid.toRows)
private def box17503_5_gram744_left : Option (Grid 11) := box17503_5_gram744_leftRows.map Grid.ofRows
private theorem box17503_5_gram744_left_eq : splitChild? row17503Orientation.signs box17503_5_gram743_left 0 0 1 8 (48432248166740) false = box17503_5_gram744_left := by decide +kernel

private def box17503_5_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram743_left 0 0 1 8 (48432248166740) true).map Grid.toRows)
private def box17503_5_gram744_right : Option (Grid 11) := box17503_5_gram744_rightRows.map Grid.ofRows
private theorem box17503_5_gram744_right_eq : splitChild? row17503Orientation.signs box17503_5_gram743_left 0 0 1 8 (48432248166740) true = box17503_5_gram744_right := by decide +kernel

private def box17503_5_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram744_left.bind (run row17503Orientation.signs 8 0x804184a0a081a04340314310403143104381403184a1a3814381))).map Grid.toRows)
private def box17503_5_gram745_run0 : Option (Grid 11) := box17503_5_gram745_run0Rows.map Grid.ofRows
private theorem box17503_5_gram745_run0_eq : (box17503_5_gram744_left.bind (run row17503Orientation.signs 8 0x804184a0a081a04340314310403143104381403184a1a3814381)) = box17503_5_gram745_run0 := by decide +kernel

private def box17503_5_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram745_run0.bind (run row17503Orientation.signs 5 0x804184a0a081a0434031))).map Grid.toRows)
private def box17503_5_gram745_run8 : Option (Grid 11) := box17503_5_gram745_run8Rows.map Grid.ofRows
private theorem box17503_5_gram745_run8_eq : (box17503_5_gram745_run0.bind (run row17503Orientation.signs 5 0x804184a0a081a0434031)) = box17503_5_gram745_run8 := by decide +kernel

private theorem box17503_5_gram745_run : box17503_5_gram744_left.bind (run row17503Orientation.signs 13 0x804184a0a081a04340314310403143104381403184a1a3814381) = box17503_5_gram745_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x804184a0a081a04340314310403143104381403184a1a3814381 box17503_5_gram745_run0_eq (box17503_5_gram745_run8_eq)

def box17503_5_gram745 : Tree 11 := .close 13 0x804184a0a081a04340314310403143104381403184a1a3814381
private theorem box17503_5_gram745_checked : box17503_5_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram744_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram745_run (by decide +kernel)

private def box17503_5_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram744_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram746_run0 : Option (Grid 11) := box17503_5_gram746_run0Rows.map Grid.ofRows
private theorem box17503_5_gram746_run0_eq : (box17503_5_gram744_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram746_run0 := by decide +kernel

private theorem box17503_5_gram746_run : box17503_5_gram744_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram746_run0 :=
  box17503_5_gram746_run0_eq

private def box17503_5_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram746_run0 0 0 1 10 (171261116067000) false).map Grid.toRows)
private def box17503_5_gram746_left : Option (Grid 11) := box17503_5_gram746_leftRows.map Grid.ofRows
private theorem box17503_5_gram746_left_eq : splitChild? row17503Orientation.signs box17503_5_gram746_run0 0 0 1 10 (171261116067000) false = box17503_5_gram746_left := by decide +kernel

private def box17503_5_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram746_run0 0 0 1 10 (171261116067000) true).map Grid.toRows)
private def box17503_5_gram746_right : Option (Grid 11) := box17503_5_gram746_rightRows.map Grid.ofRows
private theorem box17503_5_gram746_right_eq : splitChild? row17503Orientation.signs box17503_5_gram746_run0 0 0 1 10 (171261116067000) true = box17503_5_gram746_right := by decide +kernel

private theorem box17503_5_gram747_run : box17503_5_gram746_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram746_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram746_left

private def box17503_5_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram746_left 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram747_left : Option (Grid 11) := box17503_5_gram747_leftRows.map Grid.ofRows
private theorem box17503_5_gram747_left_eq : splitChild? row17503Orientation.signs box17503_5_gram746_left 0 0 8 10 (-69117883029707) false = box17503_5_gram747_left := by decide +kernel

private def box17503_5_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram746_left 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram747_right : Option (Grid 11) := box17503_5_gram747_rightRows.map Grid.ofRows
private theorem box17503_5_gram747_right_eq : splitChild? row17503Orientation.signs box17503_5_gram746_left 0 0 8 10 (-69117883029707) true = box17503_5_gram747_right := by decide +kernel

private theorem box17503_5_gram748_run : box17503_5_gram747_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram747_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram747_left

private def box17503_5_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram747_left 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram748_left : Option (Grid 11) := box17503_5_gram748_leftRows.map Grid.ofRows
private theorem box17503_5_gram748_left_eq : splitChild? row17503Orientation.signs box17503_5_gram747_left 0 0 1 8 (73159694193337) false = box17503_5_gram748_left := by decide +kernel

private def box17503_5_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram747_left 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram748_right : Option (Grid 11) := box17503_5_gram748_rightRows.map Grid.ofRows
private theorem box17503_5_gram748_right_eq : splitChild? row17503Orientation.signs box17503_5_gram747_left 0 0 1 8 (73159694193337) true = box17503_5_gram748_right := by decide +kernel

private def box17503_5_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram748_left.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a2859384918484a082a0a250a310431050a840a1a0818031))).map Grid.toRows)
private def box17503_5_gram749_run0 : Option (Grid 11) := box17503_5_gram749_run0Rows.map Grid.ofRows
private theorem box17503_5_gram749_run0_eq : (box17503_5_gram748_left.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a2859384918484a082a0a250a310431050a840a1a0818031)) = box17503_5_gram749_run0 := by decide +kernel

private def box17503_5_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram749_run0.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a2859384918484a0))).map Grid.toRows)
private def box17503_5_gram749_run8 : Option (Grid 11) := box17503_5_gram749_run8Rows.map Grid.ofRows
private theorem box17503_5_gram749_run8_eq : (box17503_5_gram749_run0.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a2859384918484a0)) = box17503_5_gram749_run8 := by decide +kernel

private def box17503_5_gram749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram749_run8.bind (run row17503Orientation.signs 2 0x82919281))).map Grid.toRows)
private def box17503_5_gram749_run16 : Option (Grid 11) := box17503_5_gram749_run16Rows.map Grid.ofRows
private theorem box17503_5_gram749_run16_eq : (box17503_5_gram749_run8.bind (run row17503Orientation.signs 2 0x82919281)) = box17503_5_gram749_run16 := by decide +kernel

private theorem box17503_5_gram749_run : box17503_5_gram748_left.bind (run row17503Orientation.signs 18 0x82919281923182a032a021a0a2859384918484a082a0a250a310431050a840a1a0818031) = box17503_5_gram749_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x82919281923182a032a021a0a2859384918484a082a0a250a310431050a840a1a0818031 box17503_5_gram749_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x82919281923182a032a021a0a2859384918484a0 box17503_5_gram749_run8_eq (box17503_5_gram749_run16_eq))

def box17503_5_gram749 : Tree 11 := .close 18 0x82919281923182a032a021a0a2859384918484a082a0a250a310431050a840a1a0818031
private theorem box17503_5_gram749_checked : box17503_5_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram748_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram749_run (by decide +kernel)

private def box17503_5_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram748_right.bind (run row17503Orientation.signs 8 0x4381918490844081904184a091a440a1a0818031))).map Grid.toRows)
private def box17503_5_gram750_run0 : Option (Grid 11) := box17503_5_gram750_run0Rows.map Grid.ofRows
private theorem box17503_5_gram750_run0_eq : (box17503_5_gram748_right.bind (run row17503Orientation.signs 8 0x4381918490844081904184a091a440a1a0818031)) = box17503_5_gram750_run0 := by decide +kernel

private def box17503_5_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram750_run0.bind (run row17503Orientation.signs 2 0x43819184))).map Grid.toRows)
private def box17503_5_gram750_run8 : Option (Grid 11) := box17503_5_gram750_run8Rows.map Grid.ofRows
private theorem box17503_5_gram750_run8_eq : (box17503_5_gram750_run0.bind (run row17503Orientation.signs 2 0x43819184)) = box17503_5_gram750_run8 := by decide +kernel

private theorem box17503_5_gram750_run : box17503_5_gram748_right.bind (run row17503Orientation.signs 10 0x4381918490844081904184a091a440a1a0818031) = box17503_5_gram750_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4381918490844081904184a091a440a1a0818031 box17503_5_gram750_run0_eq (box17503_5_gram750_run8_eq)

private def box17503_5_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram750_run8 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram750_left : Option (Grid 11) := box17503_5_gram750_leftRows.map Grid.ofRows
private theorem box17503_5_gram750_left_eq : splitChild? row17503Orientation.signs box17503_5_gram750_run8 0 0 1 10 (158493211937338) false = box17503_5_gram750_left := by decide +kernel

private def box17503_5_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram750_run8 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram750_right : Option (Grid 11) := box17503_5_gram750_rightRows.map Grid.ofRows
private theorem box17503_5_gram750_right_eq : splitChild? row17503Orientation.signs box17503_5_gram750_run8 0 0 1 10 (158493211937338) true = box17503_5_gram750_right := by decide +kernel

private def box17503_5_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram750_left.bind (run row17503Orientation.signs 8 0x9052928192a082a021a0a285928590849062605284a082a0a9809580a25050a8a0819081))).map Grid.toRows)
private def box17503_5_gram751_run0 : Option (Grid 11) := box17503_5_gram751_run0Rows.map Grid.ofRows
private theorem box17503_5_gram751_run0_eq : (box17503_5_gram750_left.bind (run row17503Orientation.signs 8 0x9052928192a082a021a0a285928590849062605284a082a0a9809580a25050a8a0819081)) = box17503_5_gram751_run0 := by decide +kernel

private def box17503_5_gram751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram751_run0.bind (run row17503Orientation.signs 8 0x9052928192a082a021a0a2859285908490626052))).map Grid.toRows)
private def box17503_5_gram751_run8 : Option (Grid 11) := box17503_5_gram751_run8Rows.map Grid.ofRows
private theorem box17503_5_gram751_run8_eq : (box17503_5_gram751_run0.bind (run row17503Orientation.signs 8 0x9052928192a082a021a0a2859285908490626052)) = box17503_5_gram751_run8 := by decide +kernel

private def box17503_5_gram751_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram751_run8.bind (run row17503Orientation.signs 2 0x90529281))).map Grid.toRows)
private def box17503_5_gram751_run16 : Option (Grid 11) := box17503_5_gram751_run16Rows.map Grid.ofRows
private theorem box17503_5_gram751_run16_eq : (box17503_5_gram751_run8.bind (run row17503Orientation.signs 2 0x90529281)) = box17503_5_gram751_run16 := by decide +kernel

private theorem box17503_5_gram751_run : box17503_5_gram750_left.bind (run row17503Orientation.signs 18 0x9052928192a082a021a0a285928590849062605284a082a0a9809580a25050a8a0819081) = box17503_5_gram751_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9052928192a082a021a0a285928590849062605284a082a0a9809580a25050a8a0819081 box17503_5_gram751_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9052928192a082a021a0a2859285908490626052 box17503_5_gram751_run8_eq (box17503_5_gram751_run16_eq))

def box17503_5_gram751 : Tree 11 := .close 18 0x9052928192a082a021a0a285928590849062605284a082a0a9809580a25050a8a0819081
private theorem box17503_5_gram751_checked : box17503_5_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram750_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram751_run (by decide +kernel)

private def box17503_5_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram750_right.bind (run row17503Orientation.signs 8 0x905292a121a09580a940a285a943906260529081923182a032a0a250a310431050a8a9819381a04140314310))).map Grid.toRows)
private def box17503_5_gram752_run0 : Option (Grid 11) := box17503_5_gram752_run0Rows.map Grid.ofRows
private theorem box17503_5_gram752_run0_eq : (box17503_5_gram750_right.bind (run row17503Orientation.signs 8 0x905292a121a09580a940a285a943906260529081923182a032a0a250a310431050a8a9819381a04140314310)) = box17503_5_gram752_run0 := by decide +kernel

private def box17503_5_gram752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram752_run0.bind (run row17503Orientation.signs 8 0x905292a121a09580a940a285a943906260529081923182a032a0a250))).map Grid.toRows)
private def box17503_5_gram752_run8 : Option (Grid 11) := box17503_5_gram752_run8Rows.map Grid.ofRows
private theorem box17503_5_gram752_run8_eq : (box17503_5_gram752_run0.bind (run row17503Orientation.signs 8 0x905292a121a09580a940a285a943906260529081923182a032a0a250)) = box17503_5_gram752_run8 := by decide +kernel

private def box17503_5_gram752_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram752_run8.bind (run row17503Orientation.signs 6 0x905292a121a09580a940a285))).map Grid.toRows)
private def box17503_5_gram752_run16 : Option (Grid 11) := box17503_5_gram752_run16Rows.map Grid.ofRows
private theorem box17503_5_gram752_run16_eq : (box17503_5_gram752_run8.bind (run row17503Orientation.signs 6 0x905292a121a09580a940a285)) = box17503_5_gram752_run16 := by decide +kernel

private theorem box17503_5_gram752_run : box17503_5_gram750_right.bind (run row17503Orientation.signs 22 0x905292a121a09580a940a285a943906260529081923182a032a0a250a310431050a8a9819381a04140314310) = box17503_5_gram752_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a121a09580a940a285a943906260529081923182a032a0a250a310431050a8a9819381a04140314310 box17503_5_gram752_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a121a09580a940a285a943906260529081923182a032a0a250 box17503_5_gram752_run8_eq (box17503_5_gram752_run16_eq))

def box17503_5_gram752 : Tree 11 := .close 22 0x905292a121a09580a940a285a943906260529081923182a032a0a250a310431050a8a9819381a04140314310
private theorem box17503_5_gram752_checked : box17503_5_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram750_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram752_run (by decide +kernel)

def box17503_5_gram750 : Tree 11 := .split 10 0x4381918490844081904184a091a440a1a0818031 1 10 (158493211937338) box17503_5_gram751 box17503_5_gram752
private theorem box17503_5_gram750_checked : box17503_5_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram748_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram750_run box17503_5_gram750_left_eq box17503_5_gram750_right_eq box17503_5_gram751_checked box17503_5_gram752_checked

def box17503_5_gram748 : Tree 11 := .split 0 0x0 1 8 (73159694193337) box17503_5_gram749 box17503_5_gram750
private theorem box17503_5_gram748_checked : box17503_5_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram747_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram748_run box17503_5_gram748_left_eq box17503_5_gram748_right_eq box17503_5_gram749_checked box17503_5_gram750_checked

private def box17503_5_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram747_right.bind (run row17503Orientation.signs 8 0x905290429231403142a021a095803240431050a842982198a2859081904180419231403182a042a032a021a0a28593849184438184a082a0a250a310431050a840a1a081))).map Grid.toRows)
private def box17503_5_gram753_run0 : Option (Grid 11) := box17503_5_gram753_run0Rows.map Grid.ofRows
private theorem box17503_5_gram753_run0_eq : (box17503_5_gram747_right.bind (run row17503Orientation.signs 8 0x905290429231403142a021a095803240431050a842982198a2859081904180419231403182a042a032a021a0a28593849184438184a082a0a250a310431050a840a1a081)) = box17503_5_gram753_run0 := by decide +kernel

private def box17503_5_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram753_run0.bind (run row17503Orientation.signs 8 0x905290429231403142a021a095803240431050a842982198a2859081904180419231403182a042a032a021a0a285938491844381))).map Grid.toRows)
private def box17503_5_gram753_run8 : Option (Grid 11) := box17503_5_gram753_run8Rows.map Grid.ofRows
private theorem box17503_5_gram753_run8_eq : (box17503_5_gram753_run0.bind (run row17503Orientation.signs 8 0x905290429231403142a021a095803240431050a842982198a2859081904180419231403182a042a032a021a0a285938491844381)) = box17503_5_gram753_run8 := by decide +kernel

private def box17503_5_gram753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram753_run8.bind (run row17503Orientation.signs 8 0x905290429231403142a021a095803240431050a842982198a28590819041804192314031))).map Grid.toRows)
private def box17503_5_gram753_run16 : Option (Grid 11) := box17503_5_gram753_run16Rows.map Grid.ofRows
private theorem box17503_5_gram753_run16_eq : (box17503_5_gram753_run8.bind (run row17503Orientation.signs 8 0x905290429231403142a021a095803240431050a842982198a28590819041804192314031)) = box17503_5_gram753_run16 := by decide +kernel

private def box17503_5_gram753_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram753_run16.bind (run row17503Orientation.signs 8 0x905290429231403142a021a095803240431050a8))).map Grid.toRows)
private def box17503_5_gram753_run24 : Option (Grid 11) := box17503_5_gram753_run24Rows.map Grid.ofRows
private theorem box17503_5_gram753_run24_eq : (box17503_5_gram753_run16.bind (run row17503Orientation.signs 8 0x905290429231403142a021a095803240431050a8)) = box17503_5_gram753_run24 := by decide +kernel

private def box17503_5_gram753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram753_run24.bind (run row17503Orientation.signs 2 0x90529042))).map Grid.toRows)
private def box17503_5_gram753_run32 : Option (Grid 11) := box17503_5_gram753_run32Rows.map Grid.ofRows
private theorem box17503_5_gram753_run32_eq : (box17503_5_gram753_run24.bind (run row17503Orientation.signs 2 0x90529042)) = box17503_5_gram753_run32 := by decide +kernel

private theorem box17503_5_gram753_run : box17503_5_gram747_right.bind (run row17503Orientation.signs 34 0x905290429231403142a021a095803240431050a842982198a2859081904180419231403182a042a032a021a0a28593849184438184a082a0a250a310431050a840a1a081) = box17503_5_gram753_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x905290429231403142a021a095803240431050a842982198a2859081904180419231403182a042a032a021a0a28593849184438184a082a0a250a310431050a840a1a081 box17503_5_gram753_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x905290429231403142a021a095803240431050a842982198a2859081904180419231403182a042a032a021a0a285938491844381 box17503_5_gram753_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x905290429231403142a021a095803240431050a842982198a28590819041804192314031 box17503_5_gram753_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x905290429231403142a021a095803240431050a8 box17503_5_gram753_run24_eq (box17503_5_gram753_run32_eq))))

def box17503_5_gram753 : Tree 11 := .close 34 0x905290429231403142a021a095803240431050a842982198a2859081904180419231403182a042a032a021a0a28593849184438184a082a0a250a310431050a840a1a081
private theorem box17503_5_gram753_checked : box17503_5_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram747_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram753_run (by decide +kernel)

def box17503_5_gram747 : Tree 11 := .split 0 0x0 8 10 (-69117883029707) box17503_5_gram748 box17503_5_gram753
private theorem box17503_5_gram747_checked : box17503_5_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram746_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram747_run box17503_5_gram747_left_eq box17503_5_gram747_right_eq box17503_5_gram748_checked box17503_5_gram753_checked

private def box17503_5_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram746_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_5_gram754_run0 : Option (Grid 11) := box17503_5_gram754_run0Rows.map Grid.ofRows
private theorem box17503_5_gram754_run0_eq : (box17503_5_gram746_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram754_run0 := by decide +kernel

private theorem box17503_5_gram754_run : box17503_5_gram746_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram754_run0 :=
  box17503_5_gram754_run0_eq

private def box17503_5_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram754_run0 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram754_left : Option (Grid 11) := box17503_5_gram754_leftRows.map Grid.ofRows
private theorem box17503_5_gram754_left_eq : splitChild? row17503Orientation.signs box17503_5_gram754_run0 0 0 8 10 (-69117883029707) false = box17503_5_gram754_left := by decide +kernel

private def box17503_5_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram754_run0 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram754_right : Option (Grid 11) := box17503_5_gram754_rightRows.map Grid.ofRows
private theorem box17503_5_gram754_right_eq : splitChild? row17503Orientation.signs box17503_5_gram754_run0 0 0 8 10 (-69117883029707) true = box17503_5_gram754_right := by decide +kernel

private theorem box17503_5_gram755_run : box17503_5_gram754_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram754_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram754_left

private def box17503_5_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram754_left 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram755_left : Option (Grid 11) := box17503_5_gram755_leftRows.map Grid.ofRows
private theorem box17503_5_gram755_left_eq : splitChild? row17503Orientation.signs box17503_5_gram754_left 0 0 1 8 (73159694193337) false = box17503_5_gram755_left := by decide +kernel

private def box17503_5_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram754_left 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram755_right : Option (Grid 11) := box17503_5_gram755_rightRows.map Grid.ofRows
private theorem box17503_5_gram755_right_eq : splitChild? row17503Orientation.signs box17503_5_gram754_left 0 0 1 8 (73159694193337) true = box17503_5_gram755_right := by decide +kernel

private def box17503_5_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram755_left.bind (run row17503Orientation.signs 8 0x509295829052829192819081923182a032a021a09580a285938491849084438140819041843184a082a0a250a310431050a891a440a1a0818031))).map Grid.toRows)
private def box17503_5_gram756_run0 : Option (Grid 11) := box17503_5_gram756_run0Rows.map Grid.ofRows
private theorem box17503_5_gram756_run0_eq : (box17503_5_gram755_left.bind (run row17503Orientation.signs 8 0x509295829052829192819081923182a032a021a09580a285938491849084438140819041843184a082a0a250a310431050a891a440a1a0818031)) = box17503_5_gram756_run0 := by decide +kernel

private def box17503_5_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram756_run0.bind (run row17503Orientation.signs 8 0x509295829052829192819081923182a032a021a09580a285938491849084438140819041843184a082a0))).map Grid.toRows)
private def box17503_5_gram756_run8 : Option (Grid 11) := box17503_5_gram756_run8Rows.map Grid.ofRows
private theorem box17503_5_gram756_run8_eq : (box17503_5_gram756_run0.bind (run row17503Orientation.signs 8 0x509295829052829192819081923182a032a021a09580a285938491849084438140819041843184a082a0)) = box17503_5_gram756_run8 := by decide +kernel

private def box17503_5_gram756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram756_run8.bind (run row17503Orientation.signs 8 0x509295829052829192819081923182a032a021a09580a2859384))).map Grid.toRows)
private def box17503_5_gram756_run16 : Option (Grid 11) := box17503_5_gram756_run16Rows.map Grid.ofRows
private theorem box17503_5_gram756_run16_eq : (box17503_5_gram756_run8.bind (run row17503Orientation.signs 8 0x509295829052829192819081923182a032a021a09580a2859384)) = box17503_5_gram756_run16 := by decide +kernel

private def box17503_5_gram756_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram756_run16.bind (run row17503Orientation.signs 5 0x50929582905282919281))).map Grid.toRows)
private def box17503_5_gram756_run24 : Option (Grid 11) := box17503_5_gram756_run24Rows.map Grid.ofRows
private theorem box17503_5_gram756_run24_eq : (box17503_5_gram756_run16.bind (run row17503Orientation.signs 5 0x50929582905282919281)) = box17503_5_gram756_run24 := by decide +kernel

private theorem box17503_5_gram756_run : box17503_5_gram755_left.bind (run row17503Orientation.signs 29 0x509295829052829192819081923182a032a021a09580a285938491849084438140819041843184a082a0a250a310431050a891a440a1a0818031) = box17503_5_gram756_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x509295829052829192819081923182a032a021a09580a285938491849084438140819041843184a082a0a250a310431050a891a440a1a0818031 box17503_5_gram756_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x509295829052829192819081923182a032a021a09580a285938491849084438140819041843184a082a0 box17503_5_gram756_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x509295829052829192819081923182a032a021a09580a2859384 box17503_5_gram756_run16_eq (box17503_5_gram756_run24_eq)))

def box17503_5_gram756 : Tree 11 := .close 29 0x509295829052829192819081923182a032a021a09580a285938491849084438140819041843184a082a0a250a310431050a891a440a1a0818031
private theorem box17503_5_gram756_checked : box17503_5_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram755_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram756_run (by decide +kernel)

private def box17503_5_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram755_right.bind (run row17503Orientation.signs 8 0x904191a4a980904191a4a980a285906260524081904184a054a082a0a25050a840a1a0818031))).map Grid.toRows)
private def box17503_5_gram757_run0 : Option (Grid 11) := box17503_5_gram757_run0Rows.map Grid.ofRows
private theorem box17503_5_gram757_run0_eq : (box17503_5_gram755_right.bind (run row17503Orientation.signs 8 0x904191a4a980904191a4a980a285906260524081904184a054a082a0a25050a840a1a0818031)) = box17503_5_gram757_run0 := by decide +kernel

private def box17503_5_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram757_run0.bind (run row17503Orientation.signs 8 0x904191a4a980904191a4a980a2859062605240819041))).map Grid.toRows)
private def box17503_5_gram757_run8 : Option (Grid 11) := box17503_5_gram757_run8Rows.map Grid.ofRows
private theorem box17503_5_gram757_run8_eq : (box17503_5_gram757_run0.bind (run row17503Orientation.signs 8 0x904191a4a980904191a4a980a2859062605240819041)) = box17503_5_gram757_run8 := by decide +kernel

private def box17503_5_gram757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram757_run8.bind (run row17503Orientation.signs 3 0x904191a4a980))).map Grid.toRows)
private def box17503_5_gram757_run16 : Option (Grid 11) := box17503_5_gram757_run16Rows.map Grid.ofRows
private theorem box17503_5_gram757_run16_eq : (box17503_5_gram757_run8.bind (run row17503Orientation.signs 3 0x904191a4a980)) = box17503_5_gram757_run16 := by decide +kernel

private theorem box17503_5_gram757_run : box17503_5_gram755_right.bind (run row17503Orientation.signs 19 0x904191a4a980904191a4a980a285906260524081904184a054a082a0a25050a840a1a0818031) = box17503_5_gram757_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x904191a4a980904191a4a980a285906260524081904184a054a082a0a25050a840a1a0818031 box17503_5_gram757_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x904191a4a980904191a4a980a2859062605240819041 box17503_5_gram757_run8_eq (box17503_5_gram757_run16_eq))

private def box17503_5_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram757_run16 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram757_left : Option (Grid 11) := box17503_5_gram757_leftRows.map Grid.ofRows
private theorem box17503_5_gram757_left_eq : splitChild? row17503Orientation.signs box17503_5_gram757_run16 0 0 1 10 (184029020196662) false = box17503_5_gram757_left := by decide +kernel

private def box17503_5_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram757_run16 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram757_right : Option (Grid 11) := box17503_5_gram757_rightRows.map Grid.ofRows
private theorem box17503_5_gram757_right_eq : splitChild? row17503Orientation.signs box17503_5_gram757_run16 0 0 1 10 (184029020196662) true = box17503_5_gram757_right := by decide +kernel

private def box17503_5_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram757_left.bind (run row17503Orientation.signs 8 0x219891a4829492a3a94393a2a9329381a32142a021a0a98032404298a285928591849084954393814381904184a054a082a042a032a0431053a850a891a440a1a381a081a980))).map Grid.toRows)
private def box17503_5_gram758_run0 : Option (Grid 11) := box17503_5_gram758_run0Rows.map Grid.ofRows
private theorem box17503_5_gram758_run0_eq : (box17503_5_gram757_left.bind (run row17503Orientation.signs 8 0x219891a4829492a3a94393a2a9329381a32142a021a0a98032404298a285928591849084954393814381904184a054a082a042a032a0431053a850a891a440a1a381a081a980)) = box17503_5_gram758_run0 := by decide +kernel

private def box17503_5_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram758_run0.bind (run row17503Orientation.signs 8 0x219891a4829492a3a94393a2a9329381a32142a021a0a98032404298a285928591849084954393814381904184a054a082a042a032a0))).map Grid.toRows)
private def box17503_5_gram758_run8 : Option (Grid 11) := box17503_5_gram758_run8Rows.map Grid.ofRows
private theorem box17503_5_gram758_run8_eq : (box17503_5_gram758_run0.bind (run row17503Orientation.signs 8 0x219891a4829492a3a94393a2a9329381a32142a021a0a98032404298a285928591849084954393814381904184a054a082a042a032a0)) = box17503_5_gram758_run8 := by decide +kernel

private def box17503_5_gram758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram758_run8.bind (run row17503Orientation.signs 8 0x219891a4829492a3a94393a2a9329381a32142a021a0a98032404298a2859285918490849543))).map Grid.toRows)
private def box17503_5_gram758_run16 : Option (Grid 11) := box17503_5_gram758_run16Rows.map Grid.ofRows
private theorem box17503_5_gram758_run16_eq : (box17503_5_gram758_run8.bind (run row17503Orientation.signs 8 0x219891a4829492a3a94393a2a9329381a32142a021a0a98032404298a2859285918490849543)) = box17503_5_gram758_run16 := by decide +kernel

private def box17503_5_gram758_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram758_run16.bind (run row17503Orientation.signs 8 0x219891a4829492a3a94393a2a9329381a32142a021a0))).map Grid.toRows)
private def box17503_5_gram758_run24 : Option (Grid 11) := box17503_5_gram758_run24Rows.map Grid.ofRows
private theorem box17503_5_gram758_run24_eq : (box17503_5_gram758_run16.bind (run row17503Orientation.signs 8 0x219891a4829492a3a94393a2a9329381a32142a021a0)) = box17503_5_gram758_run24 := by decide +kernel

private def box17503_5_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram758_run24.bind (run row17503Orientation.signs 3 0x219891a48294))).map Grid.toRows)
private def box17503_5_gram758_run32 : Option (Grid 11) := box17503_5_gram758_run32Rows.map Grid.ofRows
private theorem box17503_5_gram758_run32_eq : (box17503_5_gram758_run24.bind (run row17503Orientation.signs 3 0x219891a48294)) = box17503_5_gram758_run32 := by decide +kernel

private theorem box17503_5_gram758_run : box17503_5_gram757_left.bind (run row17503Orientation.signs 35 0x219891a4829492a3a94393a2a9329381a32142a021a0a98032404298a285928591849084954393814381904184a054a082a042a032a0431053a850a891a440a1a381a081a980) = box17503_5_gram758_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x219891a4829492a3a94393a2a9329381a32142a021a0a98032404298a285928591849084954393814381904184a054a082a042a032a0431053a850a891a440a1a381a081a980 box17503_5_gram758_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x219891a4829492a3a94393a2a9329381a32142a021a0a98032404298a285928591849084954393814381904184a054a082a042a032a0 box17503_5_gram758_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x219891a4829492a3a94393a2a9329381a32142a021a0a98032404298a2859285918490849543 box17503_5_gram758_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x219891a4829492a3a94393a2a9329381a32142a021a0 box17503_5_gram758_run24_eq (box17503_5_gram758_run32_eq))))

def box17503_5_gram758 : Tree 11 := .close 35 0x219891a4829492a3a94393a2a9329381a32142a021a0a98032404298a285928591849084954393814381904184a054a082a042a032a0431053a850a891a440a1a381a081a980
private theorem box17503_5_gram758_checked : box17503_5_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram757_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram758_run (by decide +kernel)

private def box17503_5_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram757_right.bind (run row17503Orientation.signs 8 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a454a395439381904142a021a0a98053a8a28591a454a34381904184a082a0a980a310431053a891a440a1a981a341a041))).map Grid.toRows)
private def box17503_5_gram759_run0 : Option (Grid 11) := box17503_5_gram759_run0Rows.map Grid.ofRows
private theorem box17503_5_gram759_run0_eq : (box17503_5_gram757_right.bind (run row17503Orientation.signs 8 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a454a395439381904142a021a0a98053a8a28591a454a34381904184a082a0a980a310431053a891a440a1a981a341a041)) = box17503_5_gram759_run0 := by decide +kernel

private def box17503_5_gram759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram759_run0.bind (run row17503Orientation.signs 8 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a454a395439381904142a021a0a98053a8a28591a454a34381904184a082a0a980))).map Grid.toRows)
private def box17503_5_gram759_run8 : Option (Grid 11) := box17503_5_gram759_run8Rows.map Grid.ofRows
private theorem box17503_5_gram759_run8_eq : (box17503_5_gram759_run0.bind (run row17503Orientation.signs 8 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a454a395439381904142a021a0a98053a8a28591a454a34381904184a082a0a980)) = box17503_5_gram759_run8 := by decide +kernel

private def box17503_5_gram759_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram759_run8.bind (run row17503Orientation.signs 8 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a454a395439381904142a021a0a98053a8))).map Grid.toRows)
private def box17503_5_gram759_run16 : Option (Grid 11) := box17503_5_gram759_run16Rows.map Grid.ofRows
private theorem box17503_5_gram759_run16_eq : (box17503_5_gram759_run8.bind (run row17503Orientation.signs 8 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a454a395439381904142a021a0a98053a8)) = box17503_5_gram759_run16 := by decide +kernel

private def box17503_5_gram759_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram759_run16.bind (run row17503Orientation.signs 8 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a4))).map Grid.toRows)
private def box17503_5_gram759_run24 : Option (Grid 11) := box17503_5_gram759_run24Rows.map Grid.ofRows
private theorem box17503_5_gram759_run24_eq : (box17503_5_gram759_run16.bind (run row17503Orientation.signs 8 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a4)) = box17503_5_gram759_run24 := by decide +kernel

private def box17503_5_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram759_run24.bind (run row17503Orientation.signs 8 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a980))).map Grid.toRows)
private def box17503_5_gram759_run32 : Option (Grid 11) := box17503_5_gram759_run32Rows.map Grid.ofRows
private theorem box17503_5_gram759_run32_eq : (box17503_5_gram759_run24.bind (run row17503Orientation.signs 8 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a980)) = box17503_5_gram759_run32 := by decide +kernel

private def box17503_5_gram759_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram759_run32.bind (run row17503Orientation.signs 8 0x91a4a980908191a49041a98091a49041a98091a49062))).map Grid.toRows)
private def box17503_5_gram759_run40 : Option (Grid 11) := box17503_5_gram759_run40Rows.map Grid.ofRows
private theorem box17503_5_gram759_run40_eq : (box17503_5_gram759_run32.bind (run row17503Orientation.signs 8 0x91a4a980908191a49041a98091a49041a98091a49062)) = box17503_5_gram759_run40 := by decide +kernel

private def box17503_5_gram759_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram759_run40.bind (run row17503Orientation.signs 3 0x91a4a9809081))).map Grid.toRows)
private def box17503_5_gram759_run48 : Option (Grid 11) := box17503_5_gram759_run48Rows.map Grid.ofRows
private theorem box17503_5_gram759_run48_eq : (box17503_5_gram759_run40.bind (run row17503Orientation.signs 3 0x91a4a9809081)) = box17503_5_gram759_run48 := by decide +kernel

private theorem box17503_5_gram759_run : box17503_5_gram757_right.bind (run row17503Orientation.signs 51 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a454a395439381904142a021a0a98053a8a28591a454a34381904184a082a0a980a310431053a891a440a1a981a341a041) = box17503_5_gram759_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a454a395439381904142a021a0a98053a8a28591a454a34381904184a082a0a980a310431053a891a440a1a981a341a041 box17503_5_gram759_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a454a395439381904142a021a0a98053a8a28591a454a34381904184a082a0a980 box17503_5_gram759_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a454a395439381904142a021a0a98053a8 box17503_5_gram759_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a4 box17503_5_gram759_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a980 box17503_5_gram759_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x91a4a980908191a49041a98091a49041a98091a49062 box17503_5_gram759_run40_eq (box17503_5_gram759_run48_eq))))))

private def box17503_5_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram759_run48 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram759_left : Option (Grid 11) := box17503_5_gram759_leftRows.map Grid.ofRows
private theorem box17503_5_gram759_left_eq : splitChild? row17503Orientation.signs box17503_5_gram759_run48 0 0 8 10 (-81885787159369) false = box17503_5_gram759_left := by decide +kernel

private def box17503_5_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram759_run48 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram759_right : Option (Grid 11) := box17503_5_gram759_rightRows.map Grid.ofRows
private theorem box17503_5_gram759_right_eq : splitChild? row17503Orientation.signs box17503_5_gram759_run48 0 0 8 10 (-81885787159369) true = box17503_5_gram759_right := by decide +kernel

private def box17503_5_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram759_left.bind (run row17503Orientation.signs 8 0x921021a991a891a490a4a094a94393a2905292a121a09180a92092a3a94393a2906293819081a28591a492a3a9439381a980))).map Grid.toRows)
private def box17503_5_gram760_run0 : Option (Grid 11) := box17503_5_gram760_run0Rows.map Grid.ofRows
private theorem box17503_5_gram760_run0_eq : (box17503_5_gram759_left.bind (run row17503Orientation.signs 8 0x921021a991a891a490a4a094a94393a2905292a121a09180a92092a3a94393a2906293819081a28591a492a3a9439381a980)) = box17503_5_gram760_run0 := by decide +kernel

private def box17503_5_gram760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram760_run0.bind (run row17503Orientation.signs 8 0x921021a991a891a490a4a094a94393a2905292a121a09180a92092a3a94393a29062))).map Grid.toRows)
private def box17503_5_gram760_run8 : Option (Grid 11) := box17503_5_gram760_run8Rows.map Grid.ofRows
private theorem box17503_5_gram760_run8_eq : (box17503_5_gram760_run0.bind (run row17503Orientation.signs 8 0x921021a991a891a490a4a094a94393a2905292a121a09180a92092a3a94393a29062)) = box17503_5_gram760_run8 := by decide +kernel

private def box17503_5_gram760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram760_run8.bind (run row17503Orientation.signs 8 0x921021a991a891a490a4a094a94393a29052))).map Grid.toRows)
private def box17503_5_gram760_run16 : Option (Grid 11) := box17503_5_gram760_run16Rows.map Grid.ofRows
private theorem box17503_5_gram760_run16_eq : (box17503_5_gram760_run8.bind (run row17503Orientation.signs 8 0x921021a991a891a490a4a094a94393a29052)) = box17503_5_gram760_run16 := by decide +kernel

private def box17503_5_gram760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram760_run16.bind (run row17503Orientation.signs 1 0x9210))).map Grid.toRows)
private def box17503_5_gram760_run24 : Option (Grid 11) := box17503_5_gram760_run24Rows.map Grid.ofRows
private theorem box17503_5_gram760_run24_eq : (box17503_5_gram760_run16.bind (run row17503Orientation.signs 1 0x9210)) = box17503_5_gram760_run24 := by decide +kernel

private theorem box17503_5_gram760_run : box17503_5_gram759_left.bind (run row17503Orientation.signs 25 0x921021a991a891a490a4a094a94393a2905292a121a09180a92092a3a94393a2906293819081a28591a492a3a9439381a980) = box17503_5_gram760_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x921021a991a891a490a4a094a94393a2905292a121a09180a92092a3a94393a2906293819081a28591a492a3a9439381a980 box17503_5_gram760_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x921021a991a891a490a4a094a94393a2905292a121a09180a92092a3a94393a29062 box17503_5_gram760_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x921021a991a891a490a4a094a94393a29052 box17503_5_gram760_run16_eq (box17503_5_gram760_run24_eq)))

def box17503_5_gram760 : Tree 11 := .close 25 0x921021a991a891a490a4a094a94393a2905292a121a09180a92092a3a94393a2906293819081a28591a492a3a9439381a980
private theorem box17503_5_gram760_checked : box17503_5_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram759_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram760_run (by decide +kernel)

private def box17503_5_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram759_right.bind (run row17503Orientation.signs 8 0xa298a285829492a3a9439381438184a082a042a032a0a3104310429692859184954384a140a193814381a08184a0))).map Grid.toRows)
private def box17503_5_gram761_run0 : Option (Grid 11) := box17503_5_gram761_run0Rows.map Grid.ofRows
private theorem box17503_5_gram761_run0_eq : (box17503_5_gram759_right.bind (run row17503Orientation.signs 8 0xa298a285829492a3a9439381438184a082a042a032a0a3104310429692859184954384a140a193814381a08184a0)) = box17503_5_gram761_run0 := by decide +kernel

private def box17503_5_gram761_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram761_run0.bind (run row17503Orientation.signs 8 0xa298a285829492a3a9439381438184a082a042a032a0a310431042969285))).map Grid.toRows)
private def box17503_5_gram761_run8 : Option (Grid 11) := box17503_5_gram761_run8Rows.map Grid.ofRows
private theorem box17503_5_gram761_run8_eq : (box17503_5_gram761_run0.bind (run row17503Orientation.signs 8 0xa298a285829492a3a9439381438184a082a042a032a0a310431042969285)) = box17503_5_gram761_run8 := by decide +kernel

private def box17503_5_gram761_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram761_run8.bind (run row17503Orientation.signs 7 0xa298a285829492a3a94393814381))).map Grid.toRows)
private def box17503_5_gram761_run16 : Option (Grid 11) := box17503_5_gram761_run16Rows.map Grid.ofRows
private theorem box17503_5_gram761_run16_eq : (box17503_5_gram761_run8.bind (run row17503Orientation.signs 7 0xa298a285829492a3a94393814381)) = box17503_5_gram761_run16 := by decide +kernel

private theorem box17503_5_gram761_run : box17503_5_gram759_right.bind (run row17503Orientation.signs 23 0xa298a285829492a3a9439381438184a082a042a032a0a3104310429692859184954384a140a193814381a08184a0) = box17503_5_gram761_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa298a285829492a3a9439381438184a082a042a032a0a3104310429692859184954384a140a193814381a08184a0 box17503_5_gram761_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa298a285829492a3a9439381438184a082a042a032a0a310431042969285 box17503_5_gram761_run8_eq (box17503_5_gram761_run16_eq))

def box17503_5_gram761 : Tree 11 := .close 23 0xa298a285829492a3a9439381438184a082a042a032a0a3104310429692859184954384a140a193814381a08184a0
private theorem box17503_5_gram761_checked : box17503_5_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram759_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram761_run (by decide +kernel)

def box17503_5_gram759 : Tree 11 := .split 51 0x91a4a980908191a49041a98091a49041a98091a490629041a980928591a4954393819041a98091a490629041a98064203210928591a454a395439381904142a021a0a98053a8a28591a454a34381904184a082a0a980a310431053a891a440a1a981a341a041 8 10 (-81885787159369) box17503_5_gram760 box17503_5_gram761
private theorem box17503_5_gram759_checked : box17503_5_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram757_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram759_run box17503_5_gram759_left_eq box17503_5_gram759_right_eq box17503_5_gram760_checked box17503_5_gram761_checked

def box17503_5_gram757 : Tree 11 := .split 19 0x904191a4a980904191a4a980a285906260524081904184a054a082a0a25050a840a1a0818031 1 10 (184029020196662) box17503_5_gram758 box17503_5_gram759
private theorem box17503_5_gram757_checked : box17503_5_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram755_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram757_run box17503_5_gram757_left_eq box17503_5_gram757_right_eq box17503_5_gram758_checked box17503_5_gram759_checked

def box17503_5_gram755 : Tree 11 := .split 0 0x0 1 8 (73159694193337) box17503_5_gram756 box17503_5_gram757
private theorem box17503_5_gram755_checked : box17503_5_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram754_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram755_run box17503_5_gram755_left_eq box17503_5_gram755_right_eq box17503_5_gram756_checked box17503_5_gram757_checked

private def box17503_5_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram754_right.bind (run row17503Orientation.signs 8 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310a285918443818431403184a082a04310a2859041403182a032a0a28591846052438184a082a0a310431050a840a1a081))).map Grid.toRows)
private def box17503_5_gram762_run0 : Option (Grid 11) := box17503_5_gram762_run0Rows.map Grid.ofRows
private theorem box17503_5_gram762_run0_eq : (box17503_5_gram754_right.bind (run row17503Orientation.signs 8 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310a285918443818431403184a082a04310a2859041403182a032a0a28591846052438184a082a0a310431050a840a1a081)) = box17503_5_gram762_run0 := by decide +kernel

private def box17503_5_gram762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram762_run0.bind (run row17503Orientation.signs 8 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310a285918443818431403184a082a04310a2859041403182a032a0a28591846052))).map Grid.toRows)
private def box17503_5_gram762_run8 : Option (Grid 11) := box17503_5_gram762_run8Rows.map Grid.ofRows
private theorem box17503_5_gram762_run8_eq : (box17503_5_gram762_run0.bind (run row17503Orientation.signs 8 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310a285918443818431403184a082a04310a2859041403182a032a0a28591846052)) = box17503_5_gram762_run8 := by decide +kernel

private def box17503_5_gram762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram762_run8.bind (run row17503Orientation.signs 8 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310a285918443818431403184a082a04310))).map Grid.toRows)
private def box17503_5_gram762_run16 : Option (Grid 11) := box17503_5_gram762_run16Rows.map Grid.ofRows
private theorem box17503_5_gram762_run16_eq : (box17503_5_gram762_run8.bind (run row17503Orientation.signs 8 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310a285918443818431403184a082a04310)) = box17503_5_gram762_run16 := by decide +kernel

private def box17503_5_gram762_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram762_run16.bind (run row17503Orientation.signs 8 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310))).map Grid.toRows)
private def box17503_5_gram762_run24 : Option (Grid 11) := box17503_5_gram762_run24Rows.map Grid.ofRows
private theorem box17503_5_gram762_run24_eq : (box17503_5_gram762_run16.bind (run row17503Orientation.signs 8 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310)) = box17503_5_gram762_run24 := by decide +kernel

private def box17503_5_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram762_run24.bind (run row17503Orientation.signs 8 0x429892858431403142a095804310906243819081928591848431))).map Grid.toRows)
private def box17503_5_gram762_run32 : Option (Grid 11) := box17503_5_gram762_run32Rows.map Grid.ofRows
private theorem box17503_5_gram762_run32_eq : (box17503_5_gram762_run24.bind (run row17503Orientation.signs 8 0x429892858431403142a095804310906243819081928591848431)) = box17503_5_gram762_run32 := by decide +kernel

private def box17503_5_gram762_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram762_run32.bind (run row17503Orientation.signs 5 0x429892858431403142a0))).map Grid.toRows)
private def box17503_5_gram762_run40 : Option (Grid 11) := box17503_5_gram762_run40Rows.map Grid.ofRows
private theorem box17503_5_gram762_run40_eq : (box17503_5_gram762_run32.bind (run row17503Orientation.signs 5 0x429892858431403142a0)) = box17503_5_gram762_run40 := by decide +kernel

private theorem box17503_5_gram762_run : box17503_5_gram754_right.bind (run row17503Orientation.signs 45 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310a285918443818431403184a082a04310a2859041403182a032a0a28591846052438184a082a0a310431050a840a1a081) = box17503_5_gram762_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310a285918443818431403184a082a04310a2859041403182a032a0a28591846052438184a082a0a310431050a840a1a081 box17503_5_gram762_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310a285918443818431403184a082a04310a2859041403182a032a0a28591846052 box17503_5_gram762_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310a285918443818431403184a082a04310 box17503_5_gram762_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310 box17503_5_gram762_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x429892858431403142a095804310906243819081928591848431 box17503_5_gram762_run32_eq (box17503_5_gram762_run40_eq)))))

private def box17503_5_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram762_run40 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram762_left : Option (Grid 11) := box17503_5_gram762_leftRows.map Grid.ofRows
private theorem box17503_5_gram762_left_eq : splitChild? row17503Orientation.signs box17503_5_gram762_run40 0 0 1 8 (73159694193337) false = box17503_5_gram762_left := by decide +kernel

private def box17503_5_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram762_run40 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram762_right : Option (Grid 11) := box17503_5_gram762_rightRows.map Grid.ofRows
private theorem box17503_5_gram762_right_eq : splitChild? row17503Orientation.signs box17503_5_gram762_run40 0 0 1 8 (73159694193337) true = box17503_5_gram762_right := by decide +kernel

private def box17503_5_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram762_left.bind (run row17503Orientation.signs 8 0x321021988294329493849184924393814381843132404310))).map Grid.toRows)
private def box17503_5_gram763_run0 : Option (Grid 11) := box17503_5_gram763_run0Rows.map Grid.ofRows
private theorem box17503_5_gram763_run0_eq : (box17503_5_gram762_left.bind (run row17503Orientation.signs 8 0x321021988294329493849184924393814381843132404310)) = box17503_5_gram763_run0 := by decide +kernel

private def box17503_5_gram763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram763_run0.bind (run row17503Orientation.signs 4 0x3210219882943294))).map Grid.toRows)
private def box17503_5_gram763_run8 : Option (Grid 11) := box17503_5_gram763_run8Rows.map Grid.ofRows
private theorem box17503_5_gram763_run8_eq : (box17503_5_gram763_run0.bind (run row17503Orientation.signs 4 0x3210219882943294)) = box17503_5_gram763_run8 := by decide +kernel

private theorem box17503_5_gram763_run : box17503_5_gram762_left.bind (run row17503Orientation.signs 12 0x321021988294329493849184924393814381843132404310) = box17503_5_gram763_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x321021988294329493849184924393814381843132404310 box17503_5_gram763_run0_eq (box17503_5_gram763_run8_eq)

def box17503_5_gram763 : Tree 11 := .close 12 0x321021988294329493849184924393814381843132404310
private theorem box17503_5_gram763_checked : box17503_5_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram762_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram763_run (by decide +kernel)

private def box17503_5_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram762_right.bind (run row17503Orientation.signs 8 0x409880949052403184a09580924393814381908180313240))).map Grid.toRows)
private def box17503_5_gram764_run0 : Option (Grid 11) := box17503_5_gram764_run0Rows.map Grid.ofRows
private theorem box17503_5_gram764_run0_eq : (box17503_5_gram762_right.bind (run row17503Orientation.signs 8 0x409880949052403184a09580924393814381908180313240)) = box17503_5_gram764_run0 := by decide +kernel

private def box17503_5_gram764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram764_run0.bind (run row17503Orientation.signs 4 0x4098809490524031))).map Grid.toRows)
private def box17503_5_gram764_run8 : Option (Grid 11) := box17503_5_gram764_run8Rows.map Grid.ofRows
private theorem box17503_5_gram764_run8_eq : (box17503_5_gram764_run0.bind (run row17503Orientation.signs 4 0x4098809490524031)) = box17503_5_gram764_run8 := by decide +kernel

private theorem box17503_5_gram764_run : box17503_5_gram762_right.bind (run row17503Orientation.signs 12 0x409880949052403184a09580924393814381908180313240) = box17503_5_gram764_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x409880949052403184a09580924393814381908180313240 box17503_5_gram764_run0_eq (box17503_5_gram764_run8_eq)

def box17503_5_gram764 : Tree 11 := .close 12 0x409880949052403184a09580924393814381908180313240
private theorem box17503_5_gram764_checked : box17503_5_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram762_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram764_run (by decide +kernel)

def box17503_5_gram762 : Tree 11 := .split 45 0x429892858431403142a095804310906243819081928591848431403184a0958043109081403121a04310a285918443818431403184a082a04310a2859041403182a032a0a28591846052438184a082a0a310431050a840a1a081 1 8 (73159694193337) box17503_5_gram763 box17503_5_gram764
private theorem box17503_5_gram762_checked : box17503_5_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram754_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram762_run box17503_5_gram762_left_eq box17503_5_gram762_right_eq box17503_5_gram763_checked box17503_5_gram764_checked

def box17503_5_gram754 : Tree 11 := .split 1 0xa041 8 10 (-69117883029707) box17503_5_gram755 box17503_5_gram762
private theorem box17503_5_gram754_checked : box17503_5_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram746_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram754_run box17503_5_gram754_left_eq box17503_5_gram754_right_eq box17503_5_gram755_checked box17503_5_gram762_checked

def box17503_5_gram746 : Tree 11 := .split 1 0x8031 1 10 (171261116067000) box17503_5_gram747 box17503_5_gram754
private theorem box17503_5_gram746_checked : box17503_5_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram744_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram746_run box17503_5_gram746_left_eq box17503_5_gram746_right_eq box17503_5_gram747_checked box17503_5_gram754_checked

def box17503_5_gram744 : Tree 11 := .split 0 0x0 1 8 (48432248166740) box17503_5_gram745 box17503_5_gram746
private theorem box17503_5_gram744_checked : box17503_5_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram743_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram744_run box17503_5_gram744_left_eq box17503_5_gram744_right_eq box17503_5_gram745_checked box17503_5_gram746_checked

private theorem box17503_5_gram765_run : box17503_5_gram743_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram743_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram743_right

private def box17503_5_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram743_right 0 0 1 8 (48432248166740) false).map Grid.toRows)
private def box17503_5_gram765_left : Option (Grid 11) := box17503_5_gram765_leftRows.map Grid.ofRows
private theorem box17503_5_gram765_left_eq : splitChild? row17503Orientation.signs box17503_5_gram743_right 0 0 1 8 (48432248166740) false = box17503_5_gram765_left := by decide +kernel

private def box17503_5_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram743_right 0 0 1 8 (48432248166740) true).map Grid.toRows)
private def box17503_5_gram765_right : Option (Grid 11) := box17503_5_gram765_rightRows.map Grid.ofRows
private theorem box17503_5_gram765_right_eq : splitChild? row17503Orientation.signs box17503_5_gram743_right 0 0 1 8 (48432248166740) true = box17503_5_gram765_right := by decide +kernel

private def box17503_5_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram765_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081))).map Grid.toRows)
private def box17503_5_gram766_run0 : Option (Grid 11) := box17503_5_gram766_run0Rows.map Grid.ofRows
private theorem box17503_5_gram766_run0_eq : (box17503_5_gram765_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081)) = box17503_5_gram766_run0 := by decide +kernel

private theorem box17503_5_gram766_run : box17503_5_gram765_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081) = box17503_5_gram766_run0 :=
  box17503_5_gram766_run0_eq

def box17503_5_gram766 : Tree 11 := .close 4 0xa180a14040a1a081
private theorem box17503_5_gram766_checked : box17503_5_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram765_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram766_run (by decide +kernel)

private def box17503_5_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram765_right.bind (run row17503Orientation.signs 8 0x41a881a4a1848143843184a0a840a1404310a0814031a14043104381a08180418431403184a0a14043104381403184a043104381408184a040a1a0818031))).map Grid.toRows)
private def box17503_5_gram767_run0 : Option (Grid 11) := box17503_5_gram767_run0Rows.map Grid.ofRows
private theorem box17503_5_gram767_run0_eq : (box17503_5_gram765_right.bind (run row17503Orientation.signs 8 0x41a881a4a1848143843184a0a840a1404310a0814031a14043104381a08180418431403184a0a14043104381403184a043104381408184a040a1a0818031)) = box17503_5_gram767_run0 := by decide +kernel

private def box17503_5_gram767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram767_run0.bind (run row17503Orientation.signs 8 0x41a881a4a1848143843184a0a840a1404310a0814031a14043104381a08180418431403184a0a140431043814031))).map Grid.toRows)
private def box17503_5_gram767_run8 : Option (Grid 11) := box17503_5_gram767_run8Rows.map Grid.ofRows
private theorem box17503_5_gram767_run8_eq : (box17503_5_gram767_run0.bind (run row17503Orientation.signs 8 0x41a881a4a1848143843184a0a840a1404310a0814031a14043104381a08180418431403184a0a140431043814031)) = box17503_5_gram767_run8 := by decide +kernel

private def box17503_5_gram767_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram767_run8.bind (run row17503Orientation.signs 8 0x41a881a4a1848143843184a0a840a1404310a0814031a14043104381a081))).map Grid.toRows)
private def box17503_5_gram767_run16 : Option (Grid 11) := box17503_5_gram767_run16Rows.map Grid.ofRows
private theorem box17503_5_gram767_run16_eq : (box17503_5_gram767_run8.bind (run row17503Orientation.signs 8 0x41a881a4a1848143843184a0a840a1404310a0814031a14043104381a081)) = box17503_5_gram767_run16 := by decide +kernel

private def box17503_5_gram767_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram767_run16.bind (run row17503Orientation.signs 7 0x41a881a4a1848143843184a0a840))).map Grid.toRows)
private def box17503_5_gram767_run24 : Option (Grid 11) := box17503_5_gram767_run24Rows.map Grid.ofRows
private theorem box17503_5_gram767_run24_eq : (box17503_5_gram767_run16.bind (run row17503Orientation.signs 7 0x41a881a4a1848143843184a0a840)) = box17503_5_gram767_run24 := by decide +kernel

private theorem box17503_5_gram767_run : box17503_5_gram765_right.bind (run row17503Orientation.signs 31 0x41a881a4a1848143843184a0a840a1404310a0814031a14043104381a08180418431403184a0a14043104381403184a043104381408184a040a1a0818031) = box17503_5_gram767_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x41a881a4a1848143843184a0a840a1404310a0814031a14043104381a08180418431403184a0a14043104381403184a043104381408184a040a1a0818031 box17503_5_gram767_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x41a881a4a1848143843184a0a840a1404310a0814031a14043104381a08180418431403184a0a140431043814031 box17503_5_gram767_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x41a881a4a1848143843184a0a840a1404310a0814031a14043104381a081 box17503_5_gram767_run16_eq (box17503_5_gram767_run24_eq)))

def box17503_5_gram767 : Tree 11 := .close 31 0x41a881a4a1848143843184a0a840a1404310a0814031a14043104381a08180418431403184a0a14043104381403184a043104381408184a040a1a0818031
private theorem box17503_5_gram767_checked : box17503_5_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram765_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram767_run (by decide +kernel)

def box17503_5_gram765 : Tree 11 := .split 0 0x0 1 8 (48432248166740) box17503_5_gram766 box17503_5_gram767
private theorem box17503_5_gram765_checked : box17503_5_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram743_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram765_run box17503_5_gram765_left_eq box17503_5_gram765_right_eq box17503_5_gram766_checked box17503_5_gram767_checked

def box17503_5_gram743 : Tree 11 := .split 1 0xa041 8 10 (-43582074770383) box17503_5_gram744 box17503_5_gram765
private theorem box17503_5_gram743_checked : box17503_5_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram729_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram743_run box17503_5_gram743_left_eq box17503_5_gram743_right_eq box17503_5_gram744_checked box17503_5_gram765_checked

def box17503_5_gram729 : Tree 11 := .split 1 0x8731 1 10 (145725307807677) box17503_5_gram730 box17503_5_gram743
theorem box17503_5_gram729_checked : box17503_5_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram728_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram729_run box17503_5_gram729_left_eq box17503_5_gram729_right_eq box17503_5_gram730_checked box17503_5_gram743_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
