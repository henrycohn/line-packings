module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram483_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_9_gram484_run0 : Option (Grid 11) := box17503_9_gram484_run0Rows.map Grid.ofRows
private theorem box17503_9_gram484_run0_eq : (box17503_9_gram483_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5)) = box17503_9_gram484_run0 := by decide +kernel

private theorem box17503_9_gram484_run : box17503_9_gram483_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5) = box17503_9_gram484_run0 :=
  box17503_9_gram484_run0_eq

private def box17503_9_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram484_run0 0 0 1 8 (52178918559892) false).map Grid.toRows)
private def box17503_9_gram484_left : Option (Grid 11) := box17503_9_gram484_leftRows.map Grid.ofRows
private theorem box17503_9_gram484_left_eq : splitChild? row17503Orientation.signs box17503_9_gram484_run0 0 0 1 8 (52178918559892) false = box17503_9_gram484_left := by decide +kernel

private def box17503_9_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram484_run0 0 0 1 8 (52178918559892) true).map Grid.toRows)
private def box17503_9_gram484_right : Option (Grid 11) := box17503_9_gram484_rightRows.map Grid.ofRows
private theorem box17503_9_gram484_right_eq : splitChild? row17503Orientation.signs box17503_9_gram484_run0 0 0 1 8 (52178918559892) true = box17503_9_gram484_right := by decide +kernel

private def box17503_9_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram484_left.bind (run row17503Orientation.signs 4 0x8671612087312180))).map Grid.toRows)
private def box17503_9_gram485_run0 : Option (Grid 11) := box17503_9_gram485_run0Rows.map Grid.ofRows
private theorem box17503_9_gram485_run0_eq : (box17503_9_gram484_left.bind (run row17503Orientation.signs 4 0x8671612087312180)) = box17503_9_gram485_run0 := by decide +kernel

private theorem box17503_9_gram485_run : box17503_9_gram484_left.bind (run row17503Orientation.signs 4 0x8671612087312180) = box17503_9_gram485_run0 :=
  box17503_9_gram485_run0_eq

private def box17503_9_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram485_run0 0 0 1 10 (123071375937892) false).map Grid.toRows)
private def box17503_9_gram485_left : Option (Grid 11) := box17503_9_gram485_leftRows.map Grid.ofRows
private theorem box17503_9_gram485_left_eq : splitChild? row17503Orientation.signs box17503_9_gram485_run0 0 0 1 10 (123071375937892) false = box17503_9_gram485_left := by decide +kernel

private def box17503_9_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram485_run0 0 0 1 10 (123071375937892) true).map Grid.toRows)
private def box17503_9_gram485_right : Option (Grid 11) := box17503_9_gram485_rightRows.map Grid.ofRows
private theorem box17503_9_gram485_right_eq : splitChild? row17503Orientation.signs box17503_9_gram485_run0 0 0 1 10 (123071375937892) true = box17503_9_gram485_right := by decide +kernel

private def box17503_9_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram485_left.bind (run row17503Orientation.signs 8 0xa041408184a04081a041904184a04081a04184a04081a04184a0408184a0a041408184a1))).map Grid.toRows)
private def box17503_9_gram486_run0 : Option (Grid 11) := box17503_9_gram486_run0Rows.map Grid.ofRows
private theorem box17503_9_gram486_run0_eq : (box17503_9_gram485_left.bind (run row17503Orientation.signs 8 0xa041408184a04081a041904184a04081a04184a04081a04184a0408184a0a041408184a1)) = box17503_9_gram486_run0 := by decide +kernel

private def box17503_9_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram486_run0.bind (run row17503Orientation.signs 8 0xa041408184a04081a041904184a04081a04184a0))).map Grid.toRows)
private def box17503_9_gram486_run8 : Option (Grid 11) := box17503_9_gram486_run8Rows.map Grid.ofRows
private theorem box17503_9_gram486_run8_eq : (box17503_9_gram486_run0.bind (run row17503Orientation.signs 8 0xa041408184a04081a041904184a04081a04184a0)) = box17503_9_gram486_run8 := by decide +kernel

private def box17503_9_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram486_run8.bind (run row17503Orientation.signs 2 0xa0414081))).map Grid.toRows)
private def box17503_9_gram486_run16 : Option (Grid 11) := box17503_9_gram486_run16Rows.map Grid.ofRows
private theorem box17503_9_gram486_run16_eq : (box17503_9_gram486_run8.bind (run row17503Orientation.signs 2 0xa0414081)) = box17503_9_gram486_run16 := by decide +kernel

private theorem box17503_9_gram486_run : box17503_9_gram485_left.bind (run row17503Orientation.signs 18 0xa041408184a04081a041904184a04081a04184a04081a04184a0408184a0a041408184a1) = box17503_9_gram486_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa041408184a04081a041904184a04081a04184a04081a04184a0408184a0a041408184a1 box17503_9_gram486_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa041408184a04081a041904184a04081a04184a0 box17503_9_gram486_run8_eq (box17503_9_gram486_run16_eq))

private def box17503_9_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram486_run16 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram486_left : Option (Grid 11) := box17503_9_gram486_leftRows.map Grid.ofRows
private theorem box17503_9_gram486_left_eq : splitChild? row17503Orientation.signs box17503_9_gram486_run16 0 0 8 10 (-173368048372835) false = box17503_9_gram486_left := by decide +kernel

private def box17503_9_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram486_run16 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram486_right : Option (Grid 11) := box17503_9_gram486_rightRows.map Grid.ofRows
private theorem box17503_9_gram486_right_eq : splitChild? row17503Orientation.signs box17503_9_gram486_run16 0 0 8 10 (-173368048372835) true = box17503_9_gram486_right := by decide +kernel

private def box17503_9_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram486_left.bind (run row17503Orientation.signs 8 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0a980428021806420542082a5a285825450a29062a0814081a041904184a0428092a4918460844281408184a0a9804210))).map Grid.toRows)
private def box17503_9_gram487_run0 : Option (Grid 11) := box17503_9_gram487_run0Rows.map Grid.ofRows
private theorem box17503_9_gram487_run0_eq : (box17503_9_gram486_left.bind (run row17503Orientation.signs 8 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0a980428021806420542082a5a285825450a29062a0814081a041904184a0428092a4918460844281408184a0a9804210)) = box17503_9_gram487_run0 := by decide +kernel

private def box17503_9_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram487_run0.bind (run row17503Orientation.signs 8 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0a980428021806420542082a5a285825450a29062a0814081a041904184a04280))).map Grid.toRows)
private def box17503_9_gram487_run8 : Option (Grid 11) := box17503_9_gram487_run8Rows.map Grid.ofRows
private theorem box17503_9_gram487_run8_eq : (box17503_9_gram487_run0.bind (run row17503Orientation.signs 8 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0a980428021806420542082a5a285825450a29062a0814081a041904184a04280)) = box17503_9_gram487_run8 := by decide +kernel

private def box17503_9_gram487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram487_run8.bind (run row17503Orientation.signs 8 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0a980428021806420542082a5a2858254))).map Grid.toRows)
private def box17503_9_gram487_run16 : Option (Grid 11) := box17503_9_gram487_run16Rows.map Grid.ofRows
private theorem box17503_9_gram487_run16_eq : (box17503_9_gram487_run8.bind (run row17503Orientation.signs 8 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0a980428021806420542082a5a2858254)) = box17503_9_gram487_run16 := by decide +kernel

private def box17503_9_gram487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram487_run16.bind (run row17503Orientation.signs 8 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0))).map Grid.toRows)
private def box17503_9_gram487_run24 : Option (Grid 11) := box17503_9_gram487_run24Rows.map Grid.ofRows
private theorem box17503_9_gram487_run24_eq : (box17503_9_gram487_run16.bind (run row17503Orientation.signs 8 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0)) = box17503_9_gram487_run24 := by decide +kernel

private def box17503_9_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram487_run24.bind (run row17503Orientation.signs 8 0x4296648282a186714280218064206120429682a5a285))).map Grid.toRows)
private def box17503_9_gram487_run32 : Option (Grid 11) := box17503_9_gram487_run32Rows.map Grid.ofRows
private theorem box17503_9_gram487_run32_eq : (box17503_9_gram487_run24.bind (run row17503Orientation.signs 8 0x4296648282a186714280218064206120429682a5a285)) = box17503_9_gram487_run32 := by decide +kernel

private def box17503_9_gram487_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram487_run32.bind (run row17503Orientation.signs 3 0x4296648282a1))).map Grid.toRows)
private def box17503_9_gram487_run40 : Option (Grid 11) := box17503_9_gram487_run40Rows.map Grid.ofRows
private theorem box17503_9_gram487_run40_eq : (box17503_9_gram487_run32.bind (run row17503Orientation.signs 3 0x4296648282a1)) = box17503_9_gram487_run40 := by decide +kernel

private theorem box17503_9_gram487_run : box17503_9_gram486_left.bind (run row17503Orientation.signs 43 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0a980428021806420542082a5a285825450a29062a0814081a041904184a0428092a4918460844281408184a0a9804210) = box17503_9_gram487_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0a980428021806420542082a5a285825450a29062a0814081a041904184a0428092a4918460844281408184a0a9804210 box17503_9_gram487_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0a980428021806420542082a5a285825450a29062a0814081a041904184a04280 box17503_9_gram487_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0a980428021806420542082a5a2858254 box17503_9_gram487_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0 box17503_9_gram487_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x4296648282a186714280218064206120429682a5a285 box17503_9_gram487_run32_eq (box17503_9_gram487_run40_eq)))))

def box17503_9_gram487 : Tree 11 := .close 43 0x4296648282a186714280218064206120429682a5a28592a46194918460848254408184a042a0a980428021806420542082a5a285825450a29062a0814081a041904184a0428092a4918460844281408184a0a9804210
private theorem box17503_9_gram487_checked : box17503_9_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram486_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram487_run (by decide +kernel)

private def box17503_9_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram486_right.bind (run row17503Orientation.signs 8 0x108381a280a2a082218082a5a28582a1a081))).map Grid.toRows)
private def box17503_9_gram488_run0 : Option (Grid 11) := box17503_9_gram488_run0Rows.map Grid.ofRows
private theorem box17503_9_gram488_run0_eq : (box17503_9_gram486_right.bind (run row17503Orientation.signs 8 0x108381a280a2a082218082a5a28582a1a081)) = box17503_9_gram488_run0 := by decide +kernel

private def box17503_9_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram488_run0.bind (run row17503Orientation.signs 1 0x1083))).map Grid.toRows)
private def box17503_9_gram488_run8 : Option (Grid 11) := box17503_9_gram488_run8Rows.map Grid.ofRows
private theorem box17503_9_gram488_run8_eq : (box17503_9_gram488_run0.bind (run row17503Orientation.signs 1 0x1083)) = box17503_9_gram488_run8 := by decide +kernel

private theorem box17503_9_gram488_run : box17503_9_gram486_right.bind (run row17503Orientation.signs 9 0x108381a280a2a082218082a5a28582a1a081) = box17503_9_gram488_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x108381a280a2a082218082a5a28582a1a081 box17503_9_gram488_run0_eq (box17503_9_gram488_run8_eq)

def box17503_9_gram488 : Tree 11 := .close 9 0x108381a280a2a082218082a5a28582a1a081
private theorem box17503_9_gram488_checked : box17503_9_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram486_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram488_run (by decide +kernel)

def box17503_9_gram486 : Tree 11 := .split 18 0xa041408184a04081a041904184a04081a04184a04081a04184a0408184a0a041408184a1 8 10 (-173368048372835) box17503_9_gram487 box17503_9_gram488
private theorem box17503_9_gram486_checked : box17503_9_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram485_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram486_run box17503_9_gram486_left_eq box17503_9_gram486_right_eq box17503_9_gram487_checked box17503_9_gram488_checked

private def box17503_9_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram485_right.bind (run row17503Orientation.signs 8 0xa980a041904143104081867191a461a484a1a371))).map Grid.toRows)
private def box17503_9_gram489_run0 : Option (Grid 11) := box17503_9_gram489_run0Rows.map Grid.ofRows
private theorem box17503_9_gram489_run0_eq : (box17503_9_gram485_right.bind (run row17503Orientation.signs 8 0xa980a041904143104081867191a461a484a1a371)) = box17503_9_gram489_run0 := by decide +kernel

private def box17503_9_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram489_run0.bind (run row17503Orientation.signs 2 0xa980a041))).map Grid.toRows)
private def box17503_9_gram489_run8 : Option (Grid 11) := box17503_9_gram489_run8Rows.map Grid.ofRows
private theorem box17503_9_gram489_run8_eq : (box17503_9_gram489_run0.bind (run row17503Orientation.signs 2 0xa980a041)) = box17503_9_gram489_run8 := by decide +kernel

private theorem box17503_9_gram489_run : box17503_9_gram485_right.bind (run row17503Orientation.signs 10 0xa980a041904143104081867191a461a484a1a371) = box17503_9_gram489_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa980a041904143104081867191a461a484a1a371 box17503_9_gram489_run0_eq (box17503_9_gram489_run8_eq)

private def box17503_9_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram489_run8 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram489_left : Option (Grid 11) := box17503_9_gram489_leftRows.map Grid.ofRows
private theorem box17503_9_gram489_left_eq : splitChild? row17503Orientation.signs box17503_9_gram489_run8 0 0 8 10 (-173368048372835) false = box17503_9_gram489_left := by decide +kernel

private def box17503_9_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram489_run8 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram489_right : Option (Grid 11) := box17503_9_gram489_rightRows.map Grid.ofRows
private theorem box17503_9_gram489_right_eq : splitChild? row17503Orientation.signs box17503_9_gram489_run8 0 0 8 10 (-173368048372835) true = box17503_9_gram489_right := by decide +kernel

private def box17503_9_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram489_left.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a9804280642082a5a2858254518354a14081a041904184a0428053a8a3856084518342814081a04184a0421053a8a385a084408184a0))).map Grid.toRows)
private def box17503_9_gram490_run0 : Option (Grid 11) := box17503_9_gram490_run0Rows.map Grid.ofRows
private theorem box17503_9_gram490_run0_eq : (box17503_9_gram489_left.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a9804280642082a5a2858254518354a14081a041904184a0428053a8a3856084518342814081a04184a0421053a8a385a084408184a0)) = box17503_9_gram490_run0 := by decide +kernel

private def box17503_9_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram490_run0.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a9804280642082a5a2858254518354a14081a041904184a0428053a8a3856084518342814081))).map Grid.toRows)
private def box17503_9_gram490_run8 : Option (Grid 11) := box17503_9_gram490_run8Rows.map Grid.ofRows
private theorem box17503_9_gram490_run8_eq : (box17503_9_gram490_run0.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a9804280642082a5a2858254518354a14081a041904184a0428053a8a3856084518342814081)) = box17503_9_gram490_run8 := by decide +kernel

private def box17503_9_gram490_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram490_run8.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a9804280642082a5a2858254518354a14081a0419041))).map Grid.toRows)
private def box17503_9_gram490_run16 : Option (Grid 11) := box17503_9_gram490_run16Rows.map Grid.ofRows
private theorem box17503_9_gram490_run16_eq : (box17503_9_gram490_run8.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a9804280642082a5a2858254518354a14081a0419041)) = box17503_9_gram490_run16 := by decide +kernel

private def box17503_9_gram490_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram490_run16.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a98042806420))).map Grid.toRows)
private def box17503_9_gram490_run24 : Option (Grid 11) := box17503_9_gram490_run24Rows.map Grid.ofRows
private theorem box17503_9_gram490_run24_eq : (box17503_9_gram490_run16.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a98042806420)) = box17503_9_gram490_run24 := by decide +kernel

private def box17503_9_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram490_run24.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a1))).map Grid.toRows)
private def box17503_9_gram490_run32 : Option (Grid 11) := box17503_9_gram490_run32Rows.map Grid.ofRows
private theorem box17503_9_gram490_run32_eq : (box17503_9_gram490_run24.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a1)) = box17503_9_gram490_run32 := by decide +kernel

private def box17503_9_gram490_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram490_run32.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5))).map Grid.toRows)
private def box17503_9_gram490_run40 : Option (Grid 11) := box17503_9_gram490_run40Rows.map Grid.ofRows
private theorem box17503_9_gram490_run40_eq : (box17503_9_gram490_run32.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5)) = box17503_9_gram490_run40 := by decide +kernel

private def box17503_9_gram490_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram490_run40.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081))).map Grid.toRows)
private def box17503_9_gram490_run48 : Option (Grid 11) := box17503_9_gram490_run48Rows.map Grid.ofRows
private theorem box17503_9_gram490_run48_eq : (box17503_9_gram490_run40.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194608491a24081)) = box17503_9_gram490_run48 := by decide +kernel

private def box17503_9_gram490_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram490_run48.bind (run row17503Orientation.signs 7 0x8642867142808240614084206420))).map Grid.toRows)
private def box17503_9_gram490_run56 : Option (Grid 11) := box17503_9_gram490_run56Rows.map Grid.ofRows
private theorem box17503_9_gram490_run56_eq : (box17503_9_gram490_run48.bind (run row17503Orientation.signs 7 0x8642867142808240614084206420)) = box17503_9_gram490_run56 := by decide +kernel

private theorem box17503_9_gram490_run : box17503_9_gram489_left.bind (run row17503Orientation.signs 63 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a9804280642082a5a2858254518354a14081a041904184a0428053a8a3856084518342814081a04184a0421053a8a385a084408184a0) = box17503_9_gram490_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a9804280642082a5a2858254518354a14081a041904184a0428053a8a3856084518342814081a04184a0421053a8a385a084408184a0 box17503_9_gram490_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a9804280642082a5a2858254518354a14081a041904184a0428053a8a3856084518342814081 box17503_9_gram490_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a9804280642082a5a2858254518354a14081a0419041 box17503_9_gram490_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a98042806420 box17503_9_gram490_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a1 box17503_9_gram490_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5 box17503_9_gram490_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x8642867142808240614084206420429682a5a28592a46194608491a24081 box17503_9_gram490_run48_eq (box17503_9_gram490_run56_eq)))))))

def box17503_9_gram490 : Tree 11 := .close 63 0x8642867142808240614084206420429682a5a28592a46194608491a24081867184a0a980428021806420429682a5a28592a46194918460848254906254a192a14081a041904184a0a9804280642082a5a2858254518354a14081a041904184a0428053a8a3856084518342814081a04184a0421053a8a385a084408184a0
private theorem box17503_9_gram490_checked : box17503_9_gram490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram489_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram490_run (by decide +kernel)

private def box17503_9_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram489_right.bind (run row17503Orientation.signs 3 0x82a5a28592a1))).map Grid.toRows)
private def box17503_9_gram491_run0 : Option (Grid 11) := box17503_9_gram491_run0Rows.map Grid.ofRows
private theorem box17503_9_gram491_run0_eq : (box17503_9_gram489_right.bind (run row17503Orientation.signs 3 0x82a5a28592a1)) = box17503_9_gram491_run0 := by decide +kernel

private theorem box17503_9_gram491_run : box17503_9_gram489_right.bind (run row17503Orientation.signs 3 0x82a5a28592a1) = box17503_9_gram491_run0 :=
  box17503_9_gram491_run0_eq

private def box17503_9_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram491_run0 0 0 1 8 (27789340888157) false).map Grid.toRows)
private def box17503_9_gram491_left : Option (Grid 11) := box17503_9_gram491_leftRows.map Grid.ofRows
private theorem box17503_9_gram491_left_eq : splitChild? row17503Orientation.signs box17503_9_gram491_run0 0 0 1 8 (27789340888157) false = box17503_9_gram491_left := by decide +kernel

private def box17503_9_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram491_run0 0 0 1 8 (27789340888157) true).map Grid.toRows)
private def box17503_9_gram491_right : Option (Grid 11) := box17503_9_gram491_rightRows.map Grid.ofRows
private theorem box17503_9_gram491_right_eq : splitChild? row17503Orientation.signs box17503_9_gram491_run0 0 0 1 8 (27789340888157) true = box17503_9_gram491_right := by decide +kernel

private def box17503_9_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram491_left.bind (run row17503Orientation.signs 8 0x429642819271843164802180431042109781728140818671804187318431))).map Grid.toRows)
private def box17503_9_gram492_run0 : Option (Grid 11) := box17503_9_gram492_run0Rows.map Grid.ofRows
private theorem box17503_9_gram492_run0_eq : (box17503_9_gram491_left.bind (run row17503Orientation.signs 8 0x429642819271843164802180431042109781728140818671804187318431)) = box17503_9_gram492_run0 := by decide +kernel

private def box17503_9_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram492_run0.bind (run row17503Orientation.signs 7 0x4296428192718431648021804310))).map Grid.toRows)
private def box17503_9_gram492_run8 : Option (Grid 11) := box17503_9_gram492_run8Rows.map Grid.ofRows
private theorem box17503_9_gram492_run8_eq : (box17503_9_gram492_run0.bind (run row17503Orientation.signs 7 0x4296428192718431648021804310)) = box17503_9_gram492_run8 := by decide +kernel

private theorem box17503_9_gram492_run : box17503_9_gram491_left.bind (run row17503Orientation.signs 15 0x429642819271843164802180431042109781728140818671804187318431) = box17503_9_gram492_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x429642819271843164802180431042109781728140818671804187318431 box17503_9_gram492_run0_eq (box17503_9_gram492_run8_eq)

def box17503_9_gram492 : Tree 11 := .close 15 0x429642819271843164802180431042109781728140818671804187318431
private theorem box17503_9_gram492_checked : box17503_9_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram491_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram492_run (by decide +kernel)

private def box17503_9_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram491_right.bind (run row17503Orientation.signs 8 0x84104098809490a2a082a281908184a082a02180a94082a5a285825490629281a0814081a04184314280218043104210608484a1408180312180))).map Grid.toRows)
private def box17503_9_gram493_run0 : Option (Grid 11) := box17503_9_gram493_run0Rows.map Grid.ofRows
private theorem box17503_9_gram493_run0_eq : (box17503_9_gram491_right.bind (run row17503Orientation.signs 8 0x84104098809490a2a082a281908184a082a02180a94082a5a285825490629281a0814081a04184314280218043104210608484a1408180312180)) = box17503_9_gram493_run0 := by decide +kernel

private def box17503_9_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram493_run0.bind (run row17503Orientation.signs 8 0x84104098809490a2a082a281908184a082a02180a94082a5a285825490629281a0814081a04184314280))).map Grid.toRows)
private def box17503_9_gram493_run8 : Option (Grid 11) := box17503_9_gram493_run8Rows.map Grid.ofRows
private theorem box17503_9_gram493_run8_eq : (box17503_9_gram493_run0.bind (run row17503Orientation.signs 8 0x84104098809490a2a082a281908184a082a02180a94082a5a285825490629281a0814081a04184314280)) = box17503_9_gram493_run8 := by decide +kernel

private def box17503_9_gram493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram493_run8.bind (run row17503Orientation.signs 8 0x84104098809490a2a082a281908184a082a02180a94082a5a285))).map Grid.toRows)
private def box17503_9_gram493_run16 : Option (Grid 11) := box17503_9_gram493_run16Rows.map Grid.ofRows
private theorem box17503_9_gram493_run16_eq : (box17503_9_gram493_run8.bind (run row17503Orientation.signs 8 0x84104098809490a2a082a281908184a082a02180a94082a5a285)) = box17503_9_gram493_run16 := by decide +kernel

private def box17503_9_gram493_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram493_run16.bind (run row17503Orientation.signs 5 0x84104098809490a2a082))).map Grid.toRows)
private def box17503_9_gram493_run24 : Option (Grid 11) := box17503_9_gram493_run24Rows.map Grid.ofRows
private theorem box17503_9_gram493_run24_eq : (box17503_9_gram493_run16.bind (run row17503Orientation.signs 5 0x84104098809490a2a082)) = box17503_9_gram493_run24 := by decide +kernel

private theorem box17503_9_gram493_run : box17503_9_gram491_right.bind (run row17503Orientation.signs 29 0x84104098809490a2a082a281908184a082a02180a94082a5a285825490629281a0814081a04184314280218043104210608484a1408180312180) = box17503_9_gram493_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x84104098809490a2a082a281908184a082a02180a94082a5a285825490629281a0814081a04184314280218043104210608484a1408180312180 box17503_9_gram493_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x84104098809490a2a082a281908184a082a02180a94082a5a285825490629281a0814081a04184314280 box17503_9_gram493_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x84104098809490a2a082a281908184a082a02180a94082a5a285 box17503_9_gram493_run16_eq (box17503_9_gram493_run24_eq)))

def box17503_9_gram493 : Tree 11 := .close 29 0x84104098809490a2a082a281908184a082a02180a94082a5a285825490629281a0814081a04184314280218043104210608484a1408180312180
private theorem box17503_9_gram493_checked : box17503_9_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram491_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram493_run (by decide +kernel)

def box17503_9_gram491 : Tree 11 := .split 3 0x82a5a28592a1 1 8 (27789340888157) box17503_9_gram492 box17503_9_gram493
private theorem box17503_9_gram491_checked : box17503_9_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram489_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram491_run box17503_9_gram491_left_eq box17503_9_gram491_right_eq box17503_9_gram492_checked box17503_9_gram493_checked

def box17503_9_gram489 : Tree 11 := .split 10 0xa980a041904143104081867191a461a484a1a371 8 10 (-173368048372835) box17503_9_gram490 box17503_9_gram491
private theorem box17503_9_gram489_checked : box17503_9_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram485_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram489_run box17503_9_gram489_left_eq box17503_9_gram489_right_eq box17503_9_gram490_checked box17503_9_gram491_checked

def box17503_9_gram485 : Tree 11 := .split 4 0x8671612087312180 1 10 (123071375937892) box17503_9_gram486 box17503_9_gram489
private theorem box17503_9_gram485_checked : box17503_9_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram484_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram485_run box17503_9_gram485_left_eq box17503_9_gram485_right_eq box17503_9_gram486_checked box17503_9_gram489_checked

private def box17503_9_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram484_right.bind (run row17503Orientation.signs 2 0x21808031))).map Grid.toRows)
private def box17503_9_gram494_run0 : Option (Grid 11) := box17503_9_gram494_run0Rows.map Grid.ofRows
private theorem box17503_9_gram494_run0_eq : (box17503_9_gram484_right.bind (run row17503Orientation.signs 2 0x21808031)) = box17503_9_gram494_run0 := by decide +kernel

private theorem box17503_9_gram494_run : box17503_9_gram484_right.bind (run row17503Orientation.signs 2 0x21808031) = box17503_9_gram494_run0 :=
  box17503_9_gram494_run0_eq

private def box17503_9_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram494_run0 0 0 1 10 (123071375937892) false).map Grid.toRows)
private def box17503_9_gram494_left : Option (Grid 11) := box17503_9_gram494_leftRows.map Grid.ofRows
private theorem box17503_9_gram494_left_eq : splitChild? row17503Orientation.signs box17503_9_gram494_run0 0 0 1 10 (123071375937892) false = box17503_9_gram494_left := by decide +kernel

private def box17503_9_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram494_run0 0 0 1 10 (123071375937892) true).map Grid.toRows)
private def box17503_9_gram494_right : Option (Grid 11) := box17503_9_gram494_rightRows.map Grid.ofRows
private theorem box17503_9_gram494_right_eq : splitChild? row17503Orientation.signs box17503_9_gram494_run0 0 0 1 10 (123071375937892) true = box17503_9_gram494_right := by decide +kernel

private def box17503_9_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram494_left.bind (run row17503Orientation.signs 4 0xa0414210408184a1))).map Grid.toRows)
private def box17503_9_gram495_run0 : Option (Grid 11) := box17503_9_gram495_run0Rows.map Grid.ofRows
private theorem box17503_9_gram495_run0_eq : (box17503_9_gram494_left.bind (run row17503Orientation.signs 4 0xa0414210408184a1)) = box17503_9_gram495_run0 := by decide +kernel

private theorem box17503_9_gram495_run : box17503_9_gram494_left.bind (run row17503Orientation.signs 4 0xa0414210408184a1) = box17503_9_gram495_run0 :=
  box17503_9_gram495_run0_eq

private def box17503_9_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram495_run0 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram495_left : Option (Grid 11) := box17503_9_gram495_leftRows.map Grid.ofRows
private theorem box17503_9_gram495_left_eq : splitChild? row17503Orientation.signs box17503_9_gram495_run0 0 0 8 10 (-173368048372835) false = box17503_9_gram495_left := by decide +kernel

private def box17503_9_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram495_run0 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram495_right : Option (Grid 11) := box17503_9_gram495_rightRows.map Grid.ofRows
private theorem box17503_9_gram495_right_eq : splitChild? row17503Orientation.signs box17503_9_gram495_run0 0 0 8 10 (-173368048372835) true = box17503_9_gram495_right := by decide +kernel

private def box17503_9_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram495_left.bind (run row17503Orientation.signs 8 0x918484a0a980a04190419084408184a0))).map Grid.toRows)
private def box17503_9_gram496_run0 : Option (Grid 11) := box17503_9_gram496_run0Rows.map Grid.ofRows
private theorem box17503_9_gram496_run0_eq : (box17503_9_gram495_left.bind (run row17503Orientation.signs 8 0x918484a0a980a04190419084408184a0)) = box17503_9_gram496_run0 := by decide +kernel

private theorem box17503_9_gram496_run : box17503_9_gram495_left.bind (run row17503Orientation.signs 8 0x918484a0a980a04190419084408184a0) = box17503_9_gram496_run0 :=
  box17503_9_gram496_run0_eq

private def box17503_9_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram496_run0 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram496_left : Option (Grid 11) := box17503_9_gram496_leftRows.map Grid.ofRows
private theorem box17503_9_gram496_left_eq : splitChild? row17503Orientation.signs box17503_9_gram496_run0 0 0 1 8 (76568496231627) false = box17503_9_gram496_left := by decide +kernel

private def box17503_9_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram496_run0 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram496_right : Option (Grid 11) := box17503_9_gram496_rightRows.map Grid.ofRows
private theorem box17503_9_gram496_right_eq : splitChild? row17503Orientation.signs box17503_9_gram496_run0 0 0 1 8 (76568496231627) true = box17503_9_gram496_right := by decide +kernel

private def box17503_9_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram496_left.bind (run row17503Orientation.signs 8 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a1728184a082a0a980428021806420729682a5a28592a49084825474a17481a081a041904184a0a980428084a142a140818031))).map Grid.toRows)
private def box17503_9_gram497_run0 : Option (Grid 11) := box17503_9_gram497_run0Rows.map Grid.ofRows
private theorem box17503_9_gram497_run0_eq : (box17503_9_gram496_left.bind (run row17503Orientation.signs 8 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a1728184a082a0a980428021806420729682a5a28592a49084825474a17481a081a041904184a0a980428084a142a140818031)) = box17503_9_gram497_run0 := by decide +kernel

private def box17503_9_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram497_run0.bind (run row17503Orientation.signs 8 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a1728184a082a0a980428021806420729682a5a28592a49084825474a17481a081a041))).map Grid.toRows)
private def box17503_9_gram497_run8 : Option (Grid 11) := box17503_9_gram497_run8Rows.map Grid.ofRows
private theorem box17503_9_gram497_run8_eq : (box17503_9_gram497_run0.bind (run row17503Orientation.signs 8 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a1728184a082a0a980428021806420729682a5a28592a49084825474a17481a081a041)) = box17503_9_gram497_run8 := by decide +kernel

private def box17503_9_gram497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram497_run8.bind (run row17503Orientation.signs 8 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a1728184a082a0a980428021806420729682a5))).map Grid.toRows)
private def box17503_9_gram497_run16 : Option (Grid 11) := box17503_9_gram497_run16Rows.map Grid.ofRows
private theorem box17503_9_gram497_run16_eq : (box17503_9_gram497_run8.bind (run row17503Orientation.signs 8 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a1728184a082a0a980428021806420729682a5)) = box17503_9_gram497_run16 := by decide +kernel

private def box17503_9_gram497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram497_run16.bind (run row17503Orientation.signs 8 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a17281))).map Grid.toRows)
private def box17503_9_gram497_run24 : Option (Grid 11) := box17503_9_gram497_run24Rows.map Grid.ofRows
private theorem box17503_9_gram497_run24_eq : (box17503_9_gram497_run16.bind (run row17503Orientation.signs 8 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a17281)) = box17503_9_gram497_run24 := by decide +kernel

private def box17503_9_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram497_run24.bind (run row17503Orientation.signs 8 0x8462864286718721428021808240612072964276))).map Grid.toRows)
private def box17503_9_gram497_run32 : Option (Grid 11) := box17503_9_gram497_run32Rows.map Grid.ofRows
private theorem box17503_9_gram497_run32_eq : (box17503_9_gram497_run24.bind (run row17503Orientation.signs 8 0x8462864286718721428021808240612072964276)) = box17503_9_gram497_run32 := by decide +kernel

private def box17503_9_gram497_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram497_run32.bind (run row17503Orientation.signs 2 0x84628642))).map Grid.toRows)
private def box17503_9_gram497_run40 : Option (Grid 11) := box17503_9_gram497_run40Rows.map Grid.ofRows
private theorem box17503_9_gram497_run40_eq : (box17503_9_gram497_run32.bind (run row17503Orientation.signs 2 0x84628642)) = box17503_9_gram497_run40 := by decide +kernel

private theorem box17503_9_gram497_run : box17503_9_gram496_left.bind (run row17503Orientation.signs 42 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a1728184a082a0a980428021806420729682a5a28592a49084825474a17481a081a041904184a0a980428084a142a140818031) = box17503_9_gram497_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a1728184a082a0a980428021806420729682a5a28592a49084825474a17481a081a041904184a0a980428084a142a140818031 box17503_9_gram497_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a1728184a082a0a980428021806420729682a5a28592a49084825474a17481a081a041 box17503_9_gram497_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a1728184a082a0a980428021806420729682a5 box17503_9_gram497_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a17281 box17503_9_gram497_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8462864286718721428021808240612072964276 box17503_9_gram497_run32_eq (box17503_9_gram497_run40_eq)))))

def box17503_9_gram497 : Tree 11 := .close 42 0x846286428671872142802180824061207296427682a5a28592a4619491a2976282a1728184a082a0a980428021806420729682a5a28592a49084825474a17481a081a041904184a0a980428084a142a140818031
private theorem box17503_9_gram497_checked : box17503_9_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram496_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram497_run (by decide +kernel)

private def box17503_9_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram496_right.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a9729682a5a28592a18231a98021806120321082a5a2859084825474a17481908184a04280218091a884a190a1a08140818031))).map Grid.toRows)
private def box17503_9_gram498_run0 : Option (Grid 11) := box17503_9_gram498_run0Rows.map Grid.ofRows
private theorem box17503_9_gram498_run0_eq : (box17503_9_gram496_right.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a9729682a5a28592a18231a98021806120321082a5a2859084825474a17481908184a04280218091a884a190a1a08140818031)) = box17503_9_gram498_run0 := by decide +kernel

private def box17503_9_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram498_run0.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a9729682a5a28592a18231a98021806120321082a5a2859084825474a17481908184a0))).map Grid.toRows)
private def box17503_9_gram498_run8 : Option (Grid 11) := box17503_9_gram498_run8Rows.map Grid.ofRows
private theorem box17503_9_gram498_run8_eq : (box17503_9_gram498_run0.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a9729682a5a28592a18231a98021806120321082a5a2859084825474a17481908184a0)) = box17503_9_gram498_run8 := by decide +kernel

private def box17503_9_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram498_run8.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a9729682a5a28592a18231a980218061203210))).map Grid.toRows)
private def box17503_9_gram498_run16 : Option (Grid 11) := box17503_9_gram498_run16Rows.map Grid.ofRows
private theorem box17503_9_gram498_run16_eq : (box17503_9_gram498_run8.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a9729682a5a28592a18231a980218061203210)) = box17503_9_gram498_run16 := by decide +kernel

private def box17503_9_gram498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram498_run16.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a97296))).map Grid.toRows)
private def box17503_9_gram498_run24 : Option (Grid 11) := box17503_9_gram498_run24Rows.map Grid.ofRows
private theorem box17503_9_gram498_run24_eq : (box17503_9_gram498_run16.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a97296)) = box17503_9_gram498_run24 := by decide +kernel

private def box17503_9_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram498_run24.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a2856194))).map Grid.toRows)
private def box17503_9_gram498_run32 : Option (Grid 11) := box17503_9_gram498_run32Rows.map Grid.ofRows
private theorem box17503_9_gram498_run32_eq : (box17503_9_gram498_run24.bind (run row17503Orientation.signs 8 0x86428671872142802180824084207296427682a5a2856194)) = box17503_9_gram498_run32 := by decide +kernel

private def box17503_9_gram498_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram498_run32.bind (run row17503Orientation.signs 4 0x8642867187214280))).map Grid.toRows)
private def box17503_9_gram498_run40 : Option (Grid 11) := box17503_9_gram498_run40Rows.map Grid.ofRows
private theorem box17503_9_gram498_run40_eq : (box17503_9_gram498_run32.bind (run row17503Orientation.signs 4 0x8642867187214280)) = box17503_9_gram498_run40 := by decide +kernel

private theorem box17503_9_gram498_run : box17503_9_gram496_right.bind (run row17503Orientation.signs 44 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a9729682a5a28592a18231a98021806120321082a5a2859084825474a17481908184a04280218091a884a190a1a08140818031) = box17503_9_gram498_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a9729682a5a28592a18231a98021806120321082a5a2859084825474a17481908184a04280218091a884a190a1a08140818031 box17503_9_gram498_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a9729682a5a28592a18231a98021806120321082a5a2859084825474a17481908184a0 box17503_9_gram498_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a9729682a5a28592a18231a980218061203210 box17503_9_gram498_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a97296 box17503_9_gram498_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x86428671872142802180824084207296427682a5a2856194 box17503_9_gram498_run32_eq (box17503_9_gram498_run40_eq)))))

def box17503_9_gram498 : Tree 11 := .close 44 0x86428671872142802180824084207296427682a5a285619491a2976292a172a18231321064a9729682a5a28592a18231a98021806120321082a5a2859084825474a17481908184a04280218091a884a190a1a08140818031
private theorem box17503_9_gram498_checked : box17503_9_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram496_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram498_run (by decide +kernel)

def box17503_9_gram496 : Tree 11 := .split 8 0x918484a0a980a04190419084408184a0 1 8 (76568496231627) box17503_9_gram497 box17503_9_gram498
private theorem box17503_9_gram496_checked : box17503_9_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram495_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram496_run box17503_9_gram496_left_eq box17503_9_gram496_right_eq box17503_9_gram497_checked box17503_9_gram498_checked

private def box17503_9_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram495_right.bind (run row17503Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box17503_9_gram499_run0 : Option (Grid 11) := box17503_9_gram499_run0Rows.map Grid.ofRows
private theorem box17503_9_gram499_run0_eq : (box17503_9_gram495_right.bind (run row17503Orientation.signs 1 0x42a1)) = box17503_9_gram499_run0 := by decide +kernel

private theorem box17503_9_gram499_run : box17503_9_gram495_right.bind (run row17503Orientation.signs 1 0x42a1) = box17503_9_gram499_run0 :=
  box17503_9_gram499_run0_eq

private def box17503_9_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram499_run0 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram499_left : Option (Grid 11) := box17503_9_gram499_leftRows.map Grid.ofRows
private theorem box17503_9_gram499_left_eq : splitChild? row17503Orientation.signs box17503_9_gram499_run0 0 0 1 8 (76568496231627) false = box17503_9_gram499_left := by decide +kernel

private def box17503_9_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram499_run0 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram499_right : Option (Grid 11) := box17503_9_gram499_rightRows.map Grid.ofRows
private theorem box17503_9_gram499_right_eq : splitChild? row17503Orientation.signs box17503_9_gram499_run0 0 0 1 8 (76568496231627) true = box17503_9_gram499_right := by decide +kernel

private def box17503_9_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram499_left.bind (run row17503Orientation.signs 8 0x86424281842184a082a021a064204296927682a5a28560848692a08292a182a172a1a281a9802180642021a882a5a28591849084825460524081904184a0428050a8a08140818031))).map Grid.toRows)
private def box17503_9_gram500_run0 : Option (Grid 11) := box17503_9_gram500_run0Rows.map Grid.ofRows
private theorem box17503_9_gram500_run0_eq : (box17503_9_gram499_left.bind (run row17503Orientation.signs 8 0x86424281842184a082a021a064204296927682a5a28560848692a08292a182a172a1a281a9802180642021a882a5a28591849084825460524081904184a0428050a8a08140818031)) = box17503_9_gram500_run0 := by decide +kernel

private def box17503_9_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram500_run0.bind (run row17503Orientation.signs 8 0x86424281842184a082a021a064204296927682a5a28560848692a08292a182a172a1a281a9802180642021a882a5a2859184908482546052))).map Grid.toRows)
private def box17503_9_gram500_run8 : Option (Grid 11) := box17503_9_gram500_run8Rows.map Grid.ofRows
private theorem box17503_9_gram500_run8_eq : (box17503_9_gram500_run0.bind (run row17503Orientation.signs 8 0x86424281842184a082a021a064204296927682a5a28560848692a08292a182a172a1a281a9802180642021a882a5a2859184908482546052)) = box17503_9_gram500_run8 := by decide +kernel

private def box17503_9_gram500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram500_run8.bind (run row17503Orientation.signs 8 0x86424281842184a082a021a064204296927682a5a28560848692a08292a182a172a1a281a9802180))).map Grid.toRows)
private def box17503_9_gram500_run16 : Option (Grid 11) := box17503_9_gram500_run16Rows.map Grid.ofRows
private theorem box17503_9_gram500_run16_eq : (box17503_9_gram500_run8.bind (run row17503Orientation.signs 8 0x86424281842184a082a021a064204296927682a5a28560848692a08292a182a172a1a281a9802180)) = box17503_9_gram500_run16 := by decide +kernel

private def box17503_9_gram500_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram500_run16.bind (run row17503Orientation.signs 8 0x86424281842184a082a021a064204296927682a5a2856084))).map Grid.toRows)
private def box17503_9_gram500_run24 : Option (Grid 11) := box17503_9_gram500_run24Rows.map Grid.ofRows
private theorem box17503_9_gram500_run24_eq : (box17503_9_gram500_run16.bind (run row17503Orientation.signs 8 0x86424281842184a082a021a064204296927682a5a2856084)) = box17503_9_gram500_run24 := by decide +kernel

private def box17503_9_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram500_run24.bind (run row17503Orientation.signs 4 0x86424281842184a0))).map Grid.toRows)
private def box17503_9_gram500_run32 : Option (Grid 11) := box17503_9_gram500_run32Rows.map Grid.ofRows
private theorem box17503_9_gram500_run32_eq : (box17503_9_gram500_run24.bind (run row17503Orientation.signs 4 0x86424281842184a0)) = box17503_9_gram500_run32 := by decide +kernel

private theorem box17503_9_gram500_run : box17503_9_gram499_left.bind (run row17503Orientation.signs 36 0x86424281842184a082a021a064204296927682a5a28560848692a08292a182a172a1a281a9802180642021a882a5a28591849084825460524081904184a0428050a8a08140818031) = box17503_9_gram500_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x86424281842184a082a021a064204296927682a5a28560848692a08292a182a172a1a281a9802180642021a882a5a28591849084825460524081904184a0428050a8a08140818031 box17503_9_gram500_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x86424281842184a082a021a064204296927682a5a28560848692a08292a182a172a1a281a9802180642021a882a5a2859184908482546052 box17503_9_gram500_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x86424281842184a082a021a064204296927682a5a28560848692a08292a182a172a1a281a9802180 box17503_9_gram500_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x86424281842184a082a021a064204296927682a5a2856084 box17503_9_gram500_run24_eq (box17503_9_gram500_run32_eq))))

def box17503_9_gram500 : Tree 11 := .close 36 0x86424281842184a082a021a064204296927682a5a28560848692a08292a182a172a1a281a9802180642021a882a5a28591849084825460524081904184a0428050a8a08140818031
private theorem box17503_9_gram500_checked : box17503_9_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram499_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram500_run (by decide +kernel)

private def box17503_9_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram499_right.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a0a9806480218082a5a28590a48692a082508292a182a0218082a5a28582a0a98082a5a285918490848254605284a0428050a884a1a081408190418031))).map Grid.toRows)
private def box17503_9_gram501_run0 : Option (Grid 11) := box17503_9_gram501_run0Rows.map Grid.ofRows
private theorem box17503_9_gram501_run0_eq : (box17503_9_gram499_right.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a0a9806480218082a5a28590a48692a082508292a182a0218082a5a28582a0a98082a5a285918490848254605284a0428050a884a1a081408190418031)) = box17503_9_gram501_run0 := by decide +kernel

private def box17503_9_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram501_run0.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a0a9806480218082a5a28590a48692a082508292a182a0218082a5a28582a0a98082a5a2859184908482546052))).map Grid.toRows)
private def box17503_9_gram501_run8 : Option (Grid 11) := box17503_9_gram501_run8Rows.map Grid.ofRows
private theorem box17503_9_gram501_run8_eq : (box17503_9_gram501_run0.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a0a9806480218082a5a28590a48692a082508292a182a0218082a5a28582a0a98082a5a2859184908482546052)) = box17503_9_gram501_run8 := by decide +kernel

private def box17503_9_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram501_run8.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a0a9806480218082a5a28590a48692a082508292a182a0218082a5a285))).map Grid.toRows)
private def box17503_9_gram501_run16 : Option (Grid 11) := box17503_9_gram501_run16Rows.map Grid.ofRows
private theorem box17503_9_gram501_run16_eq : (box17503_9_gram501_run8.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a0a9806480218082a5a28590a48692a082508292a182a0218082a5a285)) = box17503_9_gram501_run16 := by decide +kernel

private def box17503_9_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram501_run16.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a0a9806480218082a5a28590a4))).map Grid.toRows)
private def box17503_9_gram501_run24 : Option (Grid 11) := box17503_9_gram501_run24Rows.map Grid.ofRows
private theorem box17503_9_gram501_run24_eq : (box17503_9_gram501_run16.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a0a9806480218082a5a28590a4)) = box17503_9_gram501_run24 := by decide +kernel

private def box17503_9_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram501_run24.bind (run row17503Orientation.signs 6 0x806486926082605292a14081))).map Grid.toRows)
private def box17503_9_gram501_run32 : Option (Grid 11) := box17503_9_gram501_run32Rows.map Grid.ofRows
private theorem box17503_9_gram501_run32_eq : (box17503_9_gram501_run24.bind (run row17503Orientation.signs 6 0x806486926082605292a14081)) = box17503_9_gram501_run32 := by decide +kernel

private theorem box17503_9_gram501_run : box17503_9_gram499_right.bind (run row17503Orientation.signs 38 0x806486926082605292a1408184a082a0a9806480218082a5a28590a48692a082508292a182a0218082a5a28582a0a98082a5a285918490848254605284a0428050a884a1a081408190418031) = box17503_9_gram501_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x806486926082605292a1408184a082a0a9806480218082a5a28590a48692a082508292a182a0218082a5a28582a0a98082a5a285918490848254605284a0428050a884a1a081408190418031 box17503_9_gram501_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x806486926082605292a1408184a082a0a9806480218082a5a28590a48692a082508292a182a0218082a5a28582a0a98082a5a2859184908482546052 box17503_9_gram501_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x806486926082605292a1408184a082a0a9806480218082a5a28590a48692a082508292a182a0218082a5a285 box17503_9_gram501_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x806486926082605292a1408184a082a0a9806480218082a5a28590a4 box17503_9_gram501_run24_eq (box17503_9_gram501_run32_eq))))

def box17503_9_gram501 : Tree 11 := .close 38 0x806486926082605292a1408184a082a0a9806480218082a5a28590a48692a082508292a182a0218082a5a28582a0a98082a5a285918490848254605284a0428050a884a1a081408190418031
private theorem box17503_9_gram501_checked : box17503_9_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram499_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram501_run (by decide +kernel)

def box17503_9_gram499 : Tree 11 := .split 1 0x42a1 1 8 (76568496231627) box17503_9_gram500 box17503_9_gram501
private theorem box17503_9_gram499_checked : box17503_9_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram495_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram499_run box17503_9_gram499_left_eq box17503_9_gram499_right_eq box17503_9_gram500_checked box17503_9_gram501_checked

def box17503_9_gram495 : Tree 11 := .split 4 0xa0414210408184a1 8 10 (-173368048372835) box17503_9_gram496 box17503_9_gram499
private theorem box17503_9_gram495_checked : box17503_9_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram494_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram495_run box17503_9_gram495_left_eq box17503_9_gram495_right_eq box17503_9_gram496_checked box17503_9_gram499_checked

private def box17503_9_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram494_right.bind (run row17503Orientation.signs 5 0x42a14210408191a484a1))).map Grid.toRows)
private def box17503_9_gram502_run0 : Option (Grid 11) := box17503_9_gram502_run0Rows.map Grid.ofRows
private theorem box17503_9_gram502_run0_eq : (box17503_9_gram494_right.bind (run row17503Orientation.signs 5 0x42a14210408191a484a1)) = box17503_9_gram502_run0 := by decide +kernel

private theorem box17503_9_gram502_run : box17503_9_gram494_right.bind (run row17503Orientation.signs 5 0x42a14210408191a484a1) = box17503_9_gram502_run0 :=
  box17503_9_gram502_run0_eq

private def box17503_9_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram502_run0 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram502_left : Option (Grid 11) := box17503_9_gram502_leftRows.map Grid.ofRows
private theorem box17503_9_gram502_left_eq : splitChild? row17503Orientation.signs box17503_9_gram502_run0 0 0 8 10 (-173368048372835) false = box17503_9_gram502_left := by decide +kernel

private def box17503_9_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram502_run0 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram502_right : Option (Grid 11) := box17503_9_gram502_rightRows.map Grid.ofRows
private theorem box17503_9_gram502_right_eq : splitChild? row17503Orientation.signs box17503_9_gram502_run0 0 0 8 10 (-173368048372835) true = box17503_9_gram502_right := by decide +kernel

private def box17503_9_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram502_left.bind (run row17503Orientation.signs 8 0x429664a992a184a0a9809081a041904191a8))).map Grid.toRows)
private def box17503_9_gram503_run0 : Option (Grid 11) := box17503_9_gram503_run0Rows.map Grid.ofRows
private theorem box17503_9_gram503_run0_eq : (box17503_9_gram502_left.bind (run row17503Orientation.signs 8 0x429664a992a184a0a9809081a041904191a8)) = box17503_9_gram503_run0 := by decide +kernel

private def box17503_9_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram503_run0.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_9_gram503_run8 : Option (Grid 11) := box17503_9_gram503_run8Rows.map Grid.ofRows
private theorem box17503_9_gram503_run8_eq : (box17503_9_gram503_run0.bind (run row17503Orientation.signs 1 0x4296)) = box17503_9_gram503_run8 := by decide +kernel

private theorem box17503_9_gram503_run : box17503_9_gram502_left.bind (run row17503Orientation.signs 9 0x429664a992a184a0a9809081a041904191a8) = box17503_9_gram503_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x429664a992a184a0a9809081a041904191a8 box17503_9_gram503_run0_eq (box17503_9_gram503_run8_eq)

private def box17503_9_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram503_run8 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram503_left : Option (Grid 11) := box17503_9_gram503_leftRows.map Grid.ofRows
private theorem box17503_9_gram503_left_eq : splitChild? row17503Orientation.signs box17503_9_gram503_run8 0 0 1 8 (76568496231627) false = box17503_9_gram503_left := by decide +kernel

private def box17503_9_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram503_run8 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram503_right : Option (Grid 11) := box17503_9_gram503_rightRows.map Grid.ofRows
private theorem box17503_9_gram503_right_eq : splitChild? row17503Orientation.signs box17503_9_gram503_run8 0 0 1 8 (76568496231627) true = box17503_9_gram503_right := by decide +kernel

private def box17503_9_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram503_left.bind (run row17503Orientation.signs 8 0x862082a5a28560848692928184a02180824082a5a285428140818031))).map Grid.toRows)
private def box17503_9_gram504_run0 : Option (Grid 11) := box17503_9_gram504_run0Rows.map Grid.ofRows
private theorem box17503_9_gram504_run0_eq : (box17503_9_gram503_left.bind (run row17503Orientation.signs 8 0x862082a5a28560848692928184a02180824082a5a285428140818031)) = box17503_9_gram504_run0 := by decide +kernel

private def box17503_9_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram504_run0.bind (run row17503Orientation.signs 6 0x862082a5a285608486929281))).map Grid.toRows)
private def box17503_9_gram504_run8 : Option (Grid 11) := box17503_9_gram504_run8Rows.map Grid.ofRows
private theorem box17503_9_gram504_run8_eq : (box17503_9_gram504_run0.bind (run row17503Orientation.signs 6 0x862082a5a285608486929281)) = box17503_9_gram504_run8 := by decide +kernel

private theorem box17503_9_gram504_run : box17503_9_gram503_left.bind (run row17503Orientation.signs 14 0x862082a5a28560848692928184a02180824082a5a285428140818031) = box17503_9_gram504_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x862082a5a28560848692928184a02180824082a5a285428140818031 box17503_9_gram504_run0_eq (box17503_9_gram504_run8_eq)

def box17503_9_gram504 : Tree 11 := .close 14 0x862082a5a28560848692928184a02180824082a5a285428140818031
private theorem box17503_9_gram504_checked : box17503_9_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram503_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram504_run (by decide +kernel)

private def box17503_9_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram503_right.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5a2856194869292a1827172612180612064a9729682a5a2856194825492a1a9804280218091a890a8a081908140818031))).map Grid.toRows)
private def box17503_9_gram505_run0 : Option (Grid 11) := box17503_9_gram505_run0Rows.map Grid.ofRows
private theorem box17503_9_gram505_run0_eq : (box17503_9_gram503_right.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5a2856194869292a1827172612180612064a9729682a5a2856194825492a1a9804280218091a890a8a081908140818031)) = box17503_9_gram505_run0 := by decide +kernel

private def box17503_9_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram505_run0.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5a2856194869292a1827172612180612064a9729682a5a2856194825492a1a980))).map Grid.toRows)
private def box17503_9_gram505_run8 : Option (Grid 11) := box17503_9_gram505_run8Rows.map Grid.ofRows
private theorem box17503_9_gram505_run8_eq : (box17503_9_gram505_run0.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5a2856194869292a1827172612180612064a9729682a5a2856194825492a1a980)) = box17503_9_gram505_run8 := by decide +kernel

private def box17503_9_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram505_run8.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5a2856194869292a18271726121806120))).map Grid.toRows)
private def box17503_9_gram505_run16 : Option (Grid 11) := box17503_9_gram505_run16Rows.map Grid.ofRows
private theorem box17503_9_gram505_run16_eq : (box17503_9_gram505_run8.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5a2856194869292a18271726121806120)) = box17503_9_gram505_run16 := by decide +kernel

private def box17503_9_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram505_run16.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5))).map Grid.toRows)
private def box17503_9_gram505_run24 : Option (Grid 11) := box17503_9_gram505_run24Rows.map Grid.ofRows
private theorem box17503_9_gram505_run24_eq : (box17503_9_gram505_run16.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5)) = box17503_9_gram505_run24 := by decide +kernel

private theorem box17503_9_gram505_run : box17503_9_gram503_right.bind (run row17503Orientation.signs 32 0x8621218082408420612021a9429682a5a2856194869292a1827172612180612064a9729682a5a2856194825492a1a9804280218091a890a8a081908140818031) = box17503_9_gram505_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8621218082408420612021a9429682a5a2856194869292a1827172612180612064a9729682a5a2856194825492a1a9804280218091a890a8a081908140818031 box17503_9_gram505_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8621218082408420612021a9429682a5a2856194869292a1827172612180612064a9729682a5a2856194825492a1a980 box17503_9_gram505_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8621218082408420612021a9429682a5a2856194869292a18271726121806120 box17503_9_gram505_run16_eq (box17503_9_gram505_run24_eq)))

def box17503_9_gram505 : Tree 11 := .close 32 0x8621218082408420612021a9429682a5a2856194869292a1827172612180612064a9729682a5a2856194825492a1a9804280218091a890a8a081908140818031
private theorem box17503_9_gram505_checked : box17503_9_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram503_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram505_run (by decide +kernel)

def box17503_9_gram503 : Tree 11 := .split 9 0x429664a992a184a0a9809081a041904191a8 1 8 (76568496231627) box17503_9_gram504 box17503_9_gram505
private theorem box17503_9_gram503_checked : box17503_9_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram502_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram503_run box17503_9_gram503_left_eq box17503_9_gram503_right_eq box17503_9_gram504_checked box17503_9_gram505_checked

private def box17503_9_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram502_right.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_9_gram506_run0 : Option (Grid 11) := box17503_9_gram506_run0Rows.map Grid.ofRows
private theorem box17503_9_gram506_run0_eq : (box17503_9_gram502_right.bind (run row17503Orientation.signs 1 0x3210)) = box17503_9_gram506_run0 := by decide +kernel

private theorem box17503_9_gram506_run : box17503_9_gram502_right.bind (run row17503Orientation.signs 1 0x3210) = box17503_9_gram506_run0 :=
  box17503_9_gram506_run0_eq

private def box17503_9_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram506_run0 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram506_left : Option (Grid 11) := box17503_9_gram506_leftRows.map Grid.ofRows
private theorem box17503_9_gram506_left_eq : splitChild? row17503Orientation.signs box17503_9_gram506_run0 0 0 1 8 (76568496231627) false = box17503_9_gram506_left := by decide +kernel

private def box17503_9_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram506_run0 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram506_right : Option (Grid 11) := box17503_9_gram506_rightRows.map Grid.ofRows
private theorem box17503_9_gram506_right_eq : splitChild? row17503Orientation.signs box17503_9_gram506_run0 0 0 1 8 (76568496231627) true = box17503_9_gram506_right := by decide +kernel

private def box17503_9_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram506_left.bind (run row17503Orientation.signs 8 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a182a0a980958021806420a2856052408184a082a0428050a882a5a2858254a08190814081a0419041428084a140818031))).map Grid.toRows)
private def box17503_9_gram507_run0 : Option (Grid 11) := box17503_9_gram507_run0Rows.map Grid.ofRows
private theorem box17503_9_gram507_run0_eq : (box17503_9_gram506_left.bind (run row17503Orientation.signs 8 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a182a0a980958021806420a2856052408184a082a0428050a882a5a2858254a08190814081a0419041428084a140818031)) = box17503_9_gram507_run0 := by decide +kernel

private def box17503_9_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram507_run0.bind (run row17503Orientation.signs 8 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a182a0a980958021806420a2856052408184a082a0428050a882a5a2858254a081))).map Grid.toRows)
private def box17503_9_gram507_run8 : Option (Grid 11) := box17503_9_gram507_run8Rows.map Grid.ofRows
private theorem box17503_9_gram507_run8_eq : (box17503_9_gram507_run0.bind (run row17503Orientation.signs 8 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a182a0a980958021806420a2856052408184a082a0428050a882a5a2858254a081)) = box17503_9_gram507_run8 := by decide +kernel

private def box17503_9_gram507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram507_run8.bind (run row17503Orientation.signs 8 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a182a0a980958021806420a28560524081))).map Grid.toRows)
private def box17503_9_gram507_run16 : Option (Grid 11) := box17503_9_gram507_run16Rows.map Grid.ofRows
private theorem box17503_9_gram507_run16_eq : (box17503_9_gram507_run8.bind (run row17503Orientation.signs 8 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a182a0a980958021806420a28560524081)) = box17503_9_gram507_run16 := by decide +kernel

private def box17503_9_gram507_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram507_run16.bind (run row17503Orientation.signs 8 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a1))).map Grid.toRows)
private def box17503_9_gram507_run24 : Option (Grid 11) := box17503_9_gram507_run24Rows.map Grid.ofRows
private theorem box17503_9_gram507_run24_eq : (box17503_9_gram507_run16.bind (run row17503Orientation.signs 8 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a1)) = box17503_9_gram507_run24 := by decide +kernel

private def box17503_9_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram507_run24.bind (run row17503Orientation.signs 8 0x86428261849064804280862084206120429682a5))).map Grid.toRows)
private def box17503_9_gram507_run32 : Option (Grid 11) := box17503_9_gram507_run32Rows.map Grid.ofRows
private theorem box17503_9_gram507_run32_eq : (box17503_9_gram507_run24.bind (run row17503Orientation.signs 8 0x86428261849064804280862084206120429682a5)) = box17503_9_gram507_run32 := by decide +kernel

private def box17503_9_gram507_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram507_run32.bind (run row17503Orientation.signs 2 0x86428261))).map Grid.toRows)
private def box17503_9_gram507_run40 : Option (Grid 11) := box17503_9_gram507_run40Rows.map Grid.ofRows
private theorem box17503_9_gram507_run40_eq : (box17503_9_gram507_run32.bind (run row17503Orientation.signs 2 0x86428261)) = box17503_9_gram507_run40 := by decide +kernel

private theorem box17503_9_gram507_run : box17503_9_gram506_left.bind (run row17503Orientation.signs 42 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a182a0a980958021806420a2856052408184a082a0428050a882a5a2858254a08190814081a0419041428084a140818031) = box17503_9_gram507_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a182a0a980958021806420a2856052408184a082a0428050a882a5a2858254a08190814081a0419041428084a140818031 box17503_9_gram507_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a182a0a980958021806420a2856052408184a082a0428050a882a5a2858254a081 box17503_9_gram507_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a182a0a980958021806420a28560524081 box17503_9_gram507_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a1 box17503_9_gram507_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x86428261849064804280862084206120429682a5 box17503_9_gram507_run32_eq (box17503_9_gram507_run40_eq)))))

def box17503_9_gram507 : Tree 11 := .close 42 0x86428261849064804280862084206120429682a5a2856194608491a290a28692905292a182a0a980958021806420a2856052408184a082a0428050a882a5a2858254a08190814081a0419041428084a140818031
private theorem box17503_9_gram507_checked : box17503_9_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram506_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram507_run (by decide +kernel)

private def box17503_9_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram506_right.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285905292a1a0418231a98095802180321050a882a5a2858254543290814081a04190414280218091a884a1a08140818031))).map Grid.toRows)
private def box17503_9_gram508_run0 : Option (Grid 11) := box17503_9_gram508_run0Rows.map Grid.ofRows
private theorem box17503_9_gram508_run0_eq : (box17503_9_gram506_right.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285905292a1a0418231a98095802180321050a882a5a2858254543290814081a04190414280218091a884a1a08140818031)) = box17503_9_gram508_run0 := by decide +kernel

private def box17503_9_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram508_run0.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285905292a1a0418231a98095802180321050a882a5a2858254543290814081a041))).map Grid.toRows)
private def box17503_9_gram508_run8 : Option (Grid 11) := box17503_9_gram508_run8Rows.map Grid.ofRows
private theorem box17503_9_gram508_run8_eq : (box17503_9_gram508_run0.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285905292a1a0418231a98095802180321050a882a5a2858254543290814081a041)) = box17503_9_gram508_run8 := by decide +kernel

private def box17503_9_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram508_run8.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285905292a1a0418231a980958021803210))).map Grid.toRows)
private def box17503_9_gram508_run16 : Option (Grid 11) := box17503_9_gram508_run16Rows.map Grid.ofRows
private theorem box17503_9_gram508_run16_eq : (box17503_9_gram508_run8.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285905292a1a0418231a980958021803210)) = box17503_9_gram508_run16 := by decide +kernel

private def box17503_9_gram508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram508_run16.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285))).map Grid.toRows)
private def box17503_9_gram508_run24 : Option (Grid 11) := box17503_9_gram508_run24Rows.map Grid.ofRows
private theorem box17503_9_gram508_run24_eq : (box17503_9_gram508_run16.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285)) = box17503_9_gram508_run24 := by decide +kernel

private def box17503_9_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram508_run24.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a0829052))).map Grid.toRows)
private def box17503_9_gram508_run32 : Option (Grid 11) := box17503_9_gram508_run32Rows.map Grid.ofRows
private theorem box17503_9_gram508_run32_eq : (box17503_9_gram508_run24.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a0829052)) = box17503_9_gram508_run32 := by decide +kernel

private def box17503_9_gram508_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram508_run32.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a980958021803210))).map Grid.toRows)
private def box17503_9_gram508_run40 : Option (Grid 11) := box17503_9_gram508_run40Rows.map Grid.ofRows
private theorem box17503_9_gram508_run40_eq : (box17503_9_gram508_run32.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a980958021803210)) = box17503_9_gram508_run40 := by decide +kernel

private def box17503_9_gram508_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram508_run40.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5))).map Grid.toRows)
private def box17503_9_gram508_run48 : Option (Grid 11) := box17503_9_gram508_run48Rows.map Grid.ofRows
private theorem box17503_9_gram508_run48_eq : (box17503_9_gram508_run40.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5)) = box17503_9_gram508_run48 := by decide +kernel

private def box17503_9_gram508_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram508_run48.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592))).map Grid.toRows)
private def box17503_9_gram508_run56 : Option (Grid 11) := box17503_9_gram508_run56Rows.map Grid.ofRows
private theorem box17503_9_gram508_run56_eq : (box17503_9_gram508_run48.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592)) = box17503_9_gram508_run56 := by decide +kernel

private def box17503_9_gram508_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram508_run56.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a87296))).map Grid.toRows)
private def box17503_9_gram508_run64 : Option (Grid 11) := box17503_9_gram508_run64Rows.map Grid.ofRows
private theorem box17503_9_gram508_run64_eq : (box17503_9_gram508_run56.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a87296)) = box17503_9_gram508_run64 := by decide +kernel

private def box17503_9_gram508_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram508_run64.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a1))).map Grid.toRows)
private def box17503_9_gram508_run72 : Option (Grid 11) := box17503_9_gram508_run72Rows.map Grid.ofRows
private theorem box17503_9_gram508_run72_eq : (box17503_9_gram508_run64.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a1)) = box17503_9_gram508_run72 := by decide +kernel

private def box17503_9_gram508_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram508_run72.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a285))).map Grid.toRows)
private def box17503_9_gram508_run80 : Option (Grid 11) := box17503_9_gram508_run80Rows.map Grid.ofRows
private theorem box17503_9_gram508_run80_eq : (box17503_9_gram508_run72.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a285)) = box17503_9_gram508_run80 := by decide +kernel

private def box17503_9_gram508_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram508_run80.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a2869261528271))).map Grid.toRows)
private def box17503_9_gram508_run88 : Option (Grid 11) := box17503_9_gram508_run88Rows.map Grid.ofRows
private theorem box17503_9_gram508_run88_eq : (box17503_9_gram508_run80.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a2869261528271)) = box17503_9_gram508_run88 := by decide +kernel

private def box17503_9_gram508_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram508_run88.bind (run row17503Orientation.signs 4 0x8621218082408420))).map Grid.toRows)
private def box17503_9_gram508_run96 : Option (Grid 11) := box17503_9_gram508_run96Rows.map Grid.ofRows
private theorem box17503_9_gram508_run96_eq : (box17503_9_gram508_run88.bind (run row17503Orientation.signs 4 0x8621218082408420)) = box17503_9_gram508_run96 := by decide +kernel

private theorem box17503_9_gram508_run : box17503_9_gram506_right.bind (run row17503Orientation.signs 100 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285905292a1a0418231a98095802180321050a882a5a2858254543290814081a04190414280218091a884a1a08140818031) = box17503_9_gram508_run96 :=
  run_from_eq row17503Orientation.signs 8 92 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285905292a1a0418231a98095802180321050a882a5a2858254543290814081a04190414280218091a884a1a08140818031 box17503_9_gram508_run0_eq (run_from_eq row17503Orientation.signs 8 84 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285905292a1a0418231a98095802180321050a882a5a2858254543290814081a041 box17503_9_gram508_run8_eq (run_from_eq row17503Orientation.signs 8 76 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285905292a1a0418231a980958021803210 box17503_9_gram508_run16_eq (run_from_eq row17503Orientation.signs 8 68 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285 box17503_9_gram508_run24_eq (run_from_eq row17503Orientation.signs 8 60 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a0829052 box17503_9_gram508_run32_eq (run_from_eq row17503Orientation.signs 8 52 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a980958021803210 box17503_9_gram508_run40_eq (run_from_eq row17503Orientation.signs 8 44 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5 box17503_9_gram508_run48_eq (run_from_eq row17503Orientation.signs 8 36 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592 box17503_9_gram508_run56_eq (run_from_eq row17503Orientation.signs 8 28 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a87296 box17503_9_gram508_run64_eq (run_from_eq row17503Orientation.signs 8 20 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a1 box17503_9_gram508_run72_eq (run_from_eq row17503Orientation.signs 8 12 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a285 box17503_9_gram508_run80_eq (run_from_eq row17503Orientation.signs 8 4 0x8621218082408420429682a5a285619491a2869261528271 box17503_9_gram508_run88_eq (box17503_9_gram508_run96_eq))))))))))))

def box17503_9_gram508 : Tree 11 := .close 100 0x8621218082408420429682a5a285619491a28692615282717261a941648021808240429682a5a2856194518391a2869265926152605292a182717261a941218064a953a850a8729682a5a385a2856194518391a2a6926592a08292a1823121806120321064a982a5a285a69292a18231a98095802180321053a850a882a5a385a28591a2a08290528231a321a98095802180321082a5a285905292a1a0418231a98095802180321050a882a5a2858254543290814081a04190414280218091a884a1a08140818031
private theorem box17503_9_gram508_checked : box17503_9_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram506_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram508_run (by decide +kernel)

def box17503_9_gram506 : Tree 11 := .split 1 0x3210 1 8 (76568496231627) box17503_9_gram507 box17503_9_gram508
private theorem box17503_9_gram506_checked : box17503_9_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram502_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram506_run box17503_9_gram506_left_eq box17503_9_gram506_right_eq box17503_9_gram507_checked box17503_9_gram508_checked

def box17503_9_gram502 : Tree 11 := .split 5 0x42a14210408191a484a1 8 10 (-173368048372835) box17503_9_gram503 box17503_9_gram506
private theorem box17503_9_gram502_checked : box17503_9_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram494_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram502_run box17503_9_gram502_left_eq box17503_9_gram502_right_eq box17503_9_gram503_checked box17503_9_gram506_checked

def box17503_9_gram494 : Tree 11 := .split 2 0x21808031 1 10 (123071375937892) box17503_9_gram495 box17503_9_gram502
private theorem box17503_9_gram494_checked : box17503_9_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram484_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram494_run box17503_9_gram494_left_eq box17503_9_gram494_right_eq box17503_9_gram495_checked box17503_9_gram502_checked

def box17503_9_gram484 : Tree 11 := .split 5 0x82a5a28582a5a28582a5 1 8 (52178918559892) box17503_9_gram485 box17503_9_gram494
theorem box17503_9_gram484_checked : box17503_9_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram483_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram484_run box17503_9_gram484_left_eq box17503_9_gram484_right_eq box17503_9_gram485_checked box17503_9_gram494_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
