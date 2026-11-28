module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram324_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_11_gram348_run0 : Option (Grid 11) := box36647_11_gram348_run0Rows.map Grid.ofRows
private theorem box36647_11_gram348_run0_eq : (box36647_11_gram324_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_11_gram348_run0 := by decide +kernel

private theorem box36647_11_gram348_run : box36647_11_gram324_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_11_gram348_run0 :=
  box36647_11_gram348_run0_eq

private def box36647_11_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram348_run0 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram348_left : Option (Grid 11) := box36647_11_gram348_leftRows.map Grid.ofRows
private theorem box36647_11_gram348_left_eq : splitChild? row36647Orientation.signs box36647_11_gram348_run0 0 0 4 5 (12231384150709) false = box36647_11_gram348_left := by decide +kernel

private def box36647_11_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram348_run0 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram348_right : Option (Grid 11) := box36647_11_gram348_rightRows.map Grid.ofRows
private theorem box36647_11_gram348_right_eq : splitChild? row36647Orientation.signs box36647_11_gram348_run0 0 0 4 5 (12231384150709) true = box36647_11_gram348_right := by decide +kernel

private def box36647_11_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram348_left.bind (run row36647Orientation.signs 8 0x82a62154506243a8a4654265915440515041))).map Grid.toRows)
private def box36647_11_gram349_run0 : Option (Grid 11) := box36647_11_gram349_run0Rows.map Grid.ofRows
private theorem box36647_11_gram349_run0_eq : (box36647_11_gram348_left.bind (run row36647Orientation.signs 8 0x82a62154506243a8a4654265915440515041)) = box36647_11_gram349_run0 := by decide +kernel

private def box36647_11_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram349_run0.bind (run row36647Orientation.signs 1 0x82a6))).map Grid.toRows)
private def box36647_11_gram349_run8 : Option (Grid 11) := box36647_11_gram349_run8Rows.map Grid.ofRows
private theorem box36647_11_gram349_run8_eq : (box36647_11_gram349_run0.bind (run row36647Orientation.signs 1 0x82a6)) = box36647_11_gram349_run8 := by decide +kernel

private theorem box36647_11_gram349_run : box36647_11_gram348_left.bind (run row36647Orientation.signs 9 0x82a62154506243a8a4654265915440515041) = box36647_11_gram349_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x82a62154506243a8a4654265915440515041 box36647_11_gram349_run0_eq (box36647_11_gram349_run8_eq)

private def box36647_11_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram349_run8 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram349_left : Option (Grid 11) := box36647_11_gram349_leftRows.map Grid.ofRows
private theorem box36647_11_gram349_left_eq : splitChild? row36647Orientation.signs box36647_11_gram349_run8 0 0 4 6 (-161947168607979) false = box36647_11_gram349_left := by decide +kernel

private def box36647_11_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram349_run8 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram349_right : Option (Grid 11) := box36647_11_gram349_rightRows.map Grid.ofRows
private theorem box36647_11_gram349_right_eq : splitChild? row36647Orientation.signs box36647_11_gram349_run8 0 0 4 6 (-161947168607979) true = box36647_11_gram349_right := by decide +kernel

private def box36647_11_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram349_left.bind (run row36647Orientation.signs 3 0x86a486946194))).map Grid.toRows)
private def box36647_11_gram350_run0 : Option (Grid 11) := box36647_11_gram350_run0Rows.map Grid.ofRows
private theorem box36647_11_gram350_run0_eq : (box36647_11_gram349_left.bind (run row36647Orientation.signs 3 0x86a486946194)) = box36647_11_gram350_run0 := by decide +kernel

private theorem box36647_11_gram350_run : box36647_11_gram349_left.bind (run row36647Orientation.signs 3 0x86a486946194) = box36647_11_gram350_run0 :=
  box36647_11_gram350_run0_eq

private def box36647_11_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram350_run0 0 0 5 6 (161947168607978) false).map Grid.toRows)
private def box36647_11_gram350_left : Option (Grid 11) := box36647_11_gram350_leftRows.map Grid.ofRows
private theorem box36647_11_gram350_left_eq : splitChild? row36647Orientation.signs box36647_11_gram350_run0 0 0 5 6 (161947168607978) false = box36647_11_gram350_left := by decide +kernel

private def box36647_11_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram350_run0 0 0 5 6 (161947168607978) true).map Grid.toRows)
private def box36647_11_gram350_right : Option (Grid 11) := box36647_11_gram350_rightRows.map Grid.ofRows
private theorem box36647_11_gram350_right_eq : splitChild? row36647Orientation.signs box36647_11_gram350_run0 0 0 5 6 (161947168607978) true = box36647_11_gram350_right := by decide +kernel

private def box36647_11_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram350_left.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a686548154805470839382438287428542821082a985a69854865481548054605285a692a6806586a4a984a9649254405285a67495a465a26542652165956450626052))).map Grid.toRows)
private def box36647_11_gram351_run0 : Option (Grid 11) := box36647_11_gram351_run0Rows.map Grid.ofRows
private theorem box36647_11_gram351_run0_eq : (box36647_11_gram350_left.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a686548154805470839382438287428542821082a985a69854865481548054605285a692a6806586a4a984a9649254405285a67495a465a26542652165956450626052)) = box36647_11_gram351_run0 := by decide +kernel

private def box36647_11_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram351_run0.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a686548154805470839382438287428542821082a985a69854865481548054605285a692a6806586a4a984a9649254405285a6))).map Grid.toRows)
private def box36647_11_gram351_run8 : Option (Grid 11) := box36647_11_gram351_run8Rows.map Grid.ofRows
private theorem box36647_11_gram351_run8_eq : (box36647_11_gram351_run0.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a686548154805470839382438287428542821082a985a69854865481548054605285a692a6806586a4a984a9649254405285a6)) = box36647_11_gram351_run8 := by decide +kernel

private def box36647_11_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram351_run8.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a686548154805470839382438287428542821082a985a69854865481548054605285a6))).map Grid.toRows)
private def box36647_11_gram351_run16 : Option (Grid 11) := box36647_11_gram351_run16Rows.map Grid.ofRows
private theorem box36647_11_gram351_run16_eq : (box36647_11_gram351_run8.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a686548154805470839382438287428542821082a985a69854865481548054605285a6)) = box36647_11_gram351_run16 := by decide +kernel

private def box36647_11_gram351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram351_run16.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a6865481548054708393824382874285428210))).map Grid.toRows)
private def box36647_11_gram351_run24 : Option (Grid 11) := box36647_11_gram351_run24Rows.map Grid.ofRows
private theorem box36647_11_gram351_run24_eq : (box36647_11_gram351_run16.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a6865481548054708393824382874285428210)) = box36647_11_gram351_run24 := by decide +kernel

private def box36647_11_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram351_run24.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a68654))).map Grid.toRows)
private def box36647_11_gram351_run32 : Option (Grid 11) := box36647_11_gram351_run32Rows.map Grid.ofRows
private theorem box36647_11_gram351_run32_eq : (box36647_11_gram351_run24.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a68654)) = box36647_11_gram351_run32 := by decide +kernel

private def box36647_11_gram351_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram351_run32.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a643858065985486548154))).map Grid.toRows)
private def box36647_11_gram351_run40 : Option (Grid 11) := box36647_11_gram351_run40Rows.map Grid.ofRows
private theorem box36647_11_gram351_run40_eq : (box36647_11_gram351_run32.bind (run row36647Orientation.signs 8 0xa28585738273534232708720821082a985a643858065985486548154)) = box36647_11_gram351_run40 := by decide +kernel

private def box36647_11_gram351_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram351_run40.bind (run row36647Orientation.signs 6 0xa28585738273534232708720))).map Grid.toRows)
private def box36647_11_gram351_run48 : Option (Grid 11) := box36647_11_gram351_run48Rows.map Grid.ofRows
private theorem box36647_11_gram351_run48_eq : (box36647_11_gram351_run40.bind (run row36647Orientation.signs 6 0xa28585738273534232708720)) = box36647_11_gram351_run48 := by decide +kernel

private theorem box36647_11_gram351_run : box36647_11_gram350_left.bind (run row36647Orientation.signs 54 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a686548154805470839382438287428542821082a985a69854865481548054605285a692a6806586a4a984a9649254405285a67495a465a26542652165956450626052) = box36647_11_gram351_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a686548154805470839382438287428542821082a985a69854865481548054605285a692a6806586a4a984a9649254405285a67495a465a26542652165956450626052 box36647_11_gram351_run0_eq (run_from_eq row36647Orientation.signs 8 38 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a686548154805470839382438287428542821082a985a69854865481548054605285a692a6806586a4a984a9649254405285a6 box36647_11_gram351_run8_eq (run_from_eq row36647Orientation.signs 8 30 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a686548154805470839382438287428542821082a985a69854865481548054605285a6 box36647_11_gram351_run16_eq (run_from_eq row36647Orientation.signs 8 22 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a6865481548054708393824382874285428210 box36647_11_gram351_run24_eq (run_from_eq row36647Orientation.signs 8 14 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a68654 box36647_11_gram351_run32_eq (run_from_eq row36647Orientation.signs 8 6 0xa28585738273534232708720821082a985a643858065985486548154 box36647_11_gram351_run40_eq (box36647_11_gram351_run48_eq))))))

def box36647_11_gram351 : Tree 11 := .close 54 0xa28585738273534232708720821082a985a64385806598548654815470838542534287608210539785a686548154805470839382438287428542821082a985a69854865481548054605285a692a6806586a4a984a9649254405285a67495a465a26542652165956450626052
private theorem box36647_11_gram351_checked : box36647_11_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram350_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram351_run (by decide +kernel)

private def box36647_11_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram350_right.bind (run row36647Orientation.signs 8 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a998548154315480545062605285a676a5806586a46194a9649154215470625062a7526052405285a6a465a26542659564))).map Grid.toRows)
private def box36647_11_gram352_run0 : Option (Grid 11) := box36647_11_gram352_run0Rows.map Grid.ofRows
private theorem box36647_11_gram352_run0_eq : (box36647_11_gram350_right.bind (run row36647Orientation.signs 8 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a998548154315480545062605285a676a5806586a46194a9649154215470625062a7526052405285a6a465a26542659564)) = box36647_11_gram352_run0 := by decide +kernel

private def box36647_11_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram352_run0.bind (run row36647Orientation.signs 8 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a998548154315480545062605285a676a5806586a46194a9649154215470625062))).map Grid.toRows)
private def box36647_11_gram352_run8 : Option (Grid 11) := box36647_11_gram352_run8Rows.map Grid.ofRows
private theorem box36647_11_gram352_run8_eq : (box36647_11_gram352_run0.bind (run row36647Orientation.signs 8 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a998548154315480545062605285a676a5806586a46194a9649154215470625062)) = box36647_11_gram352_run8 := by decide +kernel

private def box36647_11_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram352_run8.bind (run row36647Orientation.signs 8 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a998548154315480545062605285a676a5))).map Grid.toRows)
private def box36647_11_gram352_run16 : Option (Grid 11) := box36647_11_gram352_run16Rows.map Grid.ofRows
private theorem box36647_11_gram352_run16_eq : (box36647_11_gram352_run8.bind (run row36647Orientation.signs 8 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a998548154315480545062605285a676a5)) = box36647_11_gram352_run16 := by decide +kernel

private def box36647_11_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram352_run16.bind (run row36647Orientation.signs 8 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a9))).map Grid.toRows)
private def box36647_11_gram352_run24 : Option (Grid 11) := box36647_11_gram352_run24Rows.map Grid.ofRows
private theorem box36647_11_gram352_run24_eq : (box36647_11_gram352_run16.bind (run row36647Orientation.signs 8 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a9)) = box36647_11_gram352_run24 := by decide +kernel

private def box36647_11_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram352_run24.bind (run row36647Orientation.signs 8 0xa482823032a131606384438282108154637285428210))).map Grid.toRows)
private def box36647_11_gram352_run32 : Option (Grid 11) := box36647_11_gram352_run32Rows.map Grid.ofRows
private theorem box36647_11_gram352_run32_eq : (box36647_11_gram352_run24.bind (run row36647Orientation.signs 8 0xa482823032a131606384438282108154637285428210)) = box36647_11_gram352_run32 := by decide +kernel

private def box36647_11_gram352_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram352_run32.bind (run row36647Orientation.signs 3 0xa482823032a1))).map Grid.toRows)
private def box36647_11_gram352_run40 : Option (Grid 11) := box36647_11_gram352_run40Rows.map Grid.ofRows
private theorem box36647_11_gram352_run40_eq : (box36647_11_gram352_run32.bind (run row36647Orientation.signs 3 0xa482823032a1)) = box36647_11_gram352_run40 := by decide +kernel

private theorem box36647_11_gram352_run : box36647_11_gram350_right.bind (run row36647Orientation.signs 43 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a998548154315480545062605285a676a5806586a46194a9649154215470625062a7526052405285a6a465a26542659564) = box36647_11_gram352_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a998548154315480545062605285a676a5806586a46194a9649154215470625062a7526052405285a6a465a26542659564 box36647_11_gram352_run0_eq (run_from_eq row36647Orientation.signs 8 27 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a998548154315480545062605285a676a5806586a46194a9649154215470625062 box36647_11_gram352_run8_eq (run_from_eq row36647Orientation.signs 8 19 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a998548154315480545062605285a676a5 box36647_11_gram352_run16_eq (run_from_eq row36647Orientation.signs 8 11 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a9 box36647_11_gram352_run24_eq (run_from_eq row36647Orientation.signs 8 3 0xa482823032a131606384438282108154637285428210 box36647_11_gram352_run32_eq (box36647_11_gram352_run40_eq)))))

def box36647_11_gram352 : Tree 11 := .close 43 0xa482823032a131606384438282108154637285428210815480545062605285423270821082a998548154315480545062605285a676a5806586a46194a9649154215470625062a7526052405285a6a465a26542659564
private theorem box36647_11_gram352_checked : box36647_11_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram350_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram352_run (by decide +kernel)

def box36647_11_gram350 : Tree 11 := .split 3 0x86a486946194 5 6 (161947168607978) box36647_11_gram351 box36647_11_gram352
private theorem box36647_11_gram350_checked : box36647_11_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram349_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram350_run box36647_11_gram350_left_eq box36647_11_gram350_right_eq box36647_11_gram351_checked box36647_11_gram352_checked

private def box36647_11_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram349_right.bind (run row36647Orientation.signs 8 0x4210405242104052426586a461949864))).map Grid.toRows)
private def box36647_11_gram353_run0 : Option (Grid 11) := box36647_11_gram353_run0Rows.map Grid.ofRows
private theorem box36647_11_gram353_run0_eq : (box36647_11_gram349_right.bind (run row36647Orientation.signs 8 0x4210405242104052426586a461949864)) = box36647_11_gram353_run0 := by decide +kernel

private theorem box36647_11_gram353_run : box36647_11_gram349_right.bind (run row36647Orientation.signs 8 0x4210405242104052426586a461949864) = box36647_11_gram353_run0 :=
  box36647_11_gram353_run0_eq

private def box36647_11_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram353_run0 0 0 5 6 (161947168607978) false).map Grid.toRows)
private def box36647_11_gram353_left : Option (Grid 11) := box36647_11_gram353_leftRows.map Grid.ofRows
private theorem box36647_11_gram353_left_eq : splitChild? row36647Orientation.signs box36647_11_gram353_run0 0 0 5 6 (161947168607978) false = box36647_11_gram353_left := by decide +kernel

private def box36647_11_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram353_run0 0 0 5 6 (161947168607978) true).map Grid.toRows)
private def box36647_11_gram353_right : Option (Grid 11) := box36647_11_gram353_rightRows.map Grid.ofRows
private theorem box36647_11_gram353_right_eq : splitChild? row36647Orientation.signs box36647_11_gram353_run0 0 0 5 6 (161947168607978) true = box36647_11_gram353_right := by decide +kernel

private def box36647_11_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram353_left.bind (run row36647Orientation.signs 8 0x65a0a098a065a084985490548054504240619041421085a6809686a4a964916461526052405250429041a46542652165956450626052))).map Grid.toRows)
private def box36647_11_gram354_run0 : Option (Grid 11) := box36647_11_gram354_run0Rows.map Grid.ofRows
private theorem box36647_11_gram354_run0_eq : (box36647_11_gram353_left.bind (run row36647Orientation.signs 8 0x65a0a098a065a084985490548054504240619041421085a6809686a4a964916461526052405250429041a46542652165956450626052)) = box36647_11_gram354_run0 := by decide +kernel

private def box36647_11_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram354_run0.bind (run row36647Orientation.signs 8 0x65a0a098a065a084985490548054504240619041421085a6809686a4a9649164615260524052))).map Grid.toRows)
private def box36647_11_gram354_run8 : Option (Grid 11) := box36647_11_gram354_run8Rows.map Grid.ofRows
private theorem box36647_11_gram354_run8_eq : (box36647_11_gram354_run0.bind (run row36647Orientation.signs 8 0x65a0a098a065a084985490548054504240619041421085a6809686a4a9649164615260524052)) = box36647_11_gram354_run8 := by decide +kernel

private def box36647_11_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram354_run8.bind (run row36647Orientation.signs 8 0x65a0a098a065a0849854905480545042406190414210))).map Grid.toRows)
private def box36647_11_gram354_run16 : Option (Grid 11) := box36647_11_gram354_run16Rows.map Grid.ofRows
private theorem box36647_11_gram354_run16_eq : (box36647_11_gram354_run8.bind (run row36647Orientation.signs 8 0x65a0a098a065a0849854905480545042406190414210)) = box36647_11_gram354_run16 := by decide +kernel

private def box36647_11_gram354_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram354_run16.bind (run row36647Orientation.signs 3 0x65a0a098a065))).map Grid.toRows)
private def box36647_11_gram354_run24 : Option (Grid 11) := box36647_11_gram354_run24Rows.map Grid.ofRows
private theorem box36647_11_gram354_run24_eq : (box36647_11_gram354_run16.bind (run row36647Orientation.signs 3 0x65a0a098a065)) = box36647_11_gram354_run24 := by decide +kernel

private theorem box36647_11_gram354_run : box36647_11_gram353_left.bind (run row36647Orientation.signs 27 0x65a0a098a065a084985490548054504240619041421085a6809686a4a964916461526052405250429041a46542652165956450626052) = box36647_11_gram354_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x65a0a098a065a084985490548054504240619041421085a6809686a4a964916461526052405250429041a46542652165956450626052 box36647_11_gram354_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x65a0a098a065a084985490548054504240619041421085a6809686a4a9649164615260524052 box36647_11_gram354_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x65a0a098a065a0849854905480545042406190414210 box36647_11_gram354_run16_eq (box36647_11_gram354_run24_eq)))

def box36647_11_gram354 : Tree 11 := .close 27 0x65a0a098a065a084985490548054504240619041421085a6809686a4a964916461526052405250429041a46542652165956450626052
private theorem box36647_11_gram354_checked : box36647_11_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram353_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram354_run (by decide +kernel)

private def box36647_11_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram353_right.bind (run row36647Orientation.signs 8 0x21a0a098a084904140a8a065a084985490548054605250429041421085a92165806586a46194a96498549154a0524052504285a6a465a2654265956450626052))).map Grid.toRows)
private def box36647_11_gram355_run0 : Option (Grid 11) := box36647_11_gram355_run0Rows.map Grid.ofRows
private theorem box36647_11_gram355_run0_eq : (box36647_11_gram353_right.bind (run row36647Orientation.signs 8 0x21a0a098a084904140a8a065a084985490548054605250429041421085a92165806586a46194a96498549154a0524052504285a6a465a2654265956450626052)) = box36647_11_gram355_run0 := by decide +kernel

private def box36647_11_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram355_run0.bind (run row36647Orientation.signs 8 0x21a0a098a084904140a8a065a084985490548054605250429041421085a92165806586a46194a96498549154a0524052))).map Grid.toRows)
private def box36647_11_gram355_run8 : Option (Grid 11) := box36647_11_gram355_run8Rows.map Grid.ofRows
private theorem box36647_11_gram355_run8_eq : (box36647_11_gram355_run0.bind (run row36647Orientation.signs 8 0x21a0a098a084904140a8a065a084985490548054605250429041421085a92165806586a46194a96498549154a0524052)) = box36647_11_gram355_run8 := by decide +kernel

private def box36647_11_gram355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram355_run8.bind (run row36647Orientation.signs 8 0x21a0a098a084904140a8a065a084985490548054605250429041421085a92165))).map Grid.toRows)
private def box36647_11_gram355_run16 : Option (Grid 11) := box36647_11_gram355_run16Rows.map Grid.ofRows
private theorem box36647_11_gram355_run16_eq : (box36647_11_gram355_run8.bind (run row36647Orientation.signs 8 0x21a0a098a084904140a8a065a084985490548054605250429041421085a92165)) = box36647_11_gram355_run16 := by decide +kernel

private def box36647_11_gram355_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram355_run16.bind (run row36647Orientation.signs 8 0x21a0a098a084904140a8a065a0849854))).map Grid.toRows)
private def box36647_11_gram355_run24 : Option (Grid 11) := box36647_11_gram355_run24Rows.map Grid.ofRows
private theorem box36647_11_gram355_run24_eq : (box36647_11_gram355_run16.bind (run row36647Orientation.signs 8 0x21a0a098a084904140a8a065a0849854)) = box36647_11_gram355_run24 := by decide +kernel

private theorem box36647_11_gram355_run : box36647_11_gram353_right.bind (run row36647Orientation.signs 32 0x21a0a098a084904140a8a065a084985490548054605250429041421085a92165806586a46194a96498549154a0524052504285a6a465a2654265956450626052) = box36647_11_gram355_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x21a0a098a084904140a8a065a084985490548054605250429041421085a92165806586a46194a96498549154a0524052504285a6a465a2654265956450626052 box36647_11_gram355_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x21a0a098a084904140a8a065a084985490548054605250429041421085a92165806586a46194a96498549154a0524052 box36647_11_gram355_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x21a0a098a084904140a8a065a084985490548054605250429041421085a92165 box36647_11_gram355_run16_eq (box36647_11_gram355_run24_eq)))

def box36647_11_gram355 : Tree 11 := .close 32 0x21a0a098a084904140a8a065a084985490548054605250429041421085a92165806586a46194a96498549154a0524052504285a6a465a2654265956450626052
private theorem box36647_11_gram355_checked : box36647_11_gram355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram353_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram355_run (by decide +kernel)

def box36647_11_gram353 : Tree 11 := .split 8 0x4210405242104052426586a461949864 5 6 (161947168607978) box36647_11_gram354 box36647_11_gram355
private theorem box36647_11_gram353_checked : box36647_11_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram349_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram353_run box36647_11_gram353_left_eq box36647_11_gram353_right_eq box36647_11_gram354_checked box36647_11_gram355_checked

def box36647_11_gram349 : Tree 11 := .split 9 0x82a62154506243a8a4654265915440515041 4 6 (-161947168607979) box36647_11_gram350 box36647_11_gram353
private theorem box36647_11_gram349_checked : box36647_11_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram348_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram349_run box36647_11_gram349_left_eq box36647_11_gram349_right_eq box36647_11_gram350_checked box36647_11_gram353_checked

private def box36647_11_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram348_right.bind (run row36647Orientation.signs 3 0x91549564a052))).map Grid.toRows)
private def box36647_11_gram356_run0 : Option (Grid 11) := box36647_11_gram356_run0Rows.map Grid.ofRows
private theorem box36647_11_gram356_run0_eq : (box36647_11_gram348_right.bind (run row36647Orientation.signs 3 0x91549564a052)) = box36647_11_gram356_run0 := by decide +kernel

private theorem box36647_11_gram356_run : box36647_11_gram348_right.bind (run row36647Orientation.signs 3 0x91549564a052) = box36647_11_gram356_run0 :=
  box36647_11_gram356_run0_eq

private def box36647_11_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram356_run0 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram356_left : Option (Grid 11) := box36647_11_gram356_leftRows.map Grid.ofRows
private theorem box36647_11_gram356_left_eq : splitChild? row36647Orientation.signs box36647_11_gram356_run0 0 0 4 6 (-161947168607979) false = box36647_11_gram356_left := by decide +kernel

private def box36647_11_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram356_run0 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram356_right : Option (Grid 11) := box36647_11_gram356_rightRows.map Grid.ofRows
private theorem box36647_11_gram356_right_eq : splitChild? row36647Orientation.signs box36647_11_gram356_run0 0 0 4 6 (-161947168607979) true = box36647_11_gram356_right := by decide +kernel

private def box36647_11_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram356_left.bind (run row36647Orientation.signs 8 0x61949864915482a621a6869461949564))).map Grid.toRows)
private def box36647_11_gram357_run0 : Option (Grid 11) := box36647_11_gram357_run0Rows.map Grid.ofRows
private theorem box36647_11_gram357_run0_eq : (box36647_11_gram356_left.bind (run row36647Orientation.signs 8 0x61949864915482a621a6869461949564)) = box36647_11_gram357_run0 := by decide +kernel

private theorem box36647_11_gram357_run : box36647_11_gram356_left.bind (run row36647Orientation.signs 8 0x61949864915482a621a6869461949564) = box36647_11_gram357_run0 :=
  box36647_11_gram357_run0_eq

private def box36647_11_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram357_run0 0 0 5 6 (161947168607978) false).map Grid.toRows)
private def box36647_11_gram357_left : Option (Grid 11) := box36647_11_gram357_leftRows.map Grid.ofRows
private theorem box36647_11_gram357_left_eq : splitChild? row36647Orientation.signs box36647_11_gram357_run0 0 0 5 6 (161947168607978) false = box36647_11_gram357_left := by decide +kernel

private def box36647_11_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram357_run0 0 0 5 6 (161947168607978) true).map Grid.toRows)
private def box36647_11_gram357_right : Option (Grid 11) := box36647_11_gram357_rightRows.map Grid.ofRows
private theorem box36647_11_gram357_right_eq : splitChild? row36647Orientation.signs box36647_11_gram357_run0 0 0 5 6 (161947168607978) true = box36647_11_gram357_right := by decide +kernel

private def box36647_11_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram357_left.bind (run row36647Orientation.signs 8 0xa0988096a061904190a840a8985480546052a06150619041a1658065916461546152605250614051502185a686a4a964215461524251a4654265216595646152))).map Grid.toRows)
private def box36647_11_gram358_run0 : Option (Grid 11) := box36647_11_gram358_run0Rows.map Grid.ofRows
private theorem box36647_11_gram358_run0_eq : (box36647_11_gram357_left.bind (run row36647Orientation.signs 8 0xa0988096a061904190a840a8985480546052a06150619041a1658065916461546152605250614051502185a686a4a964215461524251a4654265216595646152)) = box36647_11_gram358_run0 := by decide +kernel

private def box36647_11_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram358_run0.bind (run row36647Orientation.signs 8 0xa0988096a061904190a840a8985480546052a06150619041a1658065916461546152605250614051502185a686a4a964))).map Grid.toRows)
private def box36647_11_gram358_run8 : Option (Grid 11) := box36647_11_gram358_run8Rows.map Grid.ofRows
private theorem box36647_11_gram358_run8_eq : (box36647_11_gram358_run0.bind (run row36647Orientation.signs 8 0xa0988096a061904190a840a8985480546052a06150619041a1658065916461546152605250614051502185a686a4a964)) = box36647_11_gram358_run8 := by decide +kernel

private def box36647_11_gram358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram358_run8.bind (run row36647Orientation.signs 8 0xa0988096a061904190a840a8985480546052a06150619041a165806591646154))).map Grid.toRows)
private def box36647_11_gram358_run16 : Option (Grid 11) := box36647_11_gram358_run16Rows.map Grid.ofRows
private theorem box36647_11_gram358_run16_eq : (box36647_11_gram358_run8.bind (run row36647Orientation.signs 8 0xa0988096a061904190a840a8985480546052a06150619041a165806591646154)) = box36647_11_gram358_run16 := by decide +kernel

private def box36647_11_gram358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram358_run16.bind (run row36647Orientation.signs 8 0xa0988096a061904190a840a898548054))).map Grid.toRows)
private def box36647_11_gram358_run24 : Option (Grid 11) := box36647_11_gram358_run24Rows.map Grid.ofRows
private theorem box36647_11_gram358_run24_eq : (box36647_11_gram358_run16.bind (run row36647Orientation.signs 8 0xa0988096a061904190a840a898548054)) = box36647_11_gram358_run24 := by decide +kernel

private theorem box36647_11_gram358_run : box36647_11_gram357_left.bind (run row36647Orientation.signs 32 0xa0988096a061904190a840a8985480546052a06150619041a1658065916461546152605250614051502185a686a4a964215461524251a4654265216595646152) = box36647_11_gram358_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa0988096a061904190a840a8985480546052a06150619041a1658065916461546152605250614051502185a686a4a964215461524251a4654265216595646152 box36647_11_gram358_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa0988096a061904190a840a8985480546052a06150619041a1658065916461546152605250614051502185a686a4a964 box36647_11_gram358_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa0988096a061904190a840a8985480546052a06150619041a165806591646154 box36647_11_gram358_run16_eq (box36647_11_gram358_run24_eq)))

def box36647_11_gram358 : Tree 11 := .close 32 0xa0988096a061904190a840a8985480546052a06150619041a1658065916461546152605250614051502185a686a4a964215461524251a4654265216595646152
private theorem box36647_11_gram358_checked : box36647_11_gram358.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram357_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram358_run (by decide +kernel)

private def box36647_11_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram357_right.bind (run row36647Orientation.signs 8 0x85a9a96150618095905461524051904150219854215485a921656194a9649154425185a621a6a465a26542659564))).map Grid.toRows)
private def box36647_11_gram359_run0 : Option (Grid 11) := box36647_11_gram359_run0Rows.map Grid.ofRows
private theorem box36647_11_gram359_run0_eq : (box36647_11_gram357_right.bind (run row36647Orientation.signs 8 0x85a9a96150618095905461524051904150219854215485a921656194a9649154425185a621a6a465a26542659564)) = box36647_11_gram359_run0 := by decide +kernel

private def box36647_11_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram359_run0.bind (run row36647Orientation.signs 8 0x85a9a96150618095905461524051904150219854215485a921656194a964))).map Grid.toRows)
private def box36647_11_gram359_run8 : Option (Grid 11) := box36647_11_gram359_run8Rows.map Grid.ofRows
private theorem box36647_11_gram359_run8_eq : (box36647_11_gram359_run0.bind (run row36647Orientation.signs 8 0x85a9a96150618095905461524051904150219854215485a921656194a964)) = box36647_11_gram359_run8 := by decide +kernel

private def box36647_11_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram359_run8.bind (run row36647Orientation.signs 7 0x85a9a96150618095905461524051))).map Grid.toRows)
private def box36647_11_gram359_run16 : Option (Grid 11) := box36647_11_gram359_run16Rows.map Grid.ofRows
private theorem box36647_11_gram359_run16_eq : (box36647_11_gram359_run8.bind (run row36647Orientation.signs 7 0x85a9a96150618095905461524051)) = box36647_11_gram359_run16 := by decide +kernel

private theorem box36647_11_gram359_run : box36647_11_gram357_right.bind (run row36647Orientation.signs 23 0x85a9a96150618095905461524051904150219854215485a921656194a9649154425185a621a6a465a26542659564) = box36647_11_gram359_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a9a96150618095905461524051904150219854215485a921656194a9649154425185a621a6a465a26542659564 box36647_11_gram359_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a9a96150618095905461524051904150219854215485a921656194a964 box36647_11_gram359_run8_eq (box36647_11_gram359_run16_eq))

private def box36647_11_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram359_run16 0 0 4 5 (18469541836428) false).map Grid.toRows)
private def box36647_11_gram359_left : Option (Grid 11) := box36647_11_gram359_leftRows.map Grid.ofRows
private theorem box36647_11_gram359_left_eq : splitChild? row36647Orientation.signs box36647_11_gram359_run16 0 0 4 5 (18469541836428) false = box36647_11_gram359_left := by decide +kernel

private def box36647_11_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram359_run16 0 0 4 5 (18469541836428) true).map Grid.toRows)
private def box36647_11_gram359_right : Option (Grid 11) := box36647_11_gram359_rightRows.map Grid.ofRows
private theorem box36647_11_gram359_right_eq : splitChild? row36647Orientation.signs box36647_11_gram359_run16 0 0 4 5 (18469541836428) true = box36647_11_gram359_right := by decide +kernel

private def box36647_11_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram359_left.bind (run row36647Orientation.signs 8 0xa654a482821082a981a942659854815480544051))).map Grid.toRows)
private def box36647_11_gram360_run0 : Option (Grid 11) := box36647_11_gram360_run0Rows.map Grid.ofRows
private theorem box36647_11_gram360_run0_eq : (box36647_11_gram359_left.bind (run row36647Orientation.signs 8 0xa654a482821082a981a942659854815480544051)) = box36647_11_gram360_run0 := by decide +kernel

private def box36647_11_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram360_run0.bind (run row36647Orientation.signs 2 0xa654a482))).map Grid.toRows)
private def box36647_11_gram360_run8 : Option (Grid 11) := box36647_11_gram360_run8Rows.map Grid.ofRows
private theorem box36647_11_gram360_run8_eq : (box36647_11_gram360_run0.bind (run row36647Orientation.signs 2 0xa654a482)) = box36647_11_gram360_run8 := by decide +kernel

private theorem box36647_11_gram360_run : box36647_11_gram359_left.bind (run row36647Orientation.signs 10 0xa654a482821082a981a942659854815480544051) = box36647_11_gram360_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa654a482821082a981a942659854815480544051 box36647_11_gram360_run0_eq (box36647_11_gram360_run8_eq)

def box36647_11_gram360 : Tree 11 := .close 10 0xa654a482821082a981a942659854815480544051
private theorem box36647_11_gram360_checked : box36647_11_gram360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram359_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram360_run (by decide +kernel)

private def box36647_11_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram359_right.bind (run row36647Orientation.signs 8 0x60a5a0845084605250424081506140518541804150218120821082a981a9a465a165a964985491548154615421548054a4524251))).map Grid.toRows)
private def box36647_11_gram361_run0 : Option (Grid 11) := box36647_11_gram361_run0Rows.map Grid.ofRows
private theorem box36647_11_gram361_run0_eq : (box36647_11_gram359_right.bind (run row36647Orientation.signs 8 0x60a5a0845084605250424081506140518541804150218120821082a981a9a465a165a964985491548154615421548054a4524251)) = box36647_11_gram361_run0 := by decide +kernel

private def box36647_11_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram361_run0.bind (run row36647Orientation.signs 8 0x60a5a0845084605250424081506140518541804150218120821082a981a9a465a165a964))).map Grid.toRows)
private def box36647_11_gram361_run8 : Option (Grid 11) := box36647_11_gram361_run8Rows.map Grid.ofRows
private theorem box36647_11_gram361_run8_eq : (box36647_11_gram361_run0.bind (run row36647Orientation.signs 8 0x60a5a0845084605250424081506140518541804150218120821082a981a9a465a165a964)) = box36647_11_gram361_run8 := by decide +kernel

private def box36647_11_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram361_run8.bind (run row36647Orientation.signs 8 0x60a5a08450846052504240815061405185418041))).map Grid.toRows)
private def box36647_11_gram361_run16 : Option (Grid 11) := box36647_11_gram361_run16Rows.map Grid.ofRows
private theorem box36647_11_gram361_run16_eq : (box36647_11_gram361_run8.bind (run row36647Orientation.signs 8 0x60a5a08450846052504240815061405185418041)) = box36647_11_gram361_run16 := by decide +kernel

private def box36647_11_gram361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram361_run16.bind (run row36647Orientation.signs 2 0x60a5a084))).map Grid.toRows)
private def box36647_11_gram361_run24 : Option (Grid 11) := box36647_11_gram361_run24Rows.map Grid.ofRows
private theorem box36647_11_gram361_run24_eq : (box36647_11_gram361_run16.bind (run row36647Orientation.signs 2 0x60a5a084)) = box36647_11_gram361_run24 := by decide +kernel

private theorem box36647_11_gram361_run : box36647_11_gram359_right.bind (run row36647Orientation.signs 26 0x60a5a0845084605250424081506140518541804150218120821082a981a9a465a165a964985491548154615421548054a4524251) = box36647_11_gram361_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x60a5a0845084605250424081506140518541804150218120821082a981a9a465a165a964985491548154615421548054a4524251 box36647_11_gram361_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x60a5a0845084605250424081506140518541804150218120821082a981a9a465a165a964 box36647_11_gram361_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x60a5a08450846052504240815061405185418041 box36647_11_gram361_run16_eq (box36647_11_gram361_run24_eq)))

def box36647_11_gram361 : Tree 11 := .close 26 0x60a5a0845084605250424081506140518541804150218120821082a981a9a465a165a964985491548154615421548054a4524251
private theorem box36647_11_gram361_checked : box36647_11_gram361.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram359_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram361_run (by decide +kernel)

def box36647_11_gram359 : Tree 11 := .split 23 0x85a9a96150618095905461524051904150219854215485a921656194a9649154425185a621a6a465a26542659564 4 5 (18469541836428) box36647_11_gram360 box36647_11_gram361
private theorem box36647_11_gram359_checked : box36647_11_gram359.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram357_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram359_run box36647_11_gram359_left_eq box36647_11_gram359_right_eq box36647_11_gram360_checked box36647_11_gram361_checked

def box36647_11_gram357 : Tree 11 := .split 8 0x61949864915482a621a6869461949564 5 6 (161947168607978) box36647_11_gram358 box36647_11_gram359
private theorem box36647_11_gram357_checked : box36647_11_gram357.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram356_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram357_run box36647_11_gram357_left_eq box36647_11_gram357_right_eq box36647_11_gram358_checked box36647_11_gram359_checked

private def box36647_11_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram356_right.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864956491546154215464526152654240515021a465426586a46194956491642154645261526542425121656194915421546152425182a621a6a465426561949564))).map Grid.toRows)
private def box36647_11_gram362_run0 : Option (Grid 11) := box36647_11_gram362_run0Rows.map Grid.ofRows
private theorem box36647_11_gram362_run0_eq : (box36647_11_gram356_right.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864956491546154215464526152654240515021a465426586a46194956491642154645261526542425121656194915421546152425182a621a6a465426561949564)) = box36647_11_gram362_run0 := by decide +kernel

private def box36647_11_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram362_run0.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864956491546154215464526152654240515021a465426586a4619495649164215464526152654242512165619491542154))).map Grid.toRows)
private def box36647_11_gram362_run8 : Option (Grid 11) := box36647_11_gram362_run8Rows.map Grid.ofRows
private theorem box36647_11_gram362_run8_eq : (box36647_11_gram362_run0.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864956491546154215464526152654240515021a465426586a4619495649164215464526152654242512165619491542154)) = box36647_11_gram362_run8 := by decide +kernel

private def box36647_11_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram362_run8.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864956491546154215464526152654240515021a465426586a46194956491642154))).map Grid.toRows)
private def box36647_11_gram362_run16 : Option (Grid 11) := box36647_11_gram362_run16Rows.map Grid.ofRows
private theorem box36647_11_gram362_run16_eq : (box36647_11_gram362_run8.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864956491546154215464526152654240515021a465426586a46194956491642154)) = box36647_11_gram362_run16 := by decide +kernel

private def box36647_11_gram362_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram362_run16.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a964986495649154615421546452615265424051))).map Grid.toRows)
private def box36647_11_gram362_run24 : Option (Grid 11) := box36647_11_gram362_run24Rows.map Grid.ofRows
private theorem box36647_11_gram362_run24_eq : (box36647_11_gram362_run16.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a964986495649154615421546452615265424051)) = box36647_11_gram362_run24 := by decide +kernel

private def box36647_11_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram362_run24.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864))).map Grid.toRows)
private def box36647_11_gram362_run32 : Option (Grid 11) := box36647_11_gram362_run32Rows.map Grid.ofRows
private theorem box36647_11_gram362_run32_eq : (box36647_11_gram362_run24.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864)) = box36647_11_gram362_run32 := by decide +kernel

private def box36647_11_gram362_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram362_run32.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a9))).map Grid.toRows)
private def box36647_11_gram362_run40 : Option (Grid 11) := box36647_11_gram362_run40Rows.map Grid.ofRows
private theorem box36647_11_gram362_run40_eq : (box36647_11_gram362_run32.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a9)) = box36647_11_gram362_run40 := by decide +kernel

private def box36647_11_gram362_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram362_run40.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452))).map Grid.toRows)
private def box36647_11_gram362_run48 : Option (Grid 11) := box36647_11_gram362_run48Rows.map Grid.ofRows
private theorem box36647_11_gram362_run48_eq : (box36647_11_gram362_run40.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452)) = box36647_11_gram362_run48 := by decide +kernel

private def box36647_11_gram362_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram362_run48.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265))).map Grid.toRows)
private def box36647_11_gram362_run56 : Option (Grid 11) := box36647_11_gram362_run56Rows.map Grid.ofRows
private theorem box36647_11_gram362_run56_eq : (box36647_11_gram362_run48.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265)) = box36647_11_gram362_run56 := by decide +kernel

private def box36647_11_gram362_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram362_run56.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961))).map Grid.toRows)
private def box36647_11_gram362_run64 : Option (Grid 11) := box36647_11_gram362_run64Rows.map Grid.ofRows
private theorem box36647_11_gram362_run64_eq : (box36647_11_gram362_run56.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a990a8985492548054a961)) = box36647_11_gram362_run64 := by decide +kernel

private def box36647_11_gram362_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram362_run64.bind (run row36647Orientation.signs 2 0x84a2a482))).map Grid.toRows)
private def box36647_11_gram362_run72 : Option (Grid 11) := box36647_11_gram362_run72Rows.map Grid.ofRows
private theorem box36647_11_gram362_run72_eq : (box36647_11_gram362_run64.bind (run row36647Orientation.signs 2 0x84a2a482)) = box36647_11_gram362_run72 := by decide +kernel

private theorem box36647_11_gram362_run : box36647_11_gram356_right.bind (run row36647Orientation.signs 74 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864956491546154215464526152654240515021a465426586a46194956491642154645261526542425121656194915421546152425182a621a6a465426561949564) = box36647_11_gram362_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864956491546154215464526152654240515021a465426586a46194956491642154645261526542425121656194915421546152425182a621a6a465426561949564 box36647_11_gram362_run0_eq (run_from_eq row36647Orientation.signs 8 58 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864956491546154215464526152654240515021a465426586a4619495649164215464526152654242512165619491542154 box36647_11_gram362_run8_eq (run_from_eq row36647Orientation.signs 8 50 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864956491546154215464526152654240515021a465426586a46194956491642154 box36647_11_gram362_run16_eq (run_from_eq row36647Orientation.signs 8 42 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a964986495649154615421546452615265424051 box36647_11_gram362_run24_eq (run_from_eq row36647Orientation.signs 8 34 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864 box36647_11_gram362_run32_eq (run_from_eq row36647Orientation.signs 8 26 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a9 box36647_11_gram362_run40_eq (run_from_eq row36647Orientation.signs 8 18 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452 box36647_11_gram362_run48_eq (run_from_eq row36647Orientation.signs 8 10 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265 box36647_11_gram362_run56_eq (run_from_eq row36647Orientation.signs 8 2 0x84a2a4828290821082a990a8985492548054a961 box36647_11_gram362_run64_eq (box36647_11_gram362_run72_eq)))))))))

def box36647_11_gram362 : Tree 11 := .close 74 0x84a2a4828290821082a990a8985492548054a961a06195419041a0215021402185a94265a1658194956491649154615421546452615260526542a96150618041402181a985a6a2654265a16586a48694a9649864956491546154215464526152654240515021a465426586a46194956491642154645261526542425121656194915421546152425182a621a6a465426561949564
private theorem box36647_11_gram362_checked : box36647_11_gram362.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram356_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram362_run (by decide +kernel)

def box36647_11_gram356 : Tree 11 := .split 3 0x91549564a052 4 6 (-161947168607979) box36647_11_gram357 box36647_11_gram362
private theorem box36647_11_gram356_checked : box36647_11_gram356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram348_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram356_run box36647_11_gram356_left_eq box36647_11_gram356_right_eq box36647_11_gram357_checked box36647_11_gram362_checked

def box36647_11_gram348 : Tree 11 := .split 1 0x42a6 4 5 (12231384150709) box36647_11_gram349 box36647_11_gram356
theorem box36647_11_gram348_checked : box36647_11_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram324_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram348_run box36647_11_gram348_left_eq box36647_11_gram348_right_eq box36647_11_gram349_checked box36647_11_gram356_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
