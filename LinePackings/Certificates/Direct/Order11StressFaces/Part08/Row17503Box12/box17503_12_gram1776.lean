module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram1776_run : box17503_12_gram1775_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1775_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1775_left

private def box17503_12_gram1776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1775_left 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram1776_left : Option (Grid 11) := box17503_12_gram1776_leftRows.map Grid.ofRows
private theorem box17503_12_gram1776_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1775_left 0 0 8 10 (-13398837472053) false = box17503_12_gram1776_left := by decide +kernel

private def box17503_12_gram1776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1775_left 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram1776_right : Option (Grid 11) := box17503_12_gram1776_rightRows.map Grid.ofRows
private theorem box17503_12_gram1776_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1775_left 0 0 8 10 (-13398837472053) true = box17503_12_gram1776_right := by decide +kernel

private def box17503_12_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1776_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram1777_run0 : Option (Grid 11) := box17503_12_gram1777_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1777_run0_eq : (box17503_12_gram1776_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram1777_run0 := by decide +kernel

private theorem box17503_12_gram1777_run : box17503_12_gram1776_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_12_gram1777_run0 :=
  box17503_12_gram1777_run0_eq

private def box17503_12_gram1777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1777_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1777_left : Option (Grid 11) := box17503_12_gram1777_leftRows.map Grid.ofRows
private theorem box17503_12_gram1777_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1777_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1777_left := by decide +kernel

private def box17503_12_gram1777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1777_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1777_right : Option (Grid 11) := box17503_12_gram1777_rightRows.map Grid.ofRows
private theorem box17503_12_gram1777_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1777_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1777_right := by decide +kernel

private def box17503_12_gram1778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1777_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_12_gram1778_run0 : Option (Grid 11) := box17503_12_gram1778_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1778_run0_eq : (box17503_12_gram1777_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_12_gram1778_run0 := by decide +kernel

private theorem box17503_12_gram1778_run : box17503_12_gram1777_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_12_gram1778_run0 :=
  box17503_12_gram1778_run0_eq

private def box17503_12_gram1778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1778_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1778_left : Option (Grid 11) := box17503_12_gram1778_leftRows.map Grid.ofRows
private theorem box17503_12_gram1778_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1778_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1778_left := by decide +kernel

private def box17503_12_gram1778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1778_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1778_right : Option (Grid 11) := box17503_12_gram1778_rightRows.map Grid.ofRows
private theorem box17503_12_gram1778_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1778_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1778_right := by decide +kernel

private def box17503_12_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1778_left.bind (run row17503Orientation.signs 8 0x4310409890766072978184a0729691839781938143819081408192312130328591849183938184a082a0723071a870a8a0879184918387a193814081a25184a053a851a8918487a3918384a1a3819381a08140818031))).map Grid.toRows)
private def box17503_12_gram1779_run0 : Option (Grid 11) := box17503_12_gram1779_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1779_run0_eq : (box17503_12_gram1778_left.bind (run row17503Orientation.signs 8 0x4310409890766072978184a0729691839781938143819081408192312130328591849183938184a082a0723071a870a8a0879184918387a193814081a25184a053a851a8918487a3918384a1a3819381a08140818031)) = box17503_12_gram1779_run0 := by decide +kernel

private def box17503_12_gram1779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1779_run0.bind (run row17503Orientation.signs 8 0x4310409890766072978184a0729691839781938143819081408192312130328591849183938184a082a0723071a870a8a0879184918387a193814081a25184a053a851a89184))).map Grid.toRows)
private def box17503_12_gram1779_run8 : Option (Grid 11) := box17503_12_gram1779_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1779_run8_eq : (box17503_12_gram1779_run0.bind (run row17503Orientation.signs 8 0x4310409890766072978184a0729691839781938143819081408192312130328591849183938184a082a0723071a870a8a0879184918387a193814081a25184a053a851a89184)) = box17503_12_gram1779_run8 := by decide +kernel

private def box17503_12_gram1779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1779_run8.bind (run row17503Orientation.signs 8 0x4310409890766072978184a0729691839781938143819081408192312130328591849183938184a082a0723071a870a8a08791849183))).map Grid.toRows)
private def box17503_12_gram1779_run16 : Option (Grid 11) := box17503_12_gram1779_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1779_run16_eq : (box17503_12_gram1779_run8.bind (run row17503Orientation.signs 8 0x4310409890766072978184a0729691839781938143819081408192312130328591849183938184a082a0723071a870a8a08791849183)) = box17503_12_gram1779_run16 := by decide +kernel

private def box17503_12_gram1779_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1779_run16.bind (run row17503Orientation.signs 8 0x4310409890766072978184a07296918397819381438190814081923121303285918491839381))).map Grid.toRows)
private def box17503_12_gram1779_run24 : Option (Grid 11) := box17503_12_gram1779_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1779_run24_eq : (box17503_12_gram1779_run16.bind (run row17503Orientation.signs 8 0x4310409890766072978184a07296918397819381438190814081923121303285918491839381)) = box17503_12_gram1779_run24 := by decide +kernel

private def box17503_12_gram1779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1779_run24.bind (run row17503Orientation.signs 8 0x4310409890766072978184a072969183978193814381))).map Grid.toRows)
private def box17503_12_gram1779_run32 : Option (Grid 11) := box17503_12_gram1779_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1779_run32_eq : (box17503_12_gram1779_run24.bind (run row17503Orientation.signs 8 0x4310409890766072978184a072969183978193814381)) = box17503_12_gram1779_run32 := by decide +kernel

private def box17503_12_gram1779_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1779_run32.bind (run row17503Orientation.signs 3 0x431040989076))).map Grid.toRows)
private def box17503_12_gram1779_run40 : Option (Grid 11) := box17503_12_gram1779_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1779_run40_eq : (box17503_12_gram1779_run32.bind (run row17503Orientation.signs 3 0x431040989076)) = box17503_12_gram1779_run40 := by decide +kernel

private theorem box17503_12_gram1779_run : box17503_12_gram1778_left.bind (run row17503Orientation.signs 43 0x4310409890766072978184a0729691839781938143819081408192312130328591849183938184a082a0723071a870a8a0879184918387a193814081a25184a053a851a8918487a3918384a1a3819381a08140818031) = box17503_12_gram1779_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x4310409890766072978184a0729691839781938143819081408192312130328591849183938184a082a0723071a870a8a0879184918387a193814081a25184a053a851a8918487a3918384a1a3819381a08140818031 box17503_12_gram1779_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x4310409890766072978184a0729691839781938143819081408192312130328591849183938184a082a0723071a870a8a0879184918387a193814081a25184a053a851a89184 box17503_12_gram1779_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x4310409890766072978184a0729691839781938143819081408192312130328591849183938184a082a0723071a870a8a08791849183 box17503_12_gram1779_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x4310409890766072978184a07296918397819381438190814081923121303285918491839381 box17503_12_gram1779_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x4310409890766072978184a072969183978193814381 box17503_12_gram1779_run32_eq (box17503_12_gram1779_run40_eq)))))

def box17503_12_gram1779 : Tree 11 := .close 43 0x4310409890766072978184a0729691839781938143819081408192312130328591849183938184a082a0723071a870a8a0879184918387a193814081a25184a053a851a8918487a3918384a1a3819381a08140818031
private theorem box17503_12_gram1779_checked : box17503_12_gram1779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1778_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1779_run (by decide +kernel)

private def box17503_12_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1778_right.bind (run row17503Orientation.signs 8 0x93a8a9419183978187a154a19381438151a8918487a3918384a1a38193818031))).map Grid.toRows)
private def box17503_12_gram1780_run0 : Option (Grid 11) := box17503_12_gram1780_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1780_run0_eq : (box17503_12_gram1778_right.bind (run row17503Orientation.signs 8 0x93a8a9419183978187a154a19381438151a8918487a3918384a1a38193818031)) = box17503_12_gram1780_run0 := by decide +kernel

private def box17503_12_gram1780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1780_run0.bind (run row17503Orientation.signs 8 0x93a8a9419183978187a154a193814381))).map Grid.toRows)
private def box17503_12_gram1780_run8 : Option (Grid 11) := box17503_12_gram1780_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1780_run8_eq : (box17503_12_gram1780_run0.bind (run row17503Orientation.signs 8 0x93a8a9419183978187a154a193814381)) = box17503_12_gram1780_run8 := by decide +kernel

private theorem box17503_12_gram1780_run : box17503_12_gram1778_right.bind (run row17503Orientation.signs 16 0x93a8a9419183978187a154a19381438151a8918487a3918384a1a38193818031) = box17503_12_gram1780_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a8a9419183978187a154a19381438151a8918487a3918384a1a38193818031 box17503_12_gram1780_run0_eq (box17503_12_gram1780_run8_eq)

private def box17503_12_gram1780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1780_run8 0 0 8 10 (-19612408882595) false).map Grid.toRows)
private def box17503_12_gram1780_left : Option (Grid 11) := box17503_12_gram1780_leftRows.map Grid.ofRows
private theorem box17503_12_gram1780_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1780_run8 0 0 8 10 (-19612408882595) false = box17503_12_gram1780_left := by decide +kernel

private def box17503_12_gram1780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1780_run8 0 0 8 10 (-19612408882595) true).map Grid.toRows)
private def box17503_12_gram1780_right : Option (Grid 11) := box17503_12_gram1780_rightRows.map Grid.ofRows
private theorem box17503_12_gram1780_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1780_run8 0 0 8 10 (-19612408882595) true = box17503_12_gram1780_right := by decide +kernel

private def box17503_12_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1780_left.bind (run row17503Orientation.signs 8 0x84104098906292a8a2859285607282a07296a285928582a097a8a285a94182a0a2514051213032549183954354a1425193a853a851a870a850a8a381a0819031))).map Grid.toRows)
private def box17503_12_gram1781_run0 : Option (Grid 11) := box17503_12_gram1781_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1781_run0_eq : (box17503_12_gram1780_left.bind (run row17503Orientation.signs 8 0x84104098906292a8a2859285607282a07296a285928582a097a8a285a94182a0a2514051213032549183954354a1425193a853a851a870a850a8a381a0819031)) = box17503_12_gram1781_run0 := by decide +kernel

private def box17503_12_gram1781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1781_run0.bind (run row17503Orientation.signs 8 0x84104098906292a8a2859285607282a07296a285928582a097a8a285a94182a0a2514051213032549183954354a14251))).map Grid.toRows)
private def box17503_12_gram1781_run8 : Option (Grid 11) := box17503_12_gram1781_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1781_run8_eq : (box17503_12_gram1781_run0.bind (run row17503Orientation.signs 8 0x84104098906292a8a2859285607282a07296a285928582a097a8a285a94182a0a2514051213032549183954354a14251)) = box17503_12_gram1781_run8 := by decide +kernel

private def box17503_12_gram1781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1781_run8.bind (run row17503Orientation.signs 8 0x84104098906292a8a2859285607282a07296a285928582a097a8a285a94182a0))).map Grid.toRows)
private def box17503_12_gram1781_run16 : Option (Grid 11) := box17503_12_gram1781_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1781_run16_eq : (box17503_12_gram1781_run8.bind (run row17503Orientation.signs 8 0x84104098906292a8a2859285607282a07296a285928582a097a8a285a94182a0)) = box17503_12_gram1781_run16 := by decide +kernel

private def box17503_12_gram1781_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1781_run16.bind (run row17503Orientation.signs 8 0x84104098906292a8a2859285607282a0))).map Grid.toRows)
private def box17503_12_gram1781_run24 : Option (Grid 11) := box17503_12_gram1781_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1781_run24_eq : (box17503_12_gram1781_run16.bind (run row17503Orientation.signs 8 0x84104098906292a8a2859285607282a0)) = box17503_12_gram1781_run24 := by decide +kernel

private theorem box17503_12_gram1781_run : box17503_12_gram1780_left.bind (run row17503Orientation.signs 32 0x84104098906292a8a2859285607282a07296a285928582a097a8a285a94182a0a2514051213032549183954354a1425193a853a851a870a850a8a381a0819031) = box17503_12_gram1781_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x84104098906292a8a2859285607282a07296a285928582a097a8a285a94182a0a2514051213032549183954354a1425193a853a851a870a850a8a381a0819031 box17503_12_gram1781_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x84104098906292a8a2859285607282a07296a285928582a097a8a285a94182a0a2514051213032549183954354a14251 box17503_12_gram1781_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x84104098906292a8a2859285607282a07296a285928582a097a8a285a94182a0 box17503_12_gram1781_run16_eq (box17503_12_gram1781_run24_eq)))

def box17503_12_gram1781 : Tree 11 := .close 32 0x84104098906292a8a2859285607282a07296a285928582a097a8a285a94182a0a2514051213032549183954354a1425193a853a851a870a850a8a381a0819031
private theorem box17503_12_gram1781_checked : box17503_12_gram1781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1780_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1781_run (by decide +kernel)

private def box17503_12_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1780_right.bind (run row17503Orientation.signs 8 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a94192319031213097a895a850a832549183954354a1a9814251a94193a853a851a870a89184918387a184a1a981a381a081))).map Grid.toRows)
private def box17503_12_gram1782_run0 : Option (Grid 11) := box17503_12_gram1782_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1782_run0_eq : (box17503_12_gram1780_right.bind (run row17503Orientation.signs 8 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a94192319031213097a895a850a832549183954354a1a9814251a94193a853a851a870a89184918387a184a1a981a381a081)) = box17503_12_gram1782_run0 := by decide +kernel

private def box17503_12_gram1782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1782_run0.bind (run row17503Orientation.signs 8 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a94192319031213097a895a850a832549183954354a1a9814251a94193a853a851a8))).map Grid.toRows)
private def box17503_12_gram1782_run8 : Option (Grid 11) := box17503_12_gram1782_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1782_run8_eq : (box17503_12_gram1782_run0.bind (run row17503Orientation.signs 8 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a94192319031213097a895a850a832549183954354a1a9814251a94193a853a851a8)) = box17503_12_gram1782_run8 := by decide +kernel

private def box17503_12_gram1782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1782_run8.bind (run row17503Orientation.signs 8 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a94192319031213097a895a850a832549183))).map Grid.toRows)
private def box17503_12_gram1782_run16 : Option (Grid 11) := box17503_12_gram1782_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1782_run16_eq : (box17503_12_gram1782_run8.bind (run row17503Orientation.signs 8 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a94192319031213097a895a850a832549183)) = box17503_12_gram1782_run16 := by decide +kernel

private def box17503_12_gram1782_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1782_run16.bind (run row17503Orientation.signs 8 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a941))).map Grid.toRows)
private def box17503_12_gram1782_run24 : Option (Grid 11) := box17503_12_gram1782_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1782_run24_eq : (box17503_12_gram1782_run16.bind (run row17503Orientation.signs 8 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a941)) = box17503_12_gram1782_run24 := by decide +kernel

private def box17503_12_gram1782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1782_run24.bind (run row17503Orientation.signs 8 0x905295a190a150a19251a9419541a041a980958091804098))).map Grid.toRows)
private def box17503_12_gram1782_run32 : Option (Grid 11) := box17503_12_gram1782_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1782_run32_eq : (box17503_12_gram1782_run24.bind (run row17503Orientation.signs 8 0x905295a190a150a19251a9419541a041a980958091804098)) = box17503_12_gram1782_run32 := by decide +kernel

private def box17503_12_gram1782_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1782_run32.bind (run row17503Orientation.signs 4 0x905295a190a150a1))).map Grid.toRows)
private def box17503_12_gram1782_run40 : Option (Grid 11) := box17503_12_gram1782_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1782_run40_eq : (box17503_12_gram1782_run32.bind (run row17503Orientation.signs 4 0x905295a190a150a1)) = box17503_12_gram1782_run40 := by decide +kernel

private theorem box17503_12_gram1782_run : box17503_12_gram1780_right.bind (run row17503Orientation.signs 44 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a94192319031213097a895a850a832549183954354a1a9814251a94193a853a851a870a89184918387a184a1a981a381a081) = box17503_12_gram1782_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a94192319031213097a895a850a832549183954354a1a9814251a94193a853a851a870a89184918387a184a1a981a381a081 box17503_12_gram1782_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a94192319031213097a895a850a832549183954354a1a9814251a94193a853a851a8 box17503_12_gram1782_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a94192319031213097a895a850a832549183 box17503_12_gram1782_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a941 box17503_12_gram1782_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x905295a190a150a19251a9419541a041a980958091804098 box17503_12_gram1782_run32_eq (box17503_12_gram1782_run40_eq)))))

def box17503_12_gram1782 : Tree 11 := .close 44 0x905295a190a150a19251a9419541a041a9809580918040989076607297a890a87296a9819251a94192319031213097a895a850a832549183954354a1a9814251a94193a853a851a870a89184918387a184a1a981a381a081
private theorem box17503_12_gram1782_checked : box17503_12_gram1782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1780_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1782_run (by decide +kernel)

def box17503_12_gram1780 : Tree 11 := .split 16 0x93a8a9419183978187a154a19381438151a8918487a3918384a1a38193818031 8 10 (-19612408882595) box17503_12_gram1781 box17503_12_gram1782
private theorem box17503_12_gram1780_checked : box17503_12_gram1780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1778_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1780_run box17503_12_gram1780_left_eq box17503_12_gram1780_right_eq box17503_12_gram1781_checked box17503_12_gram1782_checked

def box17503_12_gram1778 : Tree 11 := .split 1 0x84a1 1 8 (163608991697155) box17503_12_gram1779 box17503_12_gram1780
private theorem box17503_12_gram1778_checked : box17503_12_gram1778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1777_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1778_run box17503_12_gram1778_left_eq box17503_12_gram1778_right_eq box17503_12_gram1779_checked box17503_12_gram1780_checked

private def box17503_12_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1777_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram1783_run0 : Option (Grid 11) := box17503_12_gram1783_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1783_run0_eq : (box17503_12_gram1777_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram1783_run0 := by decide +kernel

private theorem box17503_12_gram1783_run : box17503_12_gram1777_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram1783_run0 :=
  box17503_12_gram1783_run0_eq

private def box17503_12_gram1783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1783_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1783_left : Option (Grid 11) := box17503_12_gram1783_leftRows.map Grid.ofRows
private theorem box17503_12_gram1783_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1783_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1783_left := by decide +kernel

private def box17503_12_gram1783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1783_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1783_right : Option (Grid 11) := box17503_12_gram1783_rightRows.map Grid.ofRows
private theorem box17503_12_gram1783_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1783_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1783_right := by decide +kernel

private def box17503_12_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1783_left.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a285918382a0a285918482a0a28584a082a0a28582a0a28582a0a285408184a082a04081a25153a851a887a384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1784_run0 : Option (Grid 11) := box17503_12_gram1784_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1784_run0_eq : (box17503_12_gram1783_left.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a285918382a0a285918482a0a28584a082a0a28582a0a28582a0a285408184a082a04081a25153a851a887a384a1a3819381a0818031)) = box17503_12_gram1784_run0 := by decide +kernel

private def box17503_12_gram1784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1784_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a285918382a0a285918482a0a28584a082a0a28582a0a28582a0a285408184a082a04081a251))).map Grid.toRows)
private def box17503_12_gram1784_run8 : Option (Grid 11) := box17503_12_gram1784_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1784_run8_eq : (box17503_12_gram1784_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a285918382a0a285918482a0a28584a082a0a28582a0a28582a0a285408184a082a04081a251)) = box17503_12_gram1784_run8 := by decide +kernel

private def box17503_12_gram1784_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1784_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a285918382a0a285918482a0a28584a082a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1784_run16 : Option (Grid 11) := box17503_12_gram1784_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1784_run16_eq : (box17503_12_gram1784_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a285918382a0a285918482a0a28584a082a0a28582a0)) = box17503_12_gram1784_run16 := by decide +kernel

private def box17503_12_gram1784_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1784_run16.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a285918382a0))).map Grid.toRows)
private def box17503_12_gram1784_run24 : Option (Grid 11) := box17503_12_gram1784_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1784_run24_eq : (box17503_12_gram1784_run16.bind (run row17503Orientation.signs 8 0xa285918382a093a8a28582a0a285a94182a0a285918382a0)) = box17503_12_gram1784_run24 := by decide +kernel

private def box17503_12_gram1784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1784_run24.bind (run row17503Orientation.signs 4 0xa285918382a093a8))).map Grid.toRows)
private def box17503_12_gram1784_run32 : Option (Grid 11) := box17503_12_gram1784_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1784_run32_eq : (box17503_12_gram1784_run24.bind (run row17503Orientation.signs 4 0xa285918382a093a8)) = box17503_12_gram1784_run32 := by decide +kernel

private theorem box17503_12_gram1784_run : box17503_12_gram1783_left.bind (run row17503Orientation.signs 36 0xa285918382a093a8a28582a0a285a94182a0a285918382a0a285918482a0a28584a082a0a28582a0a28582a0a285408184a082a04081a25153a851a887a384a1a3819381a0818031) = box17503_12_gram1784_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa285918382a093a8a28582a0a285a94182a0a285918382a0a285918482a0a28584a082a0a28582a0a28582a0a285408184a082a04081a25153a851a887a384a1a3819381a0818031 box17503_12_gram1784_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa285918382a093a8a28582a0a285a94182a0a285918382a0a285918482a0a28584a082a0a28582a0a28582a0a285408184a082a04081a251 box17503_12_gram1784_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa285918382a093a8a28582a0a285a94182a0a285918382a0a285918482a0a28584a082a0a28582a0 box17503_12_gram1784_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa285918382a093a8a28582a0a285a94182a0a285918382a0 box17503_12_gram1784_run24_eq (box17503_12_gram1784_run32_eq))))

private def box17503_12_gram1784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1784_run32 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1784_left : Option (Grid 11) := box17503_12_gram1784_leftRows.map Grid.ofRows
private theorem box17503_12_gram1784_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1784_run32 0 0 1 10 (143883837093418) false = box17503_12_gram1784_left := by decide +kernel

private def box17503_12_gram1784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1784_run32 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1784_right : Option (Grid 11) := box17503_12_gram1784_rightRows.map Grid.ofRows
private theorem box17503_12_gram1784_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1784_run32 0 0 1 10 (143883837093418) true = box17503_12_gram1784_right := by decide +kernel

private def box17503_12_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1784_left.bind (run row17503Orientation.signs 8 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296a2859184918397814381a941923184a082a042a032a0213093a870a8a2853285918487a184a140a1a381a081a94182a0))).map Grid.toRows)
private def box17503_12_gram1785_run0 : Option (Grid 11) := box17503_12_gram1785_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1785_run0_eq : (box17503_12_gram1784_left.bind (run row17503Orientation.signs 8 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296a2859184918397814381a941923184a082a042a032a0213093a870a8a2853285918487a184a140a1a381a081a94182a0)) = box17503_12_gram1785_run0 := by decide +kernel

private def box17503_12_gram1785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1785_run0.bind (run row17503Orientation.signs 8 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296a2859184918397814381a941923184a082a042a032a0213093a870a8a2853285))).map Grid.toRows)
private def box17503_12_gram1785_run8 : Option (Grid 11) := box17503_12_gram1785_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1785_run8_eq : (box17503_12_gram1785_run0.bind (run row17503Orientation.signs 8 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296a2859184918397814381a941923184a082a042a032a0213093a870a8a2853285)) = box17503_12_gram1785_run8 := by decide +kernel

private def box17503_12_gram1785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1785_run8.bind (run row17503Orientation.signs 8 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296a2859184918397814381a941923184a0))).map Grid.toRows)
private def box17503_12_gram1785_run16 : Option (Grid 11) := box17503_12_gram1785_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1785_run16_eq : (box17503_12_gram1785_run8.bind (run row17503Orientation.signs 8 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296a2859184918397814381a941923184a0)) = box17503_12_gram1785_run16 := by decide +kernel

private def box17503_12_gram1785_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1785_run16.bind (run row17503Orientation.signs 8 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296))).map Grid.toRows)
private def box17503_12_gram1785_run24 : Option (Grid 11) := box17503_12_gram1785_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1785_run24_eq : (box17503_12_gram1785_run16.bind (run row17503Orientation.signs 8 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296)) = box17503_12_gram1785_run24 := by decide +kernel

private def box17503_12_gram1785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1785_run24.bind (run row17503Orientation.signs 8 0x9062923190312130321093a821a442939183))).map Grid.toRows)
private def box17503_12_gram1785_run32 : Option (Grid 11) := box17503_12_gram1785_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1785_run32_eq : (box17503_12_gram1785_run24.bind (run row17503Orientation.signs 8 0x9062923190312130321093a821a442939183)) = box17503_12_gram1785_run32 := by decide +kernel

private def box17503_12_gram1785_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1785_run32.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_12_gram1785_run40 : Option (Grid 11) := box17503_12_gram1785_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1785_run40_eq : (box17503_12_gram1785_run32.bind (run row17503Orientation.signs 1 0x9062)) = box17503_12_gram1785_run40 := by decide +kernel

private theorem box17503_12_gram1785_run : box17503_12_gram1784_left.bind (run row17503Orientation.signs 41 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296a2859184918397814381a941923184a082a042a032a0213093a870a8a2853285918487a184a140a1a381a081a94182a0) = box17503_12_gram1785_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296a2859184918397814381a941923184a082a042a032a0213093a870a8a2853285918487a184a140a1a381a081a94182a0 box17503_12_gram1785_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296a2859184918397814381a941923184a082a042a032a0213093a870a8a2853285 box17503_12_gram1785_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296a2859184918397814381a941923184a0 box17503_12_gram1785_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296 box17503_12_gram1785_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x9062923190312130321093a821a442939183 box17503_12_gram1785_run32_eq (box17503_12_gram1785_run40_eq)))))

def box17503_12_gram1785 : Tree 11 := .close 41 0x9062923190312130321093a821a4429391836072a94192313240213093a842987296a2859184918397814381a941923184a082a042a032a0213093a870a8a2853285918487a184a140a1a381a081a94182a0
private theorem box17503_12_gram1785_checked : box17503_12_gram1785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1784_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1785_run (by decide +kernel)

private def box17503_12_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1784_right.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324093a892a84298a285a9434381923182a042a0a285328584a140a1a381a941a04182a0))).map Grid.toRows)
private def box17503_12_gram1786_run0 : Option (Grid 11) := box17503_12_gram1786_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1786_run0_eq : (box17503_12_gram1784_right.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324093a892a84298a285a9434381923182a042a0a285328584a140a1a381a941a04182a0)) = box17503_12_gram1786_run0 := by decide +kernel

private def box17503_12_gram1786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1786_run0.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324093a892a84298a285a9434381923182a042a0))).map Grid.toRows)
private def box17503_12_gram1786_run8 : Option (Grid 11) := box17503_12_gram1786_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1786_run8_eq : (box17503_12_gram1786_run0.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324093a892a84298a285a9434381923182a042a0)) = box17503_12_gram1786_run8 := by decide +kernel

private def box17503_12_gram1786_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1786_run8.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324093a8))).map Grid.toRows)
private def box17503_12_gram1786_run16 : Option (Grid 11) := box17503_12_gram1786_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1786_run16_eq : (box17503_12_gram1786_run8.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324093a8)) = box17503_12_gram1786_run16 := by decide +kernel

private theorem box17503_12_gram1786_run : box17503_12_gram1784_right.bind (run row17503Orientation.signs 24 0x934242a12130321021a44293324093a892a84298a285a9434381923182a042a0a285328584a140a1a381a941a04182a0) = box17503_12_gram1786_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x934242a12130321021a44293324093a892a84298a285a9434381923182a042a0a285328584a140a1a381a941a04182a0 box17503_12_gram1786_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x934242a12130321021a44293324093a892a84298a285a9434381923182a042a0 box17503_12_gram1786_run8_eq (box17503_12_gram1786_run16_eq))

def box17503_12_gram1786 : Tree 11 := .close 24 0x934242a12130321021a44293324093a892a84298a285a9434381923182a042a0a285328584a140a1a381a941a04182a0
private theorem box17503_12_gram1786_checked : box17503_12_gram1786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1784_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1786_run (by decide +kernel)

def box17503_12_gram1784 : Tree 11 := .split 36 0xa285918382a093a8a28582a0a285a94182a0a285918382a0a285918482a0a28584a082a0a28582a0a28582a0a285408184a082a04081a25153a851a887a384a1a3819381a0818031 1 10 (143883837093418) box17503_12_gram1785 box17503_12_gram1786
private theorem box17503_12_gram1784_checked : box17503_12_gram1784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1783_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1784_run box17503_12_gram1784_left_eq box17503_12_gram1784_right_eq box17503_12_gram1785_checked box17503_12_gram1786_checked

private def box17503_12_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1783_right.bind (run row17503Orientation.signs 5 0x9081918484a193818031))).map Grid.toRows)
private def box17503_12_gram1787_run0 : Option (Grid 11) := box17503_12_gram1787_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1787_run0_eq : (box17503_12_gram1783_right.bind (run row17503Orientation.signs 5 0x9081918484a193818031)) = box17503_12_gram1787_run0 := by decide +kernel

private theorem box17503_12_gram1787_run : box17503_12_gram1783_right.bind (run row17503Orientation.signs 5 0x9081918484a193818031) = box17503_12_gram1787_run0 :=
  box17503_12_gram1787_run0_eq

private def box17503_12_gram1787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1787_run0 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1787_left : Option (Grid 11) := box17503_12_gram1787_leftRows.map Grid.ofRows
private theorem box17503_12_gram1787_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1787_run0 0 0 1 10 (143883837093418) false = box17503_12_gram1787_left := by decide +kernel

private def box17503_12_gram1787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1787_run0 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1787_right : Option (Grid 11) := box17503_12_gram1787_rightRows.map Grid.ofRows
private theorem box17503_12_gram1787_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1787_run0 0 0 1 10 (143883837093418) true = box17503_12_gram1787_right := by decide +kernel

private def box17503_12_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1787_left.bind (run row17503Orientation.signs 8 0x9183a251213093a832544251a941213032549183425193a854a14381a94153a851a89184918384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1788_run0 : Option (Grid 11) := box17503_12_gram1788_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1788_run0_eq : (box17503_12_gram1787_left.bind (run row17503Orientation.signs 8 0x9183a251213093a832544251a941213032549183425193a854a14381a94153a851a89184918384a1a381a081)) = box17503_12_gram1788_run0 := by decide +kernel

private def box17503_12_gram1788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1788_run0.bind (run row17503Orientation.signs 8 0x9183a251213093a832544251a941213032549183425193a854a14381))).map Grid.toRows)
private def box17503_12_gram1788_run8 : Option (Grid 11) := box17503_12_gram1788_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1788_run8_eq : (box17503_12_gram1788_run0.bind (run row17503Orientation.signs 8 0x9183a251213093a832544251a941213032549183425193a854a14381)) = box17503_12_gram1788_run8 := by decide +kernel

private def box17503_12_gram1788_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1788_run8.bind (run row17503Orientation.signs 6 0x9183a251213093a832544251))).map Grid.toRows)
private def box17503_12_gram1788_run16 : Option (Grid 11) := box17503_12_gram1788_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1788_run16_eq : (box17503_12_gram1788_run8.bind (run row17503Orientation.signs 6 0x9183a251213093a832544251)) = box17503_12_gram1788_run16 := by decide +kernel

private theorem box17503_12_gram1788_run : box17503_12_gram1787_left.bind (run row17503Orientation.signs 22 0x9183a251213093a832544251a941213032549183425193a854a14381a94153a851a89184918384a1a381a081) = box17503_12_gram1788_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9183a251213093a832544251a941213032549183425193a854a14381a94153a851a89184918384a1a381a081 box17503_12_gram1788_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9183a251213093a832544251a941213032549183425193a854a14381 box17503_12_gram1788_run8_eq (box17503_12_gram1788_run16_eq))

private def box17503_12_gram1788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1788_run16 0 0 8 10 (-19612408882595) false).map Grid.toRows)
private def box17503_12_gram1788_left : Option (Grid 11) := box17503_12_gram1788_leftRows.map Grid.ofRows
private theorem box17503_12_gram1788_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1788_run16 0 0 8 10 (-19612408882595) false = box17503_12_gram1788_left := by decide +kernel

private def box17503_12_gram1788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1788_run16 0 0 8 10 (-19612408882595) true).map Grid.toRows)
private def box17503_12_gram1788_right : Option (Grid 11) := box17503_12_gram1788_rightRows.map Grid.ofRows
private theorem box17503_12_gram1788_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1788_run16 0 0 8 10 (-19612408882595) true = box17503_12_gram1788_right := by decide +kernel

private def box17503_12_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1788_left.bind (run row17503Orientation.signs 8 0x906290a892856072a94182a0729692859183954354a14381a25182a0215097a893a853a851a870a850a8a285918487a384a1a381a081a94182a0))).map Grid.toRows)
private def box17503_12_gram1789_run0 : Option (Grid 11) := box17503_12_gram1789_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1789_run0_eq : (box17503_12_gram1788_left.bind (run row17503Orientation.signs 8 0x906290a892856072a94182a0729692859183954354a14381a25182a0215097a893a853a851a870a850a8a285918487a384a1a381a081a94182a0)) = box17503_12_gram1789_run0 := by decide +kernel

private def box17503_12_gram1789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1789_run0.bind (run row17503Orientation.signs 8 0x906290a892856072a94182a0729692859183954354a14381a25182a0215097a893a853a851a870a850a8))).map Grid.toRows)
private def box17503_12_gram1789_run8 : Option (Grid 11) := box17503_12_gram1789_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1789_run8_eq : (box17503_12_gram1789_run0.bind (run row17503Orientation.signs 8 0x906290a892856072a94182a0729692859183954354a14381a25182a0215097a893a853a851a870a850a8)) = box17503_12_gram1789_run8 := by decide +kernel

private def box17503_12_gram1789_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1789_run8.bind (run row17503Orientation.signs 8 0x906290a892856072a94182a0729692859183954354a14381a251))).map Grid.toRows)
private def box17503_12_gram1789_run16 : Option (Grid 11) := box17503_12_gram1789_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1789_run16_eq : (box17503_12_gram1789_run8.bind (run row17503Orientation.signs 8 0x906290a892856072a94182a0729692859183954354a14381a251)) = box17503_12_gram1789_run16 := by decide +kernel

private def box17503_12_gram1789_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1789_run16.bind (run row17503Orientation.signs 5 0x906290a892856072a941))).map Grid.toRows)
private def box17503_12_gram1789_run24 : Option (Grid 11) := box17503_12_gram1789_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1789_run24_eq : (box17503_12_gram1789_run16.bind (run row17503Orientation.signs 5 0x906290a892856072a941)) = box17503_12_gram1789_run24 := by decide +kernel

private theorem box17503_12_gram1789_run : box17503_12_gram1788_left.bind (run row17503Orientation.signs 29 0x906290a892856072a94182a0729692859183954354a14381a25182a0215097a893a853a851a870a850a8a285918487a384a1a381a081a94182a0) = box17503_12_gram1789_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x906290a892856072a94182a0729692859183954354a14381a25182a0215097a893a853a851a870a850a8a285918487a384a1a381a081a94182a0 box17503_12_gram1789_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x906290a892856072a94182a0729692859183954354a14381a25182a0215097a893a853a851a870a850a8 box17503_12_gram1789_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x906290a892856072a94182a0729692859183954354a14381a251 box17503_12_gram1789_run16_eq (box17503_12_gram1789_run24_eq)))

def box17503_12_gram1789 : Tree 11 := .close 29 0x906290a892856072a94182a0729692859183954354a14381a25182a0215097a893a853a851a870a850a8a285918487a384a1a381a081a94182a0
private theorem box17503_12_gram1789_checked : box17503_12_gram1789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1788_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1789_run (by decide +kernel)

private def box17503_12_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1788_right.bind (run row17503Orientation.signs 8 0x80949062923132402130429632546072425140516450213090a8729692853254954354a1657182a097a875a853a851a870a850a84398a285918487a384a140a1a981a381a081a941))).map Grid.toRows)
private def box17503_12_gram1790_run0 : Option (Grid 11) := box17503_12_gram1790_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1790_run0_eq : (box17503_12_gram1788_right.bind (run row17503Orientation.signs 8 0x80949062923132402130429632546072425140516450213090a8729692853254954354a1657182a097a875a853a851a870a850a84398a285918487a384a140a1a981a381a081a941)) = box17503_12_gram1790_run0 := by decide +kernel

private def box17503_12_gram1790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1790_run0.bind (run row17503Orientation.signs 8 0x80949062923132402130429632546072425140516450213090a8729692853254954354a1657182a097a875a853a851a870a850a84398a285))).map Grid.toRows)
private def box17503_12_gram1790_run8 : Option (Grid 11) := box17503_12_gram1790_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1790_run8_eq : (box17503_12_gram1790_run0.bind (run row17503Orientation.signs 8 0x80949062923132402130429632546072425140516450213090a8729692853254954354a1657182a097a875a853a851a870a850a84398a285)) = box17503_12_gram1790_run8 := by decide +kernel

private def box17503_12_gram1790_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1790_run8.bind (run row17503Orientation.signs 8 0x80949062923132402130429632546072425140516450213090a8729692853254954354a1657182a0))).map Grid.toRows)
private def box17503_12_gram1790_run16 : Option (Grid 11) := box17503_12_gram1790_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1790_run16_eq : (box17503_12_gram1790_run8.bind (run row17503Orientation.signs 8 0x80949062923132402130429632546072425140516450213090a8729692853254954354a1657182a0)) = box17503_12_gram1790_run16 := by decide +kernel

private def box17503_12_gram1790_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1790_run16.bind (run row17503Orientation.signs 8 0x809490629231324021304296325460724251405164502130))).map Grid.toRows)
private def box17503_12_gram1790_run24 : Option (Grid 11) := box17503_12_gram1790_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1790_run24_eq : (box17503_12_gram1790_run16.bind (run row17503Orientation.signs 8 0x809490629231324021304296325460724251405164502130)) = box17503_12_gram1790_run24 := by decide +kernel

private def box17503_12_gram1790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1790_run24.bind (run row17503Orientation.signs 4 0x8094906292313240))).map Grid.toRows)
private def box17503_12_gram1790_run32 : Option (Grid 11) := box17503_12_gram1790_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1790_run32_eq : (box17503_12_gram1790_run24.bind (run row17503Orientation.signs 4 0x8094906292313240)) = box17503_12_gram1790_run32 := by decide +kernel

private theorem box17503_12_gram1790_run : box17503_12_gram1788_right.bind (run row17503Orientation.signs 36 0x80949062923132402130429632546072425140516450213090a8729692853254954354a1657182a097a875a853a851a870a850a84398a285918487a384a140a1a981a381a081a941) = box17503_12_gram1790_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x80949062923132402130429632546072425140516450213090a8729692853254954354a1657182a097a875a853a851a870a850a84398a285918487a384a140a1a981a381a081a941 box17503_12_gram1790_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x80949062923132402130429632546072425140516450213090a8729692853254954354a1657182a097a875a853a851a870a850a84398a285 box17503_12_gram1790_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x80949062923132402130429632546072425140516450213090a8729692853254954354a1657182a0 box17503_12_gram1790_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x809490629231324021304296325460724251405164502130 box17503_12_gram1790_run24_eq (box17503_12_gram1790_run32_eq))))

def box17503_12_gram1790 : Tree 11 := .close 36 0x80949062923132402130429632546072425140516450213090a8729692853254954354a1657182a097a875a853a851a870a850a84398a285918487a384a140a1a981a381a081a941
private theorem box17503_12_gram1790_checked : box17503_12_gram1790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1788_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1790_run (by decide +kernel)

def box17503_12_gram1788 : Tree 11 := .split 22 0x9183a251213093a832544251a941213032549183425193a854a14381a94153a851a89184918384a1a381a081 8 10 (-19612408882595) box17503_12_gram1789 box17503_12_gram1790
private theorem box17503_12_gram1788_checked : box17503_12_gram1788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1787_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1788_run box17503_12_gram1788_left_eq box17503_12_gram1788_right_eq box17503_12_gram1789_checked box17503_12_gram1790_checked

private def box17503_12_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1787_right.bind (run row17503Orientation.signs 8 0x9183a251213093a8325454a14251a941213051a432549183425154a1438153a851a851a4918484a1a381a081))).map Grid.toRows)
private def box17503_12_gram1791_run0 : Option (Grid 11) := box17503_12_gram1791_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1791_run0_eq : (box17503_12_gram1787_right.bind (run row17503Orientation.signs 8 0x9183a251213093a8325454a14251a941213051a432549183425154a1438153a851a851a4918484a1a381a081)) = box17503_12_gram1791_run0 := by decide +kernel

private def box17503_12_gram1791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1791_run0.bind (run row17503Orientation.signs 8 0x9183a251213093a8325454a14251a941213051a432549183425154a1))).map Grid.toRows)
private def box17503_12_gram1791_run8 : Option (Grid 11) := box17503_12_gram1791_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1791_run8_eq : (box17503_12_gram1791_run0.bind (run row17503Orientation.signs 8 0x9183a251213093a8325454a14251a941213051a432549183425154a1)) = box17503_12_gram1791_run8 := by decide +kernel

private def box17503_12_gram1791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1791_run8.bind (run row17503Orientation.signs 6 0x9183a251213093a8325454a1))).map Grid.toRows)
private def box17503_12_gram1791_run16 : Option (Grid 11) := box17503_12_gram1791_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1791_run16_eq : (box17503_12_gram1791_run8.bind (run row17503Orientation.signs 6 0x9183a251213093a8325454a1)) = box17503_12_gram1791_run16 := by decide +kernel

private theorem box17503_12_gram1791_run : box17503_12_gram1787_right.bind (run row17503Orientation.signs 22 0x9183a251213093a8325454a14251a941213051a432549183425154a1438153a851a851a4918484a1a381a081) = box17503_12_gram1791_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9183a251213093a8325454a14251a941213051a432549183425154a1438153a851a851a4918484a1a381a081 box17503_12_gram1791_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9183a251213093a8325454a14251a941213051a432549183425154a1 box17503_12_gram1791_run8_eq (box17503_12_gram1791_run16_eq))

private def box17503_12_gram1791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1791_run16 0 0 8 10 (-19612408882595) false).map Grid.toRows)
private def box17503_12_gram1791_left : Option (Grid 11) := box17503_12_gram1791_leftRows.map Grid.ofRows
private theorem box17503_12_gram1791_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1791_run16 0 0 8 10 (-19612408882595) false = box17503_12_gram1791_left := by decide +kernel

private def box17503_12_gram1791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1791_run16 0 0 8 10 (-19612408882595) true).map Grid.toRows)
private def box17503_12_gram1791_right : Option (Grid 11) := box17503_12_gram1791_rightRows.map Grid.ofRows
private theorem box17503_12_gram1791_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1791_run16 0 0 8 10 (-19612408882595) true = box17503_12_gram1791_right := by decide +kernel

private def box17503_12_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1791_left.bind (run row17503Orientation.signs 8 0xa84084104098905290a89285954354a14381a94182a095a853a851a850a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram1792_run0 : Option (Grid 11) := box17503_12_gram1792_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1792_run0_eq : (box17503_12_gram1791_left.bind (run row17503Orientation.signs 8 0xa84084104098905290a89285954354a14381a94182a095a853a851a850a8a285918484a140a1a381a08182a0)) = box17503_12_gram1792_run0 := by decide +kernel

private def box17503_12_gram1792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1792_run0.bind (run row17503Orientation.signs 8 0xa84084104098905290a89285954354a14381a94182a095a853a851a8))).map Grid.toRows)
private def box17503_12_gram1792_run8 : Option (Grid 11) := box17503_12_gram1792_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1792_run8_eq : (box17503_12_gram1792_run0.bind (run row17503Orientation.signs 8 0xa84084104098905290a89285954354a14381a94182a095a853a851a8)) = box17503_12_gram1792_run8 := by decide +kernel

private def box17503_12_gram1792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1792_run8.bind (run row17503Orientation.signs 6 0xa84084104098905290a89285))).map Grid.toRows)
private def box17503_12_gram1792_run16 : Option (Grid 11) := box17503_12_gram1792_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1792_run16_eq : (box17503_12_gram1792_run8.bind (run row17503Orientation.signs 6 0xa84084104098905290a89285)) = box17503_12_gram1792_run16 := by decide +kernel

private theorem box17503_12_gram1792_run : box17503_12_gram1791_left.bind (run row17503Orientation.signs 22 0xa84084104098905290a89285954354a14381a94182a095a853a851a850a8a285918484a140a1a381a08182a0) = box17503_12_gram1792_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa84084104098905290a89285954354a14381a94182a095a853a851a850a8a285918484a140a1a381a08182a0 box17503_12_gram1792_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa84084104098905290a89285954354a14381a94182a095a853a851a8 box17503_12_gram1792_run8_eq (box17503_12_gram1792_run16_eq))

def box17503_12_gram1792 : Tree 11 := .close 22 0xa84084104098905290a89285954354a14381a94182a095a853a851a850a8a285918484a140a1a381a08182a0
private theorem box17503_12_gram1792_checked : box17503_12_gram1792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1791_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1792_run (by decide +kernel)

private def box17503_12_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1791_right.bind (run row17503Orientation.signs 8 0x43104098906292856072405182a072969285954354a1a25182a0215097a853a851a870a850a84398a28587a384a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1793_run0 : Option (Grid 11) := box17503_12_gram1793_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1793_run0_eq : (box17503_12_gram1791_right.bind (run row17503Orientation.signs 8 0x43104098906292856072405182a072969285954354a1a25182a0215097a853a851a870a850a84398a28587a384a1a381a081a941)) = box17503_12_gram1793_run0 := by decide +kernel

private def box17503_12_gram1793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1793_run0.bind (run row17503Orientation.signs 8 0x43104098906292856072405182a072969285954354a1a25182a0215097a853a851a870a8))).map Grid.toRows)
private def box17503_12_gram1793_run8 : Option (Grid 11) := box17503_12_gram1793_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1793_run8_eq : (box17503_12_gram1793_run0.bind (run row17503Orientation.signs 8 0x43104098906292856072405182a072969285954354a1a25182a0215097a853a851a870a8)) = box17503_12_gram1793_run8 := by decide +kernel

private def box17503_12_gram1793_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1793_run8.bind (run row17503Orientation.signs 8 0x43104098906292856072405182a0729692859543))).map Grid.toRows)
private def box17503_12_gram1793_run16 : Option (Grid 11) := box17503_12_gram1793_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1793_run16_eq : (box17503_12_gram1793_run8.bind (run row17503Orientation.signs 8 0x43104098906292856072405182a0729692859543)) = box17503_12_gram1793_run16 := by decide +kernel

private def box17503_12_gram1793_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1793_run16.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_12_gram1793_run24 : Option (Grid 11) := box17503_12_gram1793_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1793_run24_eq : (box17503_12_gram1793_run16.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_12_gram1793_run24 := by decide +kernel

private theorem box17503_12_gram1793_run : box17503_12_gram1791_right.bind (run row17503Orientation.signs 26 0x43104098906292856072405182a072969285954354a1a25182a0215097a853a851a870a850a84398a28587a384a1a381a081a941) = box17503_12_gram1793_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x43104098906292856072405182a072969285954354a1a25182a0215097a853a851a870a850a84398a28587a384a1a381a081a941 box17503_12_gram1793_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x43104098906292856072405182a072969285954354a1a25182a0215097a853a851a870a8 box17503_12_gram1793_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x43104098906292856072405182a0729692859543 box17503_12_gram1793_run16_eq (box17503_12_gram1793_run24_eq)))

def box17503_12_gram1793 : Tree 11 := .close 26 0x43104098906292856072405182a072969285954354a1a25182a0215097a853a851a870a850a84398a28587a384a1a381a081a941
private theorem box17503_12_gram1793_checked : box17503_12_gram1793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1791_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1793_run (by decide +kernel)

def box17503_12_gram1791 : Tree 11 := .split 22 0x9183a251213093a8325454a14251a941213051a432549183425154a1438153a851a851a4918484a1a381a081 8 10 (-19612408882595) box17503_12_gram1792 box17503_12_gram1793
private theorem box17503_12_gram1791_checked : box17503_12_gram1791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1787_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1791_run box17503_12_gram1791_left_eq box17503_12_gram1791_right_eq box17503_12_gram1792_checked box17503_12_gram1793_checked

def box17503_12_gram1787 : Tree 11 := .split 5 0x9081918484a193818031 1 10 (143883837093418) box17503_12_gram1788 box17503_12_gram1791
private theorem box17503_12_gram1787_checked : box17503_12_gram1787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1783_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1787_run box17503_12_gram1787_left_eq box17503_12_gram1787_right_eq box17503_12_gram1788_checked box17503_12_gram1791_checked

def box17503_12_gram1783 : Tree 11 := .split 1 0xa041 1 8 (163608991697155) box17503_12_gram1784 box17503_12_gram1787
private theorem box17503_12_gram1783_checked : box17503_12_gram1783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1777_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1783_run box17503_12_gram1783_left_eq box17503_12_gram1783_right_eq box17503_12_gram1784_checked box17503_12_gram1787_checked

def box17503_12_gram1777 : Tree 11 := .split 1 0xa285 1 10 (137670265682877) box17503_12_gram1778 box17503_12_gram1783
private theorem box17503_12_gram1777_checked : box17503_12_gram1777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1776_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1777_run box17503_12_gram1777_left_eq box17503_12_gram1777_right_eq box17503_12_gram1778_checked box17503_12_gram1783_checked

private def box17503_12_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1776_right.bind (run row17503Orientation.signs 2 0x4381a285))).map Grid.toRows)
private def box17503_12_gram1794_run0 : Option (Grid 11) := box17503_12_gram1794_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1794_run0_eq : (box17503_12_gram1776_right.bind (run row17503Orientation.signs 2 0x4381a285)) = box17503_12_gram1794_run0 := by decide +kernel

private theorem box17503_12_gram1794_run : box17503_12_gram1776_right.bind (run row17503Orientation.signs 2 0x4381a285) = box17503_12_gram1794_run0 :=
  box17503_12_gram1794_run0_eq

private def box17503_12_gram1794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1794_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1794_left : Option (Grid 11) := box17503_12_gram1794_leftRows.map Grid.ofRows
private theorem box17503_12_gram1794_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1794_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1794_left := by decide +kernel

private def box17503_12_gram1794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1794_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1794_right : Option (Grid 11) := box17503_12_gram1794_rightRows.map Grid.ofRows
private theorem box17503_12_gram1794_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1794_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1794_right := by decide +kernel

private def box17503_12_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1794_left.bind (run row17503Orientation.signs 8 0x657175a887a1938187a575a151a884a1))).map Grid.toRows)
private def box17503_12_gram1795_run0 : Option (Grid 11) := box17503_12_gram1795_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1795_run0_eq : (box17503_12_gram1794_left.bind (run row17503Orientation.signs 8 0x657175a887a1938187a575a151a884a1)) = box17503_12_gram1795_run0 := by decide +kernel

private theorem box17503_12_gram1795_run : box17503_12_gram1794_left.bind (run row17503Orientation.signs 8 0x657175a887a1938187a575a151a884a1) = box17503_12_gram1795_run0 :=
  box17503_12_gram1795_run0_eq

private def box17503_12_gram1795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1795_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1795_left : Option (Grid 11) := box17503_12_gram1795_leftRows.map Grid.ofRows
private theorem box17503_12_gram1795_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1795_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1795_left := by decide +kernel

private def box17503_12_gram1795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1795_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1795_right : Option (Grid 11) := box17503_12_gram1795_rightRows.map Grid.ofRows
private theorem box17503_12_gram1795_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1795_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1795_right := by decide +kernel

private def box17503_12_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1795_left.bind (run row17503Orientation.signs 8 0x409890766054978190814081657184a054a071a851a850a8a0879184708387a1a08140818031))).map Grid.toRows)
private def box17503_12_gram1796_run0 : Option (Grid 11) := box17503_12_gram1796_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1796_run0_eq : (box17503_12_gram1795_left.bind (run row17503Orientation.signs 8 0x409890766054978190814081657184a054a071a851a850a8a0879184708387a1a08140818031)) = box17503_12_gram1796_run0 := by decide +kernel

private def box17503_12_gram1796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1796_run0.bind (run row17503Orientation.signs 8 0x409890766054978190814081657184a054a071a851a8))).map Grid.toRows)
private def box17503_12_gram1796_run8 : Option (Grid 11) := box17503_12_gram1796_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1796_run8_eq : (box17503_12_gram1796_run0.bind (run row17503Orientation.signs 8 0x409890766054978190814081657184a054a071a851a8)) = box17503_12_gram1796_run8 := by decide +kernel

private def box17503_12_gram1796_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1796_run8.bind (run row17503Orientation.signs 3 0x409890766054))).map Grid.toRows)
private def box17503_12_gram1796_run16 : Option (Grid 11) := box17503_12_gram1796_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1796_run16_eq : (box17503_12_gram1796_run8.bind (run row17503Orientation.signs 3 0x409890766054)) = box17503_12_gram1796_run16 := by decide +kernel

private theorem box17503_12_gram1796_run : box17503_12_gram1795_left.bind (run row17503Orientation.signs 19 0x409890766054978190814081657184a054a071a851a850a8a0879184708387a1a08140818031) = box17503_12_gram1796_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x409890766054978190814081657184a054a071a851a850a8a0879184708387a1a08140818031 box17503_12_gram1796_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x409890766054978190814081657184a054a071a851a8 box17503_12_gram1796_run8_eq (box17503_12_gram1796_run16_eq))

def box17503_12_gram1796 : Tree 11 := .close 19 0x409890766054978190814081657184a054a071a851a850a8a0879184708387a1a08140818031
private theorem box17503_12_gram1796_checked : box17503_12_gram1796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1795_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1796_run (by decide +kernel)

private def box17503_12_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1795_right.bind (run row17503Orientation.signs 8 0x4310439840989062923184a021a0213093a860a832a58694918393819081a251a941403184a0645054a853a850a84398a0879184918384a1a3814381a08140818031))).map Grid.toRows)
private def box17503_12_gram1797_run0 : Option (Grid 11) := box17503_12_gram1797_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1797_run0_eq : (box17503_12_gram1795_right.bind (run row17503Orientation.signs 8 0x4310439840989062923184a021a0213093a860a832a58694918393819081a251a941403184a0645054a853a850a84398a0879184918384a1a3814381a08140818031)) = box17503_12_gram1797_run0 := by decide +kernel

private def box17503_12_gram1797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1797_run0.bind (run row17503Orientation.signs 8 0x4310439840989062923184a021a0213093a860a832a58694918393819081a251a941403184a0645054a853a850a84398a087))).map Grid.toRows)
private def box17503_12_gram1797_run8 : Option (Grid 11) := box17503_12_gram1797_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1797_run8_eq : (box17503_12_gram1797_run0.bind (run row17503Orientation.signs 8 0x4310439840989062923184a021a0213093a860a832a58694918393819081a251a941403184a0645054a853a850a84398a087)) = box17503_12_gram1797_run8 := by decide +kernel

private def box17503_12_gram1797_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1797_run8.bind (run row17503Orientation.signs 8 0x4310439840989062923184a021a0213093a860a832a58694918393819081a251a941))).map Grid.toRows)
private def box17503_12_gram1797_run16 : Option (Grid 11) := box17503_12_gram1797_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1797_run16_eq : (box17503_12_gram1797_run8.bind (run row17503Orientation.signs 8 0x4310439840989062923184a021a0213093a860a832a58694918393819081a251a941)) = box17503_12_gram1797_run16 := by decide +kernel

private def box17503_12_gram1797_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1797_run16.bind (run row17503Orientation.signs 8 0x4310439840989062923184a021a0213093a8))).map Grid.toRows)
private def box17503_12_gram1797_run24 : Option (Grid 11) := box17503_12_gram1797_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1797_run24_eq : (box17503_12_gram1797_run16.bind (run row17503Orientation.signs 8 0x4310439840989062923184a021a0213093a8)) = box17503_12_gram1797_run24 := by decide +kernel

private def box17503_12_gram1797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1797_run24.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_12_gram1797_run32 : Option (Grid 11) := box17503_12_gram1797_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1797_run32_eq : (box17503_12_gram1797_run24.bind (run row17503Orientation.signs 1 0x4310)) = box17503_12_gram1797_run32 := by decide +kernel

private theorem box17503_12_gram1797_run : box17503_12_gram1795_right.bind (run row17503Orientation.signs 33 0x4310439840989062923184a021a0213093a860a832a58694918393819081a251a941403184a0645054a853a850a84398a0879184918384a1a3814381a08140818031) = box17503_12_gram1797_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x4310439840989062923184a021a0213093a860a832a58694918393819081a251a941403184a0645054a853a850a84398a0879184918384a1a3814381a08140818031 box17503_12_gram1797_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x4310439840989062923184a021a0213093a860a832a58694918393819081a251a941403184a0645054a853a850a84398a087 box17503_12_gram1797_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x4310439840989062923184a021a0213093a860a832a58694918393819081a251a941 box17503_12_gram1797_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x4310439840989062923184a021a0213093a8 box17503_12_gram1797_run24_eq (box17503_12_gram1797_run32_eq))))

def box17503_12_gram1797 : Tree 11 := .close 33 0x4310439840989062923184a021a0213093a860a832a58694918393819081a251a941403184a0645054a853a850a84398a0879184918384a1a3814381a08140818031
private theorem box17503_12_gram1797_checked : box17503_12_gram1797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1795_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1797_run (by decide +kernel)

def box17503_12_gram1795 : Tree 11 := .split 8 0x657175a887a1938187a575a151a884a1 1 8 (163608991697155) box17503_12_gram1796 box17503_12_gram1797
private theorem box17503_12_gram1795_checked : box17503_12_gram1795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1794_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1795_run box17503_12_gram1795_left_eq box17503_12_gram1795_right_eq box17503_12_gram1796_checked box17503_12_gram1797_checked

private def box17503_12_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1794_right.bind (run row17503Orientation.signs 8 0x3254425175a854a1938153a851a851a487a384a1a381a041))).map Grid.toRows)
private def box17503_12_gram1798_run0 : Option (Grid 11) := box17503_12_gram1798_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1798_run0_eq : (box17503_12_gram1794_right.bind (run row17503Orientation.signs 8 0x3254425175a854a1938153a851a851a487a384a1a381a041)) = box17503_12_gram1798_run0 := by decide +kernel

private def box17503_12_gram1798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1798_run0.bind (run row17503Orientation.signs 4 0x3254425175a854a1))).map Grid.toRows)
private def box17503_12_gram1798_run8 : Option (Grid 11) := box17503_12_gram1798_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1798_run8_eq : (box17503_12_gram1798_run0.bind (run row17503Orientation.signs 4 0x3254425175a854a1)) = box17503_12_gram1798_run8 := by decide +kernel

private theorem box17503_12_gram1798_run : box17503_12_gram1794_right.bind (run row17503Orientation.signs 12 0x3254425175a854a1938153a851a851a487a384a1a381a041) = box17503_12_gram1798_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x3254425175a854a1938153a851a851a487a384a1a381a041 box17503_12_gram1798_run0_eq (box17503_12_gram1798_run8_eq)

private def box17503_12_gram1798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1798_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1798_left : Option (Grid 11) := box17503_12_gram1798_leftRows.map Grid.ofRows
private theorem box17503_12_gram1798_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1798_run8 0 0 1 8 (163608991697155) false = box17503_12_gram1798_left := by decide +kernel

private def box17503_12_gram1798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1798_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1798_right : Option (Grid 11) := box17503_12_gram1798_rightRows.map Grid.ofRows
private theorem box17503_12_gram1798_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1798_run8 0 0 1 8 (163608991697155) true = box17503_12_gram1798_right := by decide +kernel

private def box17503_12_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1798_left.bind (run row17503Orientation.signs 8 0x80949062605192319031403184a021306120321060a861988694918493814381408184a021a06450213050a89184a081408165718031))).map Grid.toRows)
private def box17503_12_gram1799_run0 : Option (Grid 11) := box17503_12_gram1799_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1799_run0_eq : (box17503_12_gram1798_left.bind (run row17503Orientation.signs 8 0x80949062605192319031403184a021306120321060a861988694918493814381408184a021a06450213050a89184a081408165718031)) = box17503_12_gram1799_run0 := by decide +kernel

private def box17503_12_gram1799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1799_run0.bind (run row17503Orientation.signs 8 0x80949062605192319031403184a021306120321060a861988694918493814381408184a021a0))).map Grid.toRows)
private def box17503_12_gram1799_run8 : Option (Grid 11) := box17503_12_gram1799_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1799_run8_eq : (box17503_12_gram1799_run0.bind (run row17503Orientation.signs 8 0x80949062605192319031403184a021306120321060a861988694918493814381408184a021a0)) = box17503_12_gram1799_run8 := by decide +kernel

private def box17503_12_gram1799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1799_run8.bind (run row17503Orientation.signs 8 0x80949062605192319031403184a021306120321060a8))).map Grid.toRows)
private def box17503_12_gram1799_run16 : Option (Grid 11) := box17503_12_gram1799_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1799_run16_eq : (box17503_12_gram1799_run8.bind (run row17503Orientation.signs 8 0x80949062605192319031403184a021306120321060a8)) = box17503_12_gram1799_run16 := by decide +kernel

private def box17503_12_gram1799_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1799_run16.bind (run row17503Orientation.signs 3 0x809490626051))).map Grid.toRows)
private def box17503_12_gram1799_run24 : Option (Grid 11) := box17503_12_gram1799_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1799_run24_eq : (box17503_12_gram1799_run16.bind (run row17503Orientation.signs 3 0x809490626051)) = box17503_12_gram1799_run24 := by decide +kernel

private theorem box17503_12_gram1799_run : box17503_12_gram1798_left.bind (run row17503Orientation.signs 27 0x80949062605192319031403184a021306120321060a861988694918493814381408184a021a06450213050a89184a081408165718031) = box17503_12_gram1799_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x80949062605192319031403184a021306120321060a861988694918493814381408184a021a06450213050a89184a081408165718031 box17503_12_gram1799_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x80949062605192319031403184a021306120321060a861988694918493814381408184a021a0 box17503_12_gram1799_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x80949062605192319031403184a021306120321060a8 box17503_12_gram1799_run16_eq (box17503_12_gram1799_run24_eq)))

def box17503_12_gram1799 : Tree 11 := .close 27 0x80949062605192319031403184a021306120321060a861988694918493814381408184a021a06450213050a89184a081408165718031
private theorem box17503_12_gram1799_checked : box17503_12_gram1799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1798_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1799_run (by decide +kernel)

private def box17503_12_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1798_right.bind (run row17503Orientation.signs 8 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254605487a154a1408165714251a94190312130612075a853a851a850a89184325487a3918384a1a3814381a08180312130))).map Grid.toRows)
private def box17503_12_gram1800_run0 : Option (Grid 11) := box17503_12_gram1800_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1800_run0_eq : (box17503_12_gram1798_right.bind (run row17503Orientation.signs 8 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254605487a154a1408165714251a94190312130612075a853a851a850a89184325487a3918384a1a3814381a08180312130)) = box17503_12_gram1800_run0 := by decide +kernel

private def box17503_12_gram1800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1800_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254605487a154a1408165714251a94190312130612075a853a851a850a891843254))).map Grid.toRows)
private def box17503_12_gram1800_run8 : Option (Grid 11) := box17503_12_gram1800_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1800_run8_eq : (box17503_12_gram1800_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254605487a154a1408165714251a94190312130612075a853a851a850a891843254)) = box17503_12_gram1800_run8 := by decide +kernel

private def box17503_12_gram1800_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1800_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254605487a154a1408165714251a9419031))).map Grid.toRows)
private def box17503_12_gram1800_run16 : Option (Grid 11) := box17503_12_gram1800_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1800_run16_eq : (box17503_12_gram1800_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254605487a154a1408165714251a9419031)) = box17503_12_gram1800_run16 := by decide +kernel

private def box17503_12_gram1800_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1800_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254))).map Grid.toRows)
private def box17503_12_gram1800_run24 : Option (Grid 11) := box17503_12_gram1800_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1800_run24_eq : (box17503_12_gram1800_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254)) = box17503_12_gram1800_run24 := by decide +kernel

private def box17503_12_gram1800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1800_run24.bind (run row17503Orientation.signs 8 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051))).map Grid.toRows)
private def box17503_12_gram1800_run32 : Option (Grid 11) := box17503_12_gram1800_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1800_run32_eq : (box17503_12_gram1800_run24.bind (run row17503Orientation.signs 8 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051)) = box17503_12_gram1800_run32 := by decide +kernel

private def box17503_12_gram1800_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1800_run32.bind (run row17503Orientation.signs 8 0x931093a890a891a4a09490629231a980a94032402130))).map Grid.toRows)
private def box17503_12_gram1800_run40 : Option (Grid 11) := box17503_12_gram1800_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1800_run40_eq : (box17503_12_gram1800_run32.bind (run row17503Orientation.signs 8 0x931093a890a891a4a09490629231a980a94032402130)) = box17503_12_gram1800_run40 := by decide +kernel

private def box17503_12_gram1800_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1800_run40.bind (run row17503Orientation.signs 3 0x931093a890a8))).map Grid.toRows)
private def box17503_12_gram1800_run48 : Option (Grid 11) := box17503_12_gram1800_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1800_run48_eq : (box17503_12_gram1800_run40.bind (run row17503Orientation.signs 3 0x931093a890a8)) = box17503_12_gram1800_run48 := by decide +kernel

private theorem box17503_12_gram1800_run : box17503_12_gram1798_right.bind (run row17503Orientation.signs 51 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254605487a154a1408165714251a94190312130612075a853a851a850a89184325487a3918384a1a3814381a08180312130) = box17503_12_gram1800_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254605487a154a1408165714251a94190312130612075a853a851a850a89184325487a3918384a1a3814381a08180312130 box17503_12_gram1800_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254605487a154a1408165714251a94190312130612075a853a851a850a891843254 box17503_12_gram1800_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254605487a154a1408165714251a9419031 box17503_12_gram1800_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254 box17503_12_gram1800_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051 box17503_12_gram1800_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x931093a890a891a4a09490629231a980a94032402130 box17503_12_gram1800_run40_eq (box17503_12_gram1800_run48_eq))))))

def box17503_12_gram1800 : Tree 11 := .close 51 0x931093a890a891a4a09490629231a980a9403240213042963254605491839062657142514051923164502130612075a893a890a83254605487a154a1408165714251a94190312130612075a853a851a850a89184325487a3918384a1a3814381a08180312130
private theorem box17503_12_gram1800_checked : box17503_12_gram1800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1798_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1800_run (by decide +kernel)

def box17503_12_gram1798 : Tree 11 := .split 12 0x3254425175a854a1938153a851a851a487a384a1a381a041 1 8 (163608991697155) box17503_12_gram1799 box17503_12_gram1800
private theorem box17503_12_gram1798_checked : box17503_12_gram1798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1794_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1798_run box17503_12_gram1798_left_eq box17503_12_gram1798_right_eq box17503_12_gram1799_checked box17503_12_gram1800_checked

def box17503_12_gram1794 : Tree 11 := .split 2 0x4381a285 1 10 (137670265682877) box17503_12_gram1795 box17503_12_gram1798
private theorem box17503_12_gram1794_checked : box17503_12_gram1794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1776_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1794_run box17503_12_gram1794_left_eq box17503_12_gram1794_right_eq box17503_12_gram1795_checked box17503_12_gram1798_checked

def box17503_12_gram1776 : Tree 11 := .split 0 0x0 8 10 (-13398837472053) box17503_12_gram1777 box17503_12_gram1794
theorem box17503_12_gram1776_checked : box17503_12_gram1776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1775_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1776_run box17503_12_gram1776_left_eq box17503_12_gram1776_right_eq box17503_12_gram1777_checked box17503_12_gram1794_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
