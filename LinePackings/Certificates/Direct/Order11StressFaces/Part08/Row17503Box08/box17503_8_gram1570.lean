module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1502_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_8_gram1570_run0 : Option (Grid 11) := box17503_8_gram1570_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1570_run0_eq : (box17503_8_gram1502_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_8_gram1570_run0 := by decide +kernel

private theorem box17503_8_gram1570_run : box17503_8_gram1502_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_8_gram1570_run0 :=
  box17503_8_gram1570_run0_eq

private def box17503_8_gram1570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1570_run0 0 0 8 10 (-21366643384857) false).map Grid.toRows)
private def box17503_8_gram1570_left : Option (Grid 11) := box17503_8_gram1570_leftRows.map Grid.ofRows
private theorem box17503_8_gram1570_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1570_run0 0 0 8 10 (-21366643384857) false = box17503_8_gram1570_left := by decide +kernel

private def box17503_8_gram1570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1570_run0 0 0 8 10 (-21366643384857) true).map Grid.toRows)
private def box17503_8_gram1570_right : Option (Grid 11) := box17503_8_gram1570_rightRows.map Grid.ofRows
private theorem box17503_8_gram1570_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1570_run0 0 0 8 10 (-21366643384857) true = box17503_8_gram1570_right := by decide +kernel

private theorem box17503_8_gram1571_run : box17503_8_gram1570_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1570_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1570_left

private def box17503_8_gram1571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1570_left 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram1571_left : Option (Grid 11) := box17503_8_gram1571_leftRows.map Grid.ofRows
private theorem box17503_8_gram1571_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1570_left 0 0 1 8 (173611780115567) false = box17503_8_gram1571_left := by decide +kernel

private def box17503_8_gram1571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1570_left 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram1571_right : Option (Grid 11) := box17503_8_gram1571_rightRows.map Grid.ofRows
private theorem box17503_8_gram1571_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1570_left 0 0 1 8 (173611780115567) true = box17503_8_gram1571_right := by decide +kernel

private def box17503_8_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1571_left.bind (run row17503Orientation.signs 2 0x51a48031))).map Grid.toRows)
private def box17503_8_gram1572_run0 : Option (Grid 11) := box17503_8_gram1572_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1572_run0_eq : (box17503_8_gram1571_left.bind (run row17503Orientation.signs 2 0x51a48031)) = box17503_8_gram1572_run0 := by decide +kernel

private theorem box17503_8_gram1572_run : box17503_8_gram1571_left.bind (run row17503Orientation.signs 2 0x51a48031) = box17503_8_gram1572_run0 :=
  box17503_8_gram1572_run0_eq

private def box17503_8_gram1572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1572_run0 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram1572_left : Option (Grid 11) := box17503_8_gram1572_leftRows.map Grid.ofRows
private theorem box17503_8_gram1572_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1572_run0 0 0 1 10 (185463671228634) false = box17503_8_gram1572_left := by decide +kernel

private def box17503_8_gram1572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1572_run0 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram1572_right : Option (Grid 11) := box17503_8_gram1572_rightRows.map Grid.ofRows
private theorem box17503_8_gram1572_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1572_run0 0 0 1 10 (185463671228634) true = box17503_8_gram1572_right := by decide +kernel

private def box17503_8_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1572_left.bind (run row17503Orientation.signs 8 0x91a484a554a1a94151a891a451a4918354a19381a371a031))).map Grid.toRows)
private def box17503_8_gram1573_run0 : Option (Grid 11) := box17503_8_gram1573_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1573_run0_eq : (box17503_8_gram1572_left.bind (run row17503Orientation.signs 8 0x91a484a554a1a94151a891a451a4918354a19381a371a031)) = box17503_8_gram1573_run0 := by decide +kernel

private def box17503_8_gram1573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1573_run0.bind (run row17503Orientation.signs 4 0x91a484a554a1a941))).map Grid.toRows)
private def box17503_8_gram1573_run8 : Option (Grid 11) := box17503_8_gram1573_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1573_run8_eq : (box17503_8_gram1573_run0.bind (run row17503Orientation.signs 4 0x91a484a554a1a941)) = box17503_8_gram1573_run8 := by decide +kernel

private theorem box17503_8_gram1573_run : box17503_8_gram1572_left.bind (run row17503Orientation.signs 12 0x91a484a554a1a94151a891a451a4918354a19381a371a031) = box17503_8_gram1573_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a484a554a1a94151a891a451a4918354a19381a371a031 box17503_8_gram1573_run0_eq (box17503_8_gram1573_run8_eq)

private def box17503_8_gram1573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1573_run8 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1573_left : Option (Grid 11) := box17503_8_gram1573_leftRows.map Grid.ofRows
private theorem box17503_8_gram1573_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1573_run8 0 0 8 10 (-33989491680532) false = box17503_8_gram1573_left := by decide +kernel

private def box17503_8_gram1573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1573_run8 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1573_right : Option (Grid 11) := box17503_8_gram1573_rightRows.map Grid.ofRows
private theorem box17503_8_gram1573_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1573_run8 0 0 8 10 (-33989491680532) true = box17503_8_gram1573_right := by decide +kernel

private def box17503_8_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1573_left.bind (run row17503Orientation.signs 8 0x93a853a884a551a4a94354a1a251903193a851a4a94354a1a37193a851a4718354a151a44381a94191a851a887a387a184a1))).map Grid.toRows)
private def box17503_8_gram1574_run0 : Option (Grid 11) := box17503_8_gram1574_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1574_run0_eq : (box17503_8_gram1573_left.bind (run row17503Orientation.signs 8 0x93a853a884a551a4a94354a1a251903193a851a4a94354a1a37193a851a4718354a151a44381a94191a851a887a387a184a1)) = box17503_8_gram1574_run0 := by decide +kernel

private def box17503_8_gram1574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1574_run0.bind (run row17503Orientation.signs 8 0x93a853a884a551a4a94354a1a251903193a851a4a94354a1a37193a851a4718354a1))).map Grid.toRows)
private def box17503_8_gram1574_run8 : Option (Grid 11) := box17503_8_gram1574_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1574_run8_eq : (box17503_8_gram1574_run0.bind (run row17503Orientation.signs 8 0x93a853a884a551a4a94354a1a251903193a851a4a94354a1a37193a851a4718354a1)) = box17503_8_gram1574_run8 := by decide +kernel

private def box17503_8_gram1574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1574_run8.bind (run row17503Orientation.signs 8 0x93a853a884a551a4a94354a1a251903193a8))).map Grid.toRows)
private def box17503_8_gram1574_run16 : Option (Grid 11) := box17503_8_gram1574_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1574_run16_eq : (box17503_8_gram1574_run8.bind (run row17503Orientation.signs 8 0x93a853a884a551a4a94354a1a251903193a8)) = box17503_8_gram1574_run16 := by decide +kernel

private def box17503_8_gram1574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1574_run16.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_8_gram1574_run24 : Option (Grid 11) := box17503_8_gram1574_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1574_run24_eq : (box17503_8_gram1574_run16.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_8_gram1574_run24 := by decide +kernel

private theorem box17503_8_gram1574_run : box17503_8_gram1573_left.bind (run row17503Orientation.signs 25 0x93a853a884a551a4a94354a1a251903193a851a4a94354a1a37193a851a4718354a151a44381a94191a851a887a387a184a1) = box17503_8_gram1574_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93a853a884a551a4a94354a1a251903193a851a4a94354a1a37193a851a4718354a151a44381a94191a851a887a387a184a1 box17503_8_gram1574_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93a853a884a551a4a94354a1a251903193a851a4a94354a1a37193a851a4718354a1 box17503_8_gram1574_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93a853a884a551a4a94354a1a251903193a8 box17503_8_gram1574_run16_eq (box17503_8_gram1574_run24_eq)))

private def box17503_8_gram1574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1574_run24 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1574_left : Option (Grid 11) := box17503_8_gram1574_leftRows.map Grid.ofRows
private theorem box17503_8_gram1574_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1574_run24 0 0 1 8 (161374410411196) false = box17503_8_gram1574_left := by decide +kernel

private def box17503_8_gram1574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1574_run24 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1574_right : Option (Grid 11) := box17503_8_gram1574_rightRows.map Grid.ofRows
private theorem box17503_8_gram1574_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1574_run24 0 0 1 8 (161374410411196) true = box17503_8_gram1574_right := by decide +kernel

private def box17503_8_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1574_left.bind (run row17503Orientation.signs 8 0x84208410421082a9219840988295a28592859052425182a095a8a2859285a293a943438182a095a893a850a891a4a943954384a150a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1575_run0 : Option (Grid 11) := box17503_8_gram1575_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1575_run0_eq : (box17503_8_gram1574_left.bind (run row17503Orientation.signs 8 0x84208410421082a9219840988295a28592859052425182a095a8a2859285a293a943438182a095a893a850a891a4a943954384a150a140a1a3814381a0818031)) = box17503_8_gram1575_run0 := by decide +kernel

private def box17503_8_gram1575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1575_run0.bind (run row17503Orientation.signs 8 0x84208410421082a9219840988295a28592859052425182a095a8a2859285a293a943438182a095a893a850a891a4a943))).map Grid.toRows)
private def box17503_8_gram1575_run8 : Option (Grid 11) := box17503_8_gram1575_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1575_run8_eq : (box17503_8_gram1575_run0.bind (run row17503Orientation.signs 8 0x84208410421082a9219840988295a28592859052425182a095a8a2859285a293a943438182a095a893a850a891a4a943)) = box17503_8_gram1575_run8 := by decide +kernel

private def box17503_8_gram1575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1575_run8.bind (run row17503Orientation.signs 8 0x84208410421082a9219840988295a28592859052425182a095a8a2859285a293))).map Grid.toRows)
private def box17503_8_gram1575_run16 : Option (Grid 11) := box17503_8_gram1575_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1575_run16_eq : (box17503_8_gram1575_run8.bind (run row17503Orientation.signs 8 0x84208410421082a9219840988295a28592859052425182a095a8a2859285a293)) = box17503_8_gram1575_run16 := by decide +kernel

private def box17503_8_gram1575_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1575_run16.bind (run row17503Orientation.signs 8 0x84208410421082a9219840988295a285))).map Grid.toRows)
private def box17503_8_gram1575_run24 : Option (Grid 11) := box17503_8_gram1575_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1575_run24_eq : (box17503_8_gram1575_run16.bind (run row17503Orientation.signs 8 0x84208410421082a9219840988295a285)) = box17503_8_gram1575_run24 := by decide +kernel

private theorem box17503_8_gram1575_run : box17503_8_gram1574_left.bind (run row17503Orientation.signs 32 0x84208410421082a9219840988295a28592859052425182a095a8a2859285a293a943438182a095a893a850a891a4a943954384a150a140a1a3814381a0818031) = box17503_8_gram1575_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x84208410421082a9219840988295a28592859052425182a095a8a2859285a293a943438182a095a893a850a891a4a943954384a150a140a1a3814381a0818031 box17503_8_gram1575_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x84208410421082a9219840988295a28592859052425182a095a8a2859285a293a943438182a095a893a850a891a4a943 box17503_8_gram1575_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x84208410421082a9219840988295a28592859052425182a095a8a2859285a293 box17503_8_gram1575_run16_eq (box17503_8_gram1575_run24_eq)))

def box17503_8_gram1575 : Tree 11 := .close 32 0x84208410421082a9219840988295a28592859052425182a095a8a2859285a293a943438182a095a893a850a891a4a943954384a150a140a1a3814381a0818031
private theorem box17503_8_gram1575_checked : box17503_8_gram1575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1574_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1575_run (by decide +kernel)

private def box17503_8_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1574_right.bind (run row17503Orientation.signs 8 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a143819271a2517251215097a895a875a893a851a850a891a487a395a37183a94387a184a150a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1576_run0 : Option (Grid 11) := box17503_8_gram1576_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1576_run0_eq : (box17503_8_gram1574_right.bind (run row17503Orientation.signs 8 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a143819271a2517251215097a895a875a893a851a850a891a487a395a37183a94387a184a150a140a1a3814381a0818031)) = box17503_8_gram1576_run0 := by decide +kernel

private def box17503_8_gram1576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1576_run0.bind (run row17503Orientation.signs 8 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a143819271a2517251215097a895a875a893a851a850a891a487a395a37183a943))).map Grid.toRows)
private def box17503_8_gram1576_run8 : Option (Grid 11) := box17503_8_gram1576_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1576_run8_eq : (box17503_8_gram1576_run0.bind (run row17503Orientation.signs 8 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a143819271a2517251215097a895a875a893a851a850a891a487a395a37183a943)) = box17503_8_gram1576_run8 := by decide +kernel

private def box17503_8_gram1576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1576_run8.bind (run row17503Orientation.signs 8 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a143819271a2517251215097a895a875a8))).map Grid.toRows)
private def box17503_8_gram1576_run16 : Option (Grid 11) := box17503_8_gram1576_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1576_run16_eq : (box17503_8_gram1576_run8.bind (run row17503Orientation.signs 8 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a143819271a2517251215097a895a875a8)) = box17503_8_gram1576_run16 := by decide +kernel

private def box17503_8_gram1576_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1576_run16.bind (run row17503Orientation.signs 8 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a1))).map Grid.toRows)
private def box17503_8_gram1576_run24 : Option (Grid 11) := box17503_8_gram1576_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1576_run24_eq : (box17503_8_gram1576_run16.bind (run row17503Orientation.signs 8 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a1)) = box17503_8_gram1576_run24 := by decide +kernel

private def box17503_8_gram1576_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1576_run24.bind (run row17503Orientation.signs 8 0x429392434381425184902130321032a9))).map Grid.toRows)
private def box17503_8_gram1576_run32 : Option (Grid 11) := box17503_8_gram1576_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1576_run32_eq : (box17503_8_gram1576_run24.bind (run row17503Orientation.signs 8 0x429392434381425184902130321032a9)) = box17503_8_gram1576_run32 := by decide +kernel

private theorem box17503_8_gram1576_run : box17503_8_gram1574_right.bind (run row17503Orientation.signs 40 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a143819271a2517251215097a895a875a893a851a850a891a487a395a37183a94387a184a150a140a1a3814381a0818031) = box17503_8_gram1576_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a143819271a2517251215097a895a875a893a851a850a891a487a395a37183a94387a184a150a140a1a3814381a0818031 box17503_8_gram1576_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a143819271a2517251215097a895a875a893a851a850a891a487a395a37183a943 box17503_8_gram1576_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a143819271a2517251215097a895a875a8 box17503_8_gram1576_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a1 box17503_8_gram1576_run24_eq (box17503_8_gram1576_run32_eq))))

def box17503_8_gram1576 : Tree 11 := .close 40 0x429392434381425184902130321032a993a884a542a551a4a293a943905254a143819271a2517251215097a895a875a893a851a850a891a487a395a37183a94387a184a150a140a1a3814381a0818031
private theorem box17503_8_gram1576_checked : box17503_8_gram1576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1574_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1576_run (by decide +kernel)

def box17503_8_gram1574 : Tree 11 := .split 25 0x93a853a884a551a4a94354a1a251903193a851a4a94354a1a37193a851a4718354a151a44381a94191a851a887a387a184a1 1 8 (161374410411196) box17503_8_gram1575 box17503_8_gram1576
private theorem box17503_8_gram1574_checked : box17503_8_gram1574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1573_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1574_run box17503_8_gram1574_left_eq box17503_8_gram1574_right_eq box17503_8_gram1575_checked box17503_8_gram1576_checked

private def box17503_8_gram1577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1573_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a251a94191a451a454a1a94191a451a454a1a94191a451a4918351a884a19381a941))).map Grid.toRows)
private def box17503_8_gram1577_run0 : Option (Grid 11) := box17503_8_gram1577_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1577_run0_eq : (box17503_8_gram1573_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a251a94191a451a454a1a94191a451a454a1a94191a451a4918351a884a19381a941)) = box17503_8_gram1577_run0 := by decide +kernel

private def box17503_8_gram1577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1577_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a251a94191a451a454a1a94191a451a454a1))).map Grid.toRows)
private def box17503_8_gram1577_run8 : Option (Grid 11) := box17503_8_gram1577_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1577_run8_eq : (box17503_8_gram1577_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a251a94191a451a454a1a94191a451a454a1)) = box17503_8_gram1577_run8 := by decide +kernel

private def box17503_8_gram1577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1577_run8.bind (run row17503Orientation.signs 5 0x93a8a941918393a8a251))).map Grid.toRows)
private def box17503_8_gram1577_run16 : Option (Grid 11) := box17503_8_gram1577_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1577_run16_eq : (box17503_8_gram1577_run8.bind (run row17503Orientation.signs 5 0x93a8a941918393a8a251)) = box17503_8_gram1577_run16 := by decide +kernel

private theorem box17503_8_gram1577_run : box17503_8_gram1573_right.bind (run row17503Orientation.signs 21 0x93a8a941918393a8a251a94191a451a454a1a94191a451a454a1a94191a451a4918351a884a19381a941) = box17503_8_gram1577_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93a8a941918393a8a251a94191a451a454a1a94191a451a454a1a94191a451a4918351a884a19381a941 box17503_8_gram1577_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93a8a941918393a8a251a94191a451a454a1a94191a451a454a1 box17503_8_gram1577_run8_eq (box17503_8_gram1577_run16_eq))

private def box17503_8_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1577_run16 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1577_left : Option (Grid 11) := box17503_8_gram1577_leftRows.map Grid.ofRows
private theorem box17503_8_gram1577_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1577_run16 0 0 1 8 (161374410411196) false = box17503_8_gram1577_left := by decide +kernel

private def box17503_8_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1577_run16 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1577_right : Option (Grid 11) := box17503_8_gram1577_rightRows.map Grid.ofRows
private theorem box17503_8_gram1577_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1577_run16 0 0 1 8 (161374410411196) true = box17503_8_gram1577_right := by decide +kernel

private def box17503_8_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1577_left.bind (run row17503Orientation.signs 8 0x409880944093905292a8a28582a0a2859285a9439543408182a093a853a850a8a94384a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_8_gram1578_run0 : Option (Grid 11) := box17503_8_gram1578_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1578_run0_eq : (box17503_8_gram1577_left.bind (run row17503Orientation.signs 8 0x409880944093905292a8a28582a0a2859285a9439543408182a093a853a850a8a94384a1a3814381a081508190318031)) = box17503_8_gram1578_run0 := by decide +kernel

private def box17503_8_gram1578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1578_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a8a28582a0a2859285a9439543408182a093a853a850a8))).map Grid.toRows)
private def box17503_8_gram1578_run8 : Option (Grid 11) := box17503_8_gram1578_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1578_run8_eq : (box17503_8_gram1578_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a8a28582a0a2859285a9439543408182a093a853a850a8)) = box17503_8_gram1578_run8 := by decide +kernel

private def box17503_8_gram1578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1578_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a8a28582a0a285))).map Grid.toRows)
private def box17503_8_gram1578_run16 : Option (Grid 11) := box17503_8_gram1578_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1578_run16_eq : (box17503_8_gram1578_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a8a28582a0a285)) = box17503_8_gram1578_run16 := by decide +kernel

private theorem box17503_8_gram1578_run : box17503_8_gram1577_left.bind (run row17503Orientation.signs 24 0x409880944093905292a8a28582a0a2859285a9439543408182a093a853a850a8a94384a1a3814381a081508190318031) = box17503_8_gram1578_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x409880944093905292a8a28582a0a2859285a9439543408182a093a853a850a8a94384a1a3814381a081508190318031 box17503_8_gram1578_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x409880944093905292a8a28582a0a2859285a9439543408182a093a853a850a8 box17503_8_gram1578_run8_eq (box17503_8_gram1578_run16_eq))

def box17503_8_gram1578 : Tree 11 := .close 24 0x409880944093905292a8a28582a0a2859285a9439543408182a093a853a850a8a94384a1a3814381a081508190318031
private theorem box17503_8_gram1578_checked : box17503_8_gram1578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1577_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1578_run (by decide +kernel)

private def box17503_8_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1577_right.bind (run row17503Orientation.signs 8 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a891a451a492a3a293a943954354a140a14381a251503193a853a851a850a8a083a94384a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_8_gram1579_run0 : Option (Grid 11) := box17503_8_gram1579_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1579_run0_eq : (box17503_8_gram1577_right.bind (run row17503Orientation.signs 8 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a891a451a492a3a293a943954354a140a14381a251503193a853a851a850a8a083a94384a1a3814381a081508190318031)) = box17503_8_gram1579_run0 := by decide +kernel

private def box17503_8_gram1579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1579_run0.bind (run row17503Orientation.signs 8 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a891a451a492a3a293a943954354a140a14381a251503193a853a851a850a8a083))).map Grid.toRows)
private def box17503_8_gram1579_run8 : Option (Grid 11) := box17503_8_gram1579_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1579_run8_eq : (box17503_8_gram1579_run0.bind (run row17503Orientation.signs 8 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a891a451a492a3a293a943954354a140a14381a251503193a853a851a850a8a083)) = box17503_8_gram1579_run8 := by decide +kernel

private def box17503_8_gram1579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1579_run8.bind (run row17503Orientation.signs 8 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a891a451a492a3a293a943954354a140a1))).map Grid.toRows)
private def box17503_8_gram1579_run16 : Option (Grid 11) := box17503_8_gram1579_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1579_run16_eq : (box17503_8_gram1579_run8.bind (run row17503Orientation.signs 8 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a891a451a492a3a293a943954354a140a1)) = box17503_8_gram1579_run16 := by decide +kernel

private def box17503_8_gram1579_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1579_run16.bind (run row17503Orientation.signs 8 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a8))).map Grid.toRows)
private def box17503_8_gram1579_run24 : Option (Grid 11) := box17503_8_gram1579_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1579_run24_eq : (box17503_8_gram1579_run16.bind (run row17503Orientation.signs 8 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a8)) = box17503_8_gram1579_run24 := by decide +kernel

private def box17503_8_gram1579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1579_run24.bind (run row17503Orientation.signs 8 0x205442939243509290524381425190318490215091303210429850988295))).map Grid.toRows)
private def box17503_8_gram1579_run32 : Option (Grid 11) := box17503_8_gram1579_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1579_run32_eq : (box17503_8_gram1579_run24.bind (run row17503Orientation.signs 8 0x205442939243509290524381425190318490215091303210429850988295)) = box17503_8_gram1579_run32 := by decide +kernel

private def box17503_8_gram1579_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1579_run32.bind (run row17503Orientation.signs 7 0x2054429392435092905243814251))).map Grid.toRows)
private def box17503_8_gram1579_run40 : Option (Grid 11) := box17503_8_gram1579_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1579_run40_eq : (box17503_8_gram1579_run32.bind (run row17503Orientation.signs 7 0x2054429392435092905243814251)) = box17503_8_gram1579_run40 := by decide +kernel

private theorem box17503_8_gram1579_run : box17503_8_gram1577_right.bind (run row17503Orientation.signs 47 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a891a451a492a3a293a943954354a140a14381a251503193a853a851a850a8a083a94384a1a3814381a081508190318031) = box17503_8_gram1579_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a891a451a492a3a293a943954354a140a14381a251503193a853a851a850a8a083a94384a1a3814381a081508190318031 box17503_8_gram1579_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a891a451a492a3a293a943954354a140a14381a251503193a853a851a850a8a083 box17503_8_gram1579_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a891a451a492a3a293a943954354a140a1 box17503_8_gram1579_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a8 box17503_8_gram1579_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x205442939243509290524381425190318490215091303210429850988295 box17503_8_gram1579_run32_eq (box17503_8_gram1579_run40_eq)))))

def box17503_8_gram1579 : Tree 11 := .close 47 0x2054429392435092905243814251903184902150913032104298509882959285905254a1503182a0215095a893a891a451a492a3a293a943954354a140a14381a251503193a853a851a850a8a083a94384a1a3814381a081508190318031
private theorem box17503_8_gram1579_checked : box17503_8_gram1579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1577_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1579_run (by decide +kernel)

def box17503_8_gram1577 : Tree 11 := .split 21 0x93a8a941918393a8a251a94191a451a454a1a94191a451a454a1a94191a451a4918351a884a19381a941 1 8 (161374410411196) box17503_8_gram1578 box17503_8_gram1579
private theorem box17503_8_gram1577_checked : box17503_8_gram1577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1573_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1577_run box17503_8_gram1577_left_eq box17503_8_gram1577_right_eq box17503_8_gram1578_checked box17503_8_gram1579_checked

def box17503_8_gram1573 : Tree 11 := .split 12 0x91a484a554a1a94151a891a451a4918354a19381a371a031 8 10 (-33989491680532) box17503_8_gram1574 box17503_8_gram1577
private theorem box17503_8_gram1573_checked : box17503_8_gram1573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1572_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1573_run box17503_8_gram1573_left_eq box17503_8_gram1573_right_eq box17503_8_gram1574_checked box17503_8_gram1577_checked

private def box17503_8_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1572_right.bind (run row17503Orientation.signs 8 0x95a3a9435081a37193a891a451a47183a94354a193a853a851a487a354a193814381a371a94184a091a851a891a451a4718387a140a1a041a031))).map Grid.toRows)
private def box17503_8_gram1580_run0 : Option (Grid 11) := box17503_8_gram1580_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1580_run0_eq : (box17503_8_gram1572_right.bind (run row17503Orientation.signs 8 0x95a3a9435081a37193a891a451a47183a94354a193a853a851a487a354a193814381a371a94184a091a851a891a451a4718387a140a1a041a031)) = box17503_8_gram1580_run0 := by decide +kernel

private def box17503_8_gram1580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1580_run0.bind (run row17503Orientation.signs 8 0x95a3a9435081a37193a891a451a47183a94354a193a853a851a487a354a193814381a371a94184a091a8))).map Grid.toRows)
private def box17503_8_gram1580_run8 : Option (Grid 11) := box17503_8_gram1580_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1580_run8_eq : (box17503_8_gram1580_run0.bind (run row17503Orientation.signs 8 0x95a3a9435081a37193a891a451a47183a94354a193a853a851a487a354a193814381a371a94184a091a8)) = box17503_8_gram1580_run8 := by decide +kernel

private def box17503_8_gram1580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1580_run8.bind (run row17503Orientation.signs 8 0x95a3a9435081a37193a891a451a47183a94354a193a853a851a4))).map Grid.toRows)
private def box17503_8_gram1580_run16 : Option (Grid 11) := box17503_8_gram1580_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1580_run16_eq : (box17503_8_gram1580_run8.bind (run row17503Orientation.signs 8 0x95a3a9435081a37193a891a451a47183a94354a193a853a851a4)) = box17503_8_gram1580_run16 := by decide +kernel

private def box17503_8_gram1580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1580_run16.bind (run row17503Orientation.signs 5 0x95a3a9435081a37193a8))).map Grid.toRows)
private def box17503_8_gram1580_run24 : Option (Grid 11) := box17503_8_gram1580_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1580_run24_eq : (box17503_8_gram1580_run16.bind (run row17503Orientation.signs 5 0x95a3a9435081a37193a8)) = box17503_8_gram1580_run24 := by decide +kernel

private theorem box17503_8_gram1580_run : box17503_8_gram1572_right.bind (run row17503Orientation.signs 29 0x95a3a9435081a37193a891a451a47183a94354a193a853a851a487a354a193814381a371a94184a091a851a891a451a4718387a140a1a041a031) = box17503_8_gram1580_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x95a3a9435081a37193a891a451a47183a94354a193a853a851a487a354a193814381a371a94184a091a851a891a451a4718387a140a1a041a031 box17503_8_gram1580_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x95a3a9435081a37193a891a451a47183a94354a193a853a851a487a354a193814381a371a94184a091a8 box17503_8_gram1580_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x95a3a9435081a37193a891a451a47183a94354a193a853a851a4 box17503_8_gram1580_run16_eq (box17503_8_gram1580_run24_eq)))

private def box17503_8_gram1580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1580_run24 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1580_left : Option (Grid 11) := box17503_8_gram1580_leftRows.map Grid.ofRows
private theorem box17503_8_gram1580_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1580_run24 0 0 8 10 (-33989491680532) false = box17503_8_gram1580_left := by decide +kernel

private def box17503_8_gram1580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1580_run24 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1580_right : Option (Grid 11) := box17503_8_gram1580_rightRows.map Grid.ofRows
private theorem box17503_8_gram1580_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1580_run24 0 0 8 10 (-33989491680532) true = box17503_8_gram1580_right := by decide +kernel

private def box17503_8_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1580_left.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a943438182a0849093a884a5a293a943905254a14381a3719271a25172519031215097a895a875a851a850a8718387a184a140a1a081))).map Grid.toRows)
private def box17503_8_gram1581_run0 : Option (Grid 11) := box17503_8_gram1581_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1581_run0_eq : (box17503_8_gram1580_left.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a943438182a0849093a884a5a293a943905254a14381a3719271a25172519031215097a895a875a851a850a8718387a184a140a1a081)) = box17503_8_gram1581_run0 := by decide +kernel

private def box17503_8_gram1581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1581_run0.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a943438182a0849093a884a5a293a943905254a14381a3719271a25172519031215097a895a8))).map Grid.toRows)
private def box17503_8_gram1581_run8 : Option (Grid 11) := box17503_8_gram1581_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1581_run8_eq : (box17503_8_gram1581_run0.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a943438182a0849093a884a5a293a943905254a14381a3719271a25172519031215097a895a8)) = box17503_8_gram1581_run8 := by decide +kernel

private def box17503_8_gram1581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1581_run8.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a943438182a0849093a884a5a293a943905254a14381))).map Grid.toRows)
private def box17503_8_gram1581_run16 : Option (Grid 11) := box17503_8_gram1581_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1581_run16_eq : (box17503_8_gram1581_run8.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a943438182a0849093a884a5a293a943905254a14381)) = box17503_8_gram1581_run16 := by decide +kernel

private def box17503_8_gram1581_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1581_run16.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a943438182a0))).map Grid.toRows)
private def box17503_8_gram1581_run24 : Option (Grid 11) := box17503_8_gram1581_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1581_run24_eq : (box17503_8_gram1581_run16.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a943438182a0)) = box17503_8_gram1581_run24 := by decide +kernel

private def box17503_8_gram1581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1581_run24.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_8_gram1581_run32 : Option (Grid 11) := box17503_8_gram1581_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1581_run32_eq : (box17503_8_gram1581_run24.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_8_gram1581_run32 := by decide +kernel

private theorem box17503_8_gram1581_run : box17503_8_gram1580_left.bind (run row17503Orientation.signs 34 0x321032a993a821a5a28551a4a293a943438182a0849093a884a5a293a943905254a14381a3719271a25172519031215097a895a875a851a850a8718387a184a140a1a081) = box17503_8_gram1581_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x321032a993a821a5a28551a4a293a943438182a0849093a884a5a293a943905254a14381a3719271a25172519031215097a895a875a851a850a8718387a184a140a1a081 box17503_8_gram1581_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a993a821a5a28551a4a293a943438182a0849093a884a5a293a943905254a14381a3719271a25172519031215097a895a8 box17503_8_gram1581_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a993a821a5a28551a4a293a943438182a0849093a884a5a293a943905254a14381 box17503_8_gram1581_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a993a821a5a28551a4a293a943438182a0 box17503_8_gram1581_run24_eq (box17503_8_gram1581_run32_eq))))

def box17503_8_gram1581 : Tree 11 := .close 34 0x321032a993a821a5a28551a4a293a943438182a0849093a884a5a293a943905254a14381a3719271a25172519031215097a895a875a851a850a8718387a184a140a1a081
private theorem box17503_8_gram1581_checked : box17503_8_gram1581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1580_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1581_run (by decide +kernel)

private def box17503_8_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1580_right.bind (run row17503Orientation.signs 8 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a293905254a1a2519031503182a095a893a891a451a495a392a3a293a94354a1a371a25151a4718354a193a853a851a850a887a3))).map Grid.toRows)
private def box17503_8_gram1582_run0 : Option (Grid 11) := box17503_8_gram1582_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1582_run0_eq : (box17503_8_gram1580_right.bind (run row17503Orientation.signs 8 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a293905254a1a2519031503182a095a893a891a451a495a392a3a293a94354a1a371a25151a4718354a193a853a851a850a887a3)) = box17503_8_gram1582_run0 := by decide +kernel

private def box17503_8_gram1582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1582_run0.bind (run row17503Orientation.signs 8 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a293905254a1a2519031503182a095a893a891a451a495a392a3a293a94354a1a371a251))).map Grid.toRows)
private def box17503_8_gram1582_run8 : Option (Grid 11) := box17503_8_gram1582_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1582_run8_eq : (box17503_8_gram1582_run0.bind (run row17503Orientation.signs 8 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a293905254a1a2519031503182a095a893a891a451a495a392a3a293a94354a1a371a251)) = box17503_8_gram1582_run8 := by decide +kernel

private def box17503_8_gram1582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1582_run8.bind (run row17503Orientation.signs 8 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a293905254a1a2519031503182a095a893a891a4))).map Grid.toRows)
private def box17503_8_gram1582_run16 : Option (Grid 11) := box17503_8_gram1582_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1582_run16_eq : (box17503_8_gram1582_run8.bind (run row17503Orientation.signs 8 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a293905254a1a2519031503182a095a893a891a4)) = box17503_8_gram1582_run16 := by decide +kernel

private def box17503_8_gram1582_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1582_run16.bind (run row17503Orientation.signs 8 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a2939052))).map Grid.toRows)
private def box17503_8_gram1582_run24 : Option (Grid 11) := box17503_8_gram1582_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1582_run24_eq : (box17503_8_gram1582_run16.bind (run row17503Orientation.signs 8 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a2939052)) = box17503_8_gram1582_run24 := by decide +kernel

private def box17503_8_gram1582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1582_run24.bind (run row17503Orientation.signs 8 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052))).map Grid.toRows)
private def box17503_8_gram1582_run32 : Option (Grid 11) := box17503_8_gram1582_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1582_run32_eq : (box17503_8_gram1582_run24.bind (run row17503Orientation.signs 8 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052)) = box17503_8_gram1582_run32 := by decide +kernel

private def box17503_8_gram1582_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1582_run32.bind (run row17503Orientation.signs 8 0x809484a34093905240a1a3914381a941849091309520))).map Grid.toRows)
private def box17503_8_gram1582_run40 : Option (Grid 11) := box17503_8_gram1582_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1582_run40_eq : (box17503_8_gram1582_run32.bind (run row17503Orientation.signs 8 0x809484a34093905240a1a3914381a941849091309520)) = box17503_8_gram1582_run40 := by decide +kernel

private def box17503_8_gram1582_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1582_run40.bind (run row17503Orientation.signs 3 0x809484a34093))).map Grid.toRows)
private def box17503_8_gram1582_run48 : Option (Grid 11) := box17503_8_gram1582_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1582_run48_eq : (box17503_8_gram1582_run40.bind (run row17503Orientation.signs 3 0x809484a34093)) = box17503_8_gram1582_run48 := by decide +kernel

private theorem box17503_8_gram1582_run : box17503_8_gram1580_right.bind (run row17503Orientation.signs 51 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a293905254a1a2519031503182a095a893a891a451a495a392a3a293a94354a1a371a25151a4718354a193a853a851a850a887a3) = box17503_8_gram1582_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a293905254a1a2519031503182a095a893a891a451a495a392a3a293a94354a1a371a25151a4718354a193a853a851a850a887a3 box17503_8_gram1582_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a293905254a1a2519031503182a095a893a891a451a495a392a3a293a94354a1a371a251 box17503_8_gram1582_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a293905254a1a2519031503182a095a893a891a4 box17503_8_gram1582_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a2939052 box17503_8_gram1582_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052 box17503_8_gram1582_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x809484a34093905240a1a3914381a941849091309520 box17503_8_gram1582_run40_eq (box17503_8_gram1582_run48_eq))))))

def box17503_8_gram1582 : Tree 11 := .close 51 0x809484a34093905240a1a3914381a94184909130952093a890a850a8a09884a5928591a49052a941503182a09130928551a4a293905254a1a2519031503182a095a893a891a451a495a392a3a293a94354a1a371a25151a4718354a193a853a851a850a887a3
private theorem box17503_8_gram1582_checked : box17503_8_gram1582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1580_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1582_run (by decide +kernel)

def box17503_8_gram1580 : Tree 11 := .split 29 0x95a3a9435081a37193a891a451a47183a94354a193a853a851a487a354a193814381a371a94184a091a851a891a451a4718387a140a1a041a031 8 10 (-33989491680532) box17503_8_gram1581 box17503_8_gram1582
private theorem box17503_8_gram1580_checked : box17503_8_gram1580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1572_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1580_run box17503_8_gram1580_left_eq box17503_8_gram1580_right_eq box17503_8_gram1581_checked box17503_8_gram1582_checked

def box17503_8_gram1572 : Tree 11 := .split 2 0x51a48031 1 10 (185463671228634) box17503_8_gram1573 box17503_8_gram1580
private theorem box17503_8_gram1572_checked : box17503_8_gram1572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1571_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1572_run box17503_8_gram1572_left_eq box17503_8_gram1572_right_eq box17503_8_gram1573_checked box17503_8_gram1580_checked

private def box17503_8_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1571_right.bind (run row17503Orientation.signs 4 0x51a454a151a45198))).map Grid.toRows)
private def box17503_8_gram1583_run0 : Option (Grid 11) := box17503_8_gram1583_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1583_run0_eq : (box17503_8_gram1571_right.bind (run row17503Orientation.signs 4 0x51a454a151a45198)) = box17503_8_gram1583_run0 := by decide +kernel

private theorem box17503_8_gram1583_run : box17503_8_gram1571_right.bind (run row17503Orientation.signs 4 0x51a454a151a45198) = box17503_8_gram1583_run0 :=
  box17503_8_gram1583_run0_eq

private def box17503_8_gram1583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1583_run0 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram1583_left : Option (Grid 11) := box17503_8_gram1583_leftRows.map Grid.ofRows
private theorem box17503_8_gram1583_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1583_run0 0 0 1 10 (185463671228634) false = box17503_8_gram1583_left := by decide +kernel

private def box17503_8_gram1583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1583_run0 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram1583_right : Option (Grid 11) := box17503_8_gram1583_rightRows.map Grid.ofRows
private theorem box17503_8_gram1583_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1583_run0 0 0 1 10 (185463671228634) true = box17503_8_gram1583_right := by decide +kernel

private def box17503_8_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1583_left.bind (run row17503Orientation.signs 6 0x108551a454a151a851a454a1))).map Grid.toRows)
private def box17503_8_gram1584_run0 : Option (Grid 11) := box17503_8_gram1584_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1584_run0_eq : (box17503_8_gram1583_left.bind (run row17503Orientation.signs 6 0x108551a454a151a851a454a1)) = box17503_8_gram1584_run0 := by decide +kernel

private theorem box17503_8_gram1584_run : box17503_8_gram1583_left.bind (run row17503Orientation.signs 6 0x108551a454a151a851a454a1) = box17503_8_gram1584_run0 :=
  box17503_8_gram1584_run0_eq

def box17503_8_gram1584 : Tree 11 := .close 6 0x108551a454a151a851a454a1
private theorem box17503_8_gram1584_checked : box17503_8_gram1584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1583_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1584_run (by decide +kernel)

private def box17503_8_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1583_right.bind (run row17503Orientation.signs 3 0x108551a454a1))).map Grid.toRows)
private def box17503_8_gram1585_run0 : Option (Grid 11) := box17503_8_gram1585_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1585_run0_eq : (box17503_8_gram1583_right.bind (run row17503Orientation.signs 3 0x108551a454a1)) = box17503_8_gram1585_run0 := by decide +kernel

private theorem box17503_8_gram1585_run : box17503_8_gram1583_right.bind (run row17503Orientation.signs 3 0x108551a454a1) = box17503_8_gram1585_run0 :=
  box17503_8_gram1585_run0_eq

def box17503_8_gram1585 : Tree 11 := .close 3 0x108551a454a1
private theorem box17503_8_gram1585_checked : box17503_8_gram1585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1583_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1585_run (by decide +kernel)

def box17503_8_gram1583 : Tree 11 := .split 4 0x51a454a151a45198 1 10 (185463671228634) box17503_8_gram1584 box17503_8_gram1585
private theorem box17503_8_gram1583_checked : box17503_8_gram1583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1571_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1583_run box17503_8_gram1583_left_eq box17503_8_gram1583_right_eq box17503_8_gram1584_checked box17503_8_gram1585_checked

def box17503_8_gram1571 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram1572 box17503_8_gram1583
private theorem box17503_8_gram1571_checked : box17503_8_gram1571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1570_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1571_run box17503_8_gram1571_left_eq box17503_8_gram1571_right_eq box17503_8_gram1572_checked box17503_8_gram1583_checked

private def box17503_8_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1570_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a4518353a8))).map Grid.toRows)
private def box17503_8_gram1586_run0 : Option (Grid 11) := box17503_8_gram1586_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1586_run0_eq : (box17503_8_gram1570_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a4518353a8)) = box17503_8_gram1586_run0 := by decide +kernel

private theorem box17503_8_gram1586_run : box17503_8_gram1570_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a4518353a8) = box17503_8_gram1586_run0 :=
  box17503_8_gram1586_run0_eq

private def box17503_8_gram1586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1586_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram1586_left : Option (Grid 11) := box17503_8_gram1586_leftRows.map Grid.ofRows
private theorem box17503_8_gram1586_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1586_run0 0 0 1 8 (173611780115567) false = box17503_8_gram1586_left := by decide +kernel

private def box17503_8_gram1586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1586_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram1586_right : Option (Grid 11) := box17503_8_gram1586_rightRows.map Grid.ofRows
private theorem box17503_8_gram1586_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1586_run0 0 0 1 8 (173611780115567) true = box17503_8_gram1586_right := by decide +kernel

private def box17503_8_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1586_left.bind (run row17503Orientation.signs 4 0x91a4918343818031))).map Grid.toRows)
private def box17503_8_gram1587_run0 : Option (Grid 11) := box17503_8_gram1587_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1587_run0_eq : (box17503_8_gram1586_left.bind (run row17503Orientation.signs 4 0x91a4918343818031)) = box17503_8_gram1587_run0 := by decide +kernel

private theorem box17503_8_gram1587_run : box17503_8_gram1586_left.bind (run row17503Orientation.signs 4 0x91a4918343818031) = box17503_8_gram1587_run0 :=
  box17503_8_gram1587_run0_eq

private def box17503_8_gram1587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1587_run0 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram1587_left : Option (Grid 11) := box17503_8_gram1587_leftRows.map Grid.ofRows
private theorem box17503_8_gram1587_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1587_run0 0 0 1 10 (185463671228634) false = box17503_8_gram1587_left := by decide +kernel

private def box17503_8_gram1587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1587_run0 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram1587_right : Option (Grid 11) := box17503_8_gram1587_rightRows.map Grid.ofRows
private theorem box17503_8_gram1587_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1587_run0 0 0 1 10 (185463671228634) true = box17503_8_gram1587_right := by decide +kernel

private def box17503_8_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1587_left.bind (run row17503Orientation.signs 4 0x9381904191a4a371))).map Grid.toRows)
private def box17503_8_gram1588_run0 : Option (Grid 11) := box17503_8_gram1588_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1588_run0_eq : (box17503_8_gram1587_left.bind (run row17503Orientation.signs 4 0x9381904191a4a371)) = box17503_8_gram1588_run0 := by decide +kernel

private theorem box17503_8_gram1588_run : box17503_8_gram1587_left.bind (run row17503Orientation.signs 4 0x9381904191a4a371) = box17503_8_gram1588_run0 :=
  box17503_8_gram1588_run0_eq

private def box17503_8_gram1588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1588_run0 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1588_left : Option (Grid 11) := box17503_8_gram1588_leftRows.map Grid.ofRows
private theorem box17503_8_gram1588_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1588_run0 0 0 8 10 (-8743795089182) false = box17503_8_gram1588_left := by decide +kernel

private def box17503_8_gram1588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1588_run0 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1588_right : Option (Grid 11) := box17503_8_gram1588_rightRows.map Grid.ofRows
private theorem box17503_8_gram1588_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1588_run0 0 0 8 10 (-8743795089182) true = box17503_8_gram1588_right := by decide +kernel

private def box17503_8_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1588_left.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a454a151a454a1a94151a454a191a451a4a94195a851a8a28591a49183a941))).map Grid.toRows)
private def box17503_8_gram1589_run0 : Option (Grid 11) := box17503_8_gram1589_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1589_run0_eq : (box17503_8_gram1588_left.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a454a151a454a1a94151a454a191a451a4a94195a851a8a28591a49183a941)) = box17503_8_gram1589_run0 := by decide +kernel

private def box17503_8_gram1589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1589_run0.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a454a151a454a1a94151a454a191a4))).map Grid.toRows)
private def box17503_8_gram1589_run8 : Option (Grid 11) := box17503_8_gram1589_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1589_run8_eq : (box17503_8_gram1589_run0.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a454a151a454a1a94151a454a191a4)) = box17503_8_gram1589_run8 := by decide +kernel

private def box17503_8_gram1589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1589_run8.bind (run row17503Orientation.signs 4 0x93a8a251a94191a4))).map Grid.toRows)
private def box17503_8_gram1589_run16 : Option (Grid 11) := box17503_8_gram1589_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1589_run16_eq : (box17503_8_gram1589_run8.bind (run row17503Orientation.signs 4 0x93a8a251a94191a4)) = box17503_8_gram1589_run16 := by decide +kernel

private theorem box17503_8_gram1589_run : box17503_8_gram1588_left.bind (run row17503Orientation.signs 20 0x93a8a251a94191a451a454a151a454a1a94151a454a191a451a4a94195a851a8a28591a49183a941) = box17503_8_gram1589_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a8a251a94191a451a454a151a454a1a94151a454a191a451a4a94195a851a8a28591a49183a941 box17503_8_gram1589_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a251a94191a451a454a151a454a1a94151a454a191a4 box17503_8_gram1589_run8_eq (box17503_8_gram1589_run16_eq))

private def box17503_8_gram1589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1589_run16 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1589_left : Option (Grid 11) := box17503_8_gram1589_leftRows.map Grid.ofRows
private theorem box17503_8_gram1589_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1589_run16 0 0 1 8 (161374410411196) false = box17503_8_gram1589_left := by decide +kernel

private def box17503_8_gram1589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1589_run16 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1589_right : Option (Grid 11) := box17503_8_gram1589_rightRows.map Grid.ofRows
private theorem box17503_8_gram1589_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1589_run16 0 0 1 8 (161374410411196) true = box17503_8_gram1589_right := by decide +kernel

private def box17503_8_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1589_left.bind (run row17503Orientation.signs 8 0xa8408410a0984098905292a890a8a2859285a943954354a14381408182a093a853a851a850a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_8_gram1590_run0 : Option (Grid 11) := box17503_8_gram1590_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1590_run0_eq : (box17503_8_gram1589_left.bind (run row17503Orientation.signs 8 0xa8408410a0984098905292a890a8a2859285a943954354a14381408182a093a853a851a850a8a94384a1a3814381a08150818031)) = box17503_8_gram1590_run0 := by decide +kernel

private def box17503_8_gram1590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1590_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098905292a890a8a2859285a943954354a14381408182a093a853a851a8))).map Grid.toRows)
private def box17503_8_gram1590_run8 : Option (Grid 11) := box17503_8_gram1590_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1590_run8_eq : (box17503_8_gram1590_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098905292a890a8a2859285a943954354a14381408182a093a853a851a8)) = box17503_8_gram1590_run8 := by decide +kernel

private def box17503_8_gram1590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1590_run8.bind (run row17503Orientation.signs 8 0xa8408410a0984098905292a890a8a2859285a943))).map Grid.toRows)
private def box17503_8_gram1590_run16 : Option (Grid 11) := box17503_8_gram1590_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1590_run16_eq : (box17503_8_gram1590_run8.bind (run row17503Orientation.signs 8 0xa8408410a0984098905292a890a8a2859285a943)) = box17503_8_gram1590_run16 := by decide +kernel

private def box17503_8_gram1590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1590_run16.bind (run row17503Orientation.signs 2 0xa8408410))).map Grid.toRows)
private def box17503_8_gram1590_run24 : Option (Grid 11) := box17503_8_gram1590_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1590_run24_eq : (box17503_8_gram1590_run16.bind (run row17503Orientation.signs 2 0xa8408410)) = box17503_8_gram1590_run24 := by decide +kernel

private theorem box17503_8_gram1590_run : box17503_8_gram1589_left.bind (run row17503Orientation.signs 26 0xa8408410a0984098905292a890a8a2859285a943954354a14381408182a093a853a851a850a8a94384a1a3814381a08150818031) = box17503_8_gram1590_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa8408410a0984098905292a890a8a2859285a943954354a14381408182a093a853a851a850a8a94384a1a3814381a08150818031 box17503_8_gram1590_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa8408410a0984098905292a890a8a2859285a943954354a14381408182a093a853a851a8 box17503_8_gram1590_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa8408410a0984098905292a890a8a2859285a943 box17503_8_gram1590_run16_eq (box17503_8_gram1590_run24_eq)))

def box17503_8_gram1590 : Tree 11 := .close 26 0xa8408410a0984098905292a890a8a2859285a943954354a14381408182a093a853a851a850a8a94384a1a3814381a08150818031
private theorem box17503_8_gram1590_checked : box17503_8_gram1590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1589_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1590_run (by decide +kernel)

private def box17503_8_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1589_right.bind (run row17503Orientation.signs 8 0x80944093905292a15081a25121303210329492a391839543a25142514051215093a891a890a842a551a4a293a94354a14381503193a853a851a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_8_gram1591_run0 : Option (Grid 11) := box17503_8_gram1591_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1591_run0_eq : (box17503_8_gram1589_right.bind (run row17503Orientation.signs 8 0x80944093905292a15081a25121303210329492a391839543a25142514051215093a891a890a842a551a4a293a94354a14381503193a853a851a8a94384a1a3814381a08150818031)) = box17503_8_gram1591_run0 := by decide +kernel

private def box17503_8_gram1591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1591_run0.bind (run row17503Orientation.signs 8 0x80944093905292a15081a25121303210329492a391839543a25142514051215093a891a890a842a551a4a293a94354a14381503193a853a8))).map Grid.toRows)
private def box17503_8_gram1591_run8 : Option (Grid 11) := box17503_8_gram1591_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1591_run8_eq : (box17503_8_gram1591_run0.bind (run row17503Orientation.signs 8 0x80944093905292a15081a25121303210329492a391839543a25142514051215093a891a890a842a551a4a293a94354a14381503193a853a8)) = box17503_8_gram1591_run8 := by decide +kernel

private def box17503_8_gram1591_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1591_run8.bind (run row17503Orientation.signs 8 0x80944093905292a15081a25121303210329492a391839543a25142514051215093a891a890a842a5))).map Grid.toRows)
private def box17503_8_gram1591_run16 : Option (Grid 11) := box17503_8_gram1591_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1591_run16_eq : (box17503_8_gram1591_run8.bind (run row17503Orientation.signs 8 0x80944093905292a15081a25121303210329492a391839543a25142514051215093a891a890a842a5)) = box17503_8_gram1591_run16 := by decide +kernel

private def box17503_8_gram1591_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1591_run16.bind (run row17503Orientation.signs 8 0x80944093905292a15081a25121303210329492a391839543))).map Grid.toRows)
private def box17503_8_gram1591_run24 : Option (Grid 11) := box17503_8_gram1591_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1591_run24_eq : (box17503_8_gram1591_run16.bind (run row17503Orientation.signs 8 0x80944093905292a15081a25121303210329492a391839543)) = box17503_8_gram1591_run24 := by decide +kernel

private def box17503_8_gram1591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1591_run24.bind (run row17503Orientation.signs 4 0x80944093905292a1))).map Grid.toRows)
private def box17503_8_gram1591_run32 : Option (Grid 11) := box17503_8_gram1591_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1591_run32_eq : (box17503_8_gram1591_run24.bind (run row17503Orientation.signs 4 0x80944093905292a1)) = box17503_8_gram1591_run32 := by decide +kernel

private theorem box17503_8_gram1591_run : box17503_8_gram1589_right.bind (run row17503Orientation.signs 36 0x80944093905292a15081a25121303210329492a391839543a25142514051215093a891a890a842a551a4a293a94354a14381503193a853a851a8a94384a1a3814381a08150818031) = box17503_8_gram1591_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x80944093905292a15081a25121303210329492a391839543a25142514051215093a891a890a842a551a4a293a94354a14381503193a853a851a8a94384a1a3814381a08150818031 box17503_8_gram1591_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x80944093905292a15081a25121303210329492a391839543a25142514051215093a891a890a842a551a4a293a94354a14381503193a853a8 box17503_8_gram1591_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x80944093905292a15081a25121303210329492a391839543a25142514051215093a891a890a842a5 box17503_8_gram1591_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x80944093905292a15081a25121303210329492a391839543 box17503_8_gram1591_run24_eq (box17503_8_gram1591_run32_eq))))

def box17503_8_gram1591 : Tree 11 := .close 36 0x80944093905292a15081a25121303210329492a391839543a25142514051215093a891a890a842a551a4a293a94354a14381503193a853a851a8a94384a1a3814381a08150818031
private theorem box17503_8_gram1591_checked : box17503_8_gram1591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1589_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1591_run (by decide +kernel)

def box17503_8_gram1589 : Tree 11 := .split 20 0x93a8a251a94191a451a454a151a454a1a94151a454a191a451a4a94195a851a8a28591a49183a941 1 8 (161374410411196) box17503_8_gram1590 box17503_8_gram1591
private theorem box17503_8_gram1589_checked : box17503_8_gram1589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1588_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1589_run box17503_8_gram1589_left_eq box17503_8_gram1589_right_eq box17503_8_gram1590_checked box17503_8_gram1591_checked

private def box17503_8_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1588_right.bind (run row17503Orientation.signs 8 0x93a851a454a151a454a1425151a454a1a94195a853a851a89184918384a1))).map Grid.toRows)
private def box17503_8_gram1592_run0 : Option (Grid 11) := box17503_8_gram1592_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1592_run0_eq : (box17503_8_gram1588_right.bind (run row17503Orientation.signs 8 0x93a851a454a151a454a1425151a454a1a94195a853a851a89184918384a1)) = box17503_8_gram1592_run0 := by decide +kernel

private def box17503_8_gram1592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1592_run0.bind (run row17503Orientation.signs 7 0x93a851a454a151a454a1425151a4))).map Grid.toRows)
private def box17503_8_gram1592_run8 : Option (Grid 11) := box17503_8_gram1592_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1592_run8_eq : (box17503_8_gram1592_run0.bind (run row17503Orientation.signs 7 0x93a851a454a151a454a1425151a4)) = box17503_8_gram1592_run8 := by decide +kernel

private theorem box17503_8_gram1592_run : box17503_8_gram1588_right.bind (run row17503Orientation.signs 15 0x93a851a454a151a454a1425151a454a1a94195a853a851a89184918384a1) = box17503_8_gram1592_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a851a454a151a454a1425151a454a1a94195a853a851a89184918384a1 box17503_8_gram1592_run0_eq (box17503_8_gram1592_run8_eq)

private def box17503_8_gram1592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1592_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1592_left : Option (Grid 11) := box17503_8_gram1592_leftRows.map Grid.ofRows
private theorem box17503_8_gram1592_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1592_run8 0 0 1 8 (161374410411196) false = box17503_8_gram1592_left := by decide +kernel

private def box17503_8_gram1592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1592_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1592_right : Option (Grid 11) := box17503_8_gram1592_rightRows.map Grid.ofRows
private theorem box17503_8_gram1592_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1592_run8 0 0 1 8 (161374410411196) true = box17503_8_gram1592_right := by decide +kernel

private def box17503_8_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1592_left.bind (run row17503Orientation.signs 8 0xa841849090529581925140519231215093a891a851a890a850a83254a943954384a1a38153814381a08150818031))).map Grid.toRows)
private def box17503_8_gram1593_run0 : Option (Grid 11) := box17503_8_gram1593_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1593_run0_eq : (box17503_8_gram1592_left.bind (run row17503Orientation.signs 8 0xa841849090529581925140519231215093a891a851a890a850a83254a943954384a1a38153814381a08150818031)) = box17503_8_gram1593_run0 := by decide +kernel

private def box17503_8_gram1593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1593_run0.bind (run row17503Orientation.signs 8 0xa841849090529581925140519231215093a891a851a890a850a83254a943))).map Grid.toRows)
private def box17503_8_gram1593_run8 : Option (Grid 11) := box17503_8_gram1593_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1593_run8_eq : (box17503_8_gram1593_run0.bind (run row17503Orientation.signs 8 0xa841849090529581925140519231215093a891a851a890a850a83254a943)) = box17503_8_gram1593_run8 := by decide +kernel

private def box17503_8_gram1593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1593_run8.bind (run row17503Orientation.signs 7 0xa841849090529581925140519231))).map Grid.toRows)
private def box17503_8_gram1593_run16 : Option (Grid 11) := box17503_8_gram1593_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1593_run16_eq : (box17503_8_gram1593_run8.bind (run row17503Orientation.signs 7 0xa841849090529581925140519231)) = box17503_8_gram1593_run16 := by decide +kernel

private theorem box17503_8_gram1593_run : box17503_8_gram1592_left.bind (run row17503Orientation.signs 23 0xa841849090529581925140519231215093a891a851a890a850a83254a943954384a1a38153814381a08150818031) = box17503_8_gram1593_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa841849090529581925140519231215093a891a851a890a850a83254a943954384a1a38153814381a08150818031 box17503_8_gram1593_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa841849090529581925140519231215093a891a851a890a850a83254a943 box17503_8_gram1593_run8_eq (box17503_8_gram1593_run16_eq))

def box17503_8_gram1593 : Tree 11 := .close 23 0xa841849090529581925140519231215093a891a851a890a850a83254a943954384a1a38153814381a08150818031
private theorem box17503_8_gram1593_checked : box17503_8_gram1593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1592_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1593_run (by decide +kernel)

private def box17503_8_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1592_right.bind (run row17503Orientation.signs 8 0x905295819231215093a891a890a850a8a943a3814381a08150818031))).map Grid.toRows)
private def box17503_8_gram1594_run0 : Option (Grid 11) := box17503_8_gram1594_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1594_run0_eq : (box17503_8_gram1592_right.bind (run row17503Orientation.signs 8 0x905295819231215093a891a890a850a8a943a3814381a08150818031)) = box17503_8_gram1594_run0 := by decide +kernel

private def box17503_8_gram1594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1594_run0.bind (run row17503Orientation.signs 6 0x905295819231215093a891a8))).map Grid.toRows)
private def box17503_8_gram1594_run8 : Option (Grid 11) := box17503_8_gram1594_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1594_run8_eq : (box17503_8_gram1594_run0.bind (run row17503Orientation.signs 6 0x905295819231215093a891a8)) = box17503_8_gram1594_run8 := by decide +kernel

private theorem box17503_8_gram1594_run : box17503_8_gram1592_right.bind (run row17503Orientation.signs 14 0x905295819231215093a891a890a850a8a943a3814381a08150818031) = box17503_8_gram1594_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905295819231215093a891a890a850a8a943a3814381a08150818031 box17503_8_gram1594_run0_eq (box17503_8_gram1594_run8_eq)

def box17503_8_gram1594 : Tree 11 := .close 14 0x905295819231215093a891a890a850a8a943a3814381a08150818031
private theorem box17503_8_gram1594_checked : box17503_8_gram1594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1592_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1594_run (by decide +kernel)

def box17503_8_gram1592 : Tree 11 := .split 15 0x93a851a454a151a454a1425151a454a1a94195a853a851a89184918384a1 1 8 (161374410411196) box17503_8_gram1593 box17503_8_gram1594
private theorem box17503_8_gram1592_checked : box17503_8_gram1592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1588_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1592_run box17503_8_gram1592_left_eq box17503_8_gram1592_right_eq box17503_8_gram1593_checked box17503_8_gram1594_checked

def box17503_8_gram1588 : Tree 11 := .split 4 0x9381904191a4a371 8 10 (-8743795089182) box17503_8_gram1589 box17503_8_gram1592
private theorem box17503_8_gram1588_checked : box17503_8_gram1588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1587_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1588_run box17503_8_gram1588_left_eq box17503_8_gram1588_right_eq box17503_8_gram1589_checked box17503_8_gram1592_checked

private def box17503_8_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1587_right.bind (run row17503Orientation.signs 8 0x51a454a1a94151a891a451a4918354a19381a941a341a041))).map Grid.toRows)
private def box17503_8_gram1595_run0 : Option (Grid 11) := box17503_8_gram1595_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1595_run0_eq : (box17503_8_gram1587_right.bind (run row17503Orientation.signs 8 0x51a454a1a94151a891a451a4918354a19381a941a341a041)) = box17503_8_gram1595_run0 := by decide +kernel

private def box17503_8_gram1595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1595_run0.bind (run row17503Orientation.signs 4 0x51a454a1a94151a8))).map Grid.toRows)
private def box17503_8_gram1595_run8 : Option (Grid 11) := box17503_8_gram1595_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1595_run8_eq : (box17503_8_gram1595_run0.bind (run row17503Orientation.signs 4 0x51a454a1a94151a8)) = box17503_8_gram1595_run8 := by decide +kernel

private theorem box17503_8_gram1595_run : box17503_8_gram1587_right.bind (run row17503Orientation.signs 12 0x51a454a1a94151a891a451a4918354a19381a941a341a041) = box17503_8_gram1595_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x51a454a1a94151a891a451a4918354a19381a941a341a041 box17503_8_gram1595_run0_eq (box17503_8_gram1595_run8_eq)

private def box17503_8_gram1595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1595_run8 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1595_left : Option (Grid 11) := box17503_8_gram1595_leftRows.map Grid.ofRows
private theorem box17503_8_gram1595_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1595_run8 0 0 8 10 (-8743795089182) false = box17503_8_gram1595_left := by decide +kernel

private def box17503_8_gram1595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1595_run8 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1595_right : Option (Grid 11) := box17503_8_gram1595_rightRows.map Grid.ofRows
private theorem box17503_8_gram1595_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1595_run8 0 0 8 10 (-8743795089182) true = box17503_8_gram1595_right := by decide +kernel

private def box17503_8_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1595_left.bind (run row17503Orientation.signs 8 0x93a851a4a94354a1a3715031718393a887a351a887a1))).map Grid.toRows)
private def box17503_8_gram1596_run0 : Option (Grid 11) := box17503_8_gram1596_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1596_run0_eq : (box17503_8_gram1595_left.bind (run row17503Orientation.signs 8 0x93a851a4a94354a1a3715031718393a887a351a887a1)) = box17503_8_gram1596_run0 := by decide +kernel

private def box17503_8_gram1596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1596_run0.bind (run row17503Orientation.signs 3 0x93a851a4a943))).map Grid.toRows)
private def box17503_8_gram1596_run8 : Option (Grid 11) := box17503_8_gram1596_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1596_run8_eq : (box17503_8_gram1596_run0.bind (run row17503Orientation.signs 3 0x93a851a4a943)) = box17503_8_gram1596_run8 := by decide +kernel

private theorem box17503_8_gram1596_run : box17503_8_gram1595_left.bind (run row17503Orientation.signs 11 0x93a851a4a94354a1a3715031718393a887a351a887a1) = box17503_8_gram1596_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a851a4a94354a1a3715031718393a887a351a887a1 box17503_8_gram1596_run0_eq (box17503_8_gram1596_run8_eq)

private def box17503_8_gram1596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1596_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1596_left : Option (Grid 11) := box17503_8_gram1596_leftRows.map Grid.ofRows
private theorem box17503_8_gram1596_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1596_run8 0 0 1 8 (161374410411196) false = box17503_8_gram1596_left := by decide +kernel

private def box17503_8_gram1596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1596_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1596_right : Option (Grid 11) := box17503_8_gram1596_rightRows.map Grid.ofRows
private theorem box17503_8_gram1596_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1596_run8 0 0 1 8 (161374410411196) true = box17503_8_gram1596_right := by decide +kernel

private def box17503_8_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1596_left.bind (run row17503Orientation.signs 8 0x312021a551a4329492a3a29354a143814251215093a851a842a5a254a293a94384a1a3814381508142518031))).map Grid.toRows)
private def box17503_8_gram1597_run0 : Option (Grid 11) := box17503_8_gram1597_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1597_run0_eq : (box17503_8_gram1596_left.bind (run row17503Orientation.signs 8 0x312021a551a4329492a3a29354a143814251215093a851a842a5a254a293a94384a1a3814381508142518031)) = box17503_8_gram1597_run0 := by decide +kernel

private def box17503_8_gram1597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1597_run0.bind (run row17503Orientation.signs 8 0x312021a551a4329492a3a29354a143814251215093a851a842a5a254))).map Grid.toRows)
private def box17503_8_gram1597_run8 : Option (Grid 11) := box17503_8_gram1597_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1597_run8_eq : (box17503_8_gram1597_run0.bind (run row17503Orientation.signs 8 0x312021a551a4329492a3a29354a143814251215093a851a842a5a254)) = box17503_8_gram1597_run8 := by decide +kernel

private def box17503_8_gram1597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1597_run8.bind (run row17503Orientation.signs 6 0x312021a551a4329492a3a293))).map Grid.toRows)
private def box17503_8_gram1597_run16 : Option (Grid 11) := box17503_8_gram1597_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1597_run16_eq : (box17503_8_gram1597_run8.bind (run row17503Orientation.signs 6 0x312021a551a4329492a3a293)) = box17503_8_gram1597_run16 := by decide +kernel

private theorem box17503_8_gram1597_run : box17503_8_gram1596_left.bind (run row17503Orientation.signs 22 0x312021a551a4329492a3a29354a143814251215093a851a842a5a254a293a94384a1a3814381508142518031) = box17503_8_gram1597_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312021a551a4329492a3a29354a143814251215093a851a842a5a254a293a94384a1a3814381508142518031 box17503_8_gram1597_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a551a4329492a3a29354a143814251215093a851a842a5a254 box17503_8_gram1597_run8_eq (box17503_8_gram1597_run16_eq))

def box17503_8_gram1597 : Tree 11 := .close 22 0x312021a551a4329492a3a29354a143814251215093a851a842a5a254a293a94384a1a3814381508142518031
private theorem box17503_8_gram1597_checked : box17503_8_gram1597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1596_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1597_run (by decide +kernel)

private def box17503_8_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1596_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_8_gram1598_run0 : Option (Grid 11) := box17503_8_gram1598_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1598_run0_eq : (box17503_8_gram1596_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_8_gram1598_run0 := by decide +kernel

private theorem box17503_8_gram1598_run : box17503_8_gram1596_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_8_gram1598_run0 :=
  box17503_8_gram1598_run0_eq

def box17503_8_gram1598 : Tree 11 := .close 1 0x8051
private theorem box17503_8_gram1598_checked : box17503_8_gram1598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1596_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1598_run (by decide +kernel)

def box17503_8_gram1596 : Tree 11 := .split 11 0x93a851a4a94354a1a3715031718393a887a351a887a1 1 8 (161374410411196) box17503_8_gram1597 box17503_8_gram1598
private theorem box17503_8_gram1596_checked : box17503_8_gram1596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1595_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1596_run box17503_8_gram1596_left_eq box17503_8_gram1596_right_eq box17503_8_gram1597_checked box17503_8_gram1598_checked

private def box17503_8_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1595_right.bind (run row17503Orientation.signs 8 0x321021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a15081a0515031a31093a853a851a842a5a28551a4a08354a1))).map Grid.toRows)
private def box17503_8_gram1599_run0 : Option (Grid 11) := box17503_8_gram1599_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1599_run0_eq : (box17503_8_gram1595_right.bind (run row17503Orientation.signs 8 0x321021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a15081a0515031a31093a853a851a842a5a28551a4a08354a1)) = box17503_8_gram1599_run0 := by decide +kernel

private def box17503_8_gram1599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1599_run0.bind (run row17503Orientation.signs 8 0x321021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a15081a0515031a310))).map Grid.toRows)
private def box17503_8_gram1599_run8 : Option (Grid 11) := box17503_8_gram1599_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1599_run8_eq : (box17503_8_gram1599_run0.bind (run row17503Orientation.signs 8 0x321021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a15081a0515031a310)) = box17503_8_gram1599_run8 := by decide +kernel

private def box17503_8_gram1599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1599_run8.bind (run row17503Orientation.signs 8 0x321021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a8))).map Grid.toRows)
private def box17503_8_gram1599_run16 : Option (Grid 11) := box17503_8_gram1599_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1599_run16_eq : (box17503_8_gram1599_run8.bind (run row17503Orientation.signs 8 0x321021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a8)) = box17503_8_gram1599_run16 := by decide +kernel

private def box17503_8_gram1599_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1599_run16.bind (run row17503Orientation.signs 8 0x321021a551a43294a15492a3a293a94354a1))).map Grid.toRows)
private def box17503_8_gram1599_run24 : Option (Grid 11) := box17503_8_gram1599_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1599_run24_eq : (box17503_8_gram1599_run16.bind (run row17503Orientation.signs 8 0x321021a551a43294a15492a3a293a94354a1)) = box17503_8_gram1599_run24 := by decide +kernel

private def box17503_8_gram1599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1599_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_8_gram1599_run32 : Option (Grid 11) := box17503_8_gram1599_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1599_run32_eq : (box17503_8_gram1599_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_8_gram1599_run32 := by decide +kernel

private theorem box17503_8_gram1599_run : box17503_8_gram1595_right.bind (run row17503Orientation.signs 33 0x321021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a15081a0515031a31093a853a851a842a5a28551a4a08354a1) = box17503_8_gram1599_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a15081a0515031a31093a853a851a842a5a28551a4a08354a1 box17503_8_gram1599_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a15081a0515031a310 box17503_8_gram1599_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a8 box17503_8_gram1599_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a551a43294a15492a3a293a94354a1 box17503_8_gram1599_run24_eq (box17503_8_gram1599_run32_eq))))

def box17503_8_gram1599 : Tree 11 := .close 33 0x321021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a15081a0515031a31093a853a851a842a5a28551a4a08354a1
private theorem box17503_8_gram1599_checked : box17503_8_gram1599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1595_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1599_run (by decide +kernel)

def box17503_8_gram1595 : Tree 11 := .split 12 0x51a454a1a94151a891a451a4918354a19381a941a341a041 8 10 (-8743795089182) box17503_8_gram1596 box17503_8_gram1599
private theorem box17503_8_gram1595_checked : box17503_8_gram1595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1587_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1595_run box17503_8_gram1595_left_eq box17503_8_gram1595_right_eq box17503_8_gram1596_checked box17503_8_gram1599_checked

def box17503_8_gram1587 : Tree 11 := .split 4 0x91a4918343818031 1 10 (185463671228634) box17503_8_gram1588 box17503_8_gram1595
private theorem box17503_8_gram1587_checked : box17503_8_gram1587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1586_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1587_run box17503_8_gram1587_left_eq box17503_8_gram1587_right_eq box17503_8_gram1588_checked box17503_8_gram1595_checked

private def box17503_8_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1586_right.bind (run row17503Orientation.signs 8 0x108551a454a1a18551a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a454a151a8))).map Grid.toRows)
private def box17503_8_gram1600_run0 : Option (Grid 11) := box17503_8_gram1600_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1600_run0_eq : (box17503_8_gram1586_right.bind (run row17503Orientation.signs 8 0x108551a454a1a18551a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a454a151a8)) = box17503_8_gram1600_run0 := by decide +kernel

private def box17503_8_gram1600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1600_run0.bind (run row17503Orientation.signs 8 0x108551a454a1a18551a4a154518354a1538151a4a154518354a15381))).map Grid.toRows)
private def box17503_8_gram1600_run8 : Option (Grid 11) := box17503_8_gram1600_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1600_run8_eq : (box17503_8_gram1600_run0.bind (run row17503Orientation.signs 8 0x108551a454a1a18551a4a154518354a1538151a4a154518354a15381)) = box17503_8_gram1600_run8 := by decide +kernel

private def box17503_8_gram1600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1600_run8.bind (run row17503Orientation.signs 6 0x108551a454a1a18551a4a154))).map Grid.toRows)
private def box17503_8_gram1600_run16 : Option (Grid 11) := box17503_8_gram1600_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1600_run16_eq : (box17503_8_gram1600_run8.bind (run row17503Orientation.signs 6 0x108551a454a1a18551a4a154)) = box17503_8_gram1600_run16 := by decide +kernel

private theorem box17503_8_gram1600_run : box17503_8_gram1586_right.bind (run row17503Orientation.signs 22 0x108551a454a1a18551a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a454a151a8) = box17503_8_gram1600_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x108551a454a1a18551a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a454a151a8 box17503_8_gram1600_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x108551a454a1a18551a4a154518354a1538151a4a154518354a15381 box17503_8_gram1600_run8_eq (box17503_8_gram1600_run16_eq))

def box17503_8_gram1600 : Tree 11 := .close 22 0x108551a454a1a18551a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a454a151a8
private theorem box17503_8_gram1600_checked : box17503_8_gram1600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1586_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1600_run (by decide +kernel)

def box17503_8_gram1586 : Tree 11 := .split 7 0x84a554a151a454a151a4518353a8 1 8 (173611780115567) box17503_8_gram1587 box17503_8_gram1600
private theorem box17503_8_gram1586_checked : box17503_8_gram1586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1570_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1586_run box17503_8_gram1586_left_eq box17503_8_gram1586_right_eq box17503_8_gram1587_checked box17503_8_gram1600_checked

def box17503_8_gram1570 : Tree 11 := .split 1 0xa041 8 10 (-21366643384857) box17503_8_gram1571 box17503_8_gram1586
theorem box17503_8_gram1570_checked : box17503_8_gram1570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1502_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1570_run box17503_8_gram1570_left_eq box17503_8_gram1570_right_eq box17503_8_gram1571_checked box17503_8_gram1586_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
