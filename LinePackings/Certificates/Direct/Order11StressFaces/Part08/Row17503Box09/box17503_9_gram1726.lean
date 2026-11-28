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
private def box17503_9_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1656_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_9_gram1726_run0 : Option (Grid 11) := box17503_9_gram1726_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1726_run0_eq : (box17503_9_gram1656_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_9_gram1726_run0 := by decide +kernel

private theorem box17503_9_gram1726_run : box17503_9_gram1656_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_9_gram1726_run0 :=
  box17503_9_gram1726_run0_eq

private def box17503_9_gram1726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1726_run0 0 0 8 10 (-22478031068009) false).map Grid.toRows)
private def box17503_9_gram1726_left : Option (Grid 11) := box17503_9_gram1726_leftRows.map Grid.ofRows
private theorem box17503_9_gram1726_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1726_run0 0 0 8 10 (-22478031068009) false = box17503_9_gram1726_left := by decide +kernel

private def box17503_9_gram1726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1726_run0 0 0 8 10 (-22478031068009) true).map Grid.toRows)
private def box17503_9_gram1726_right : Option (Grid 11) := box17503_9_gram1726_rightRows.map Grid.ofRows
private theorem box17503_9_gram1726_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1726_run0 0 0 8 10 (-22478031068009) true = box17503_9_gram1726_right := by decide +kernel

private def box17503_9_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1726_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_9_gram1727_run0 : Option (Grid 11) := box17503_9_gram1727_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1727_run0_eq : (box17503_9_gram1726_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_9_gram1727_run0 := by decide +kernel

private theorem box17503_9_gram1727_run : box17503_9_gram1726_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_9_gram1727_run0 :=
  box17503_9_gram1727_run0_eq

private def box17503_9_gram1727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1727_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram1727_left : Option (Grid 11) := box17503_9_gram1727_leftRows.map Grid.ofRows
private theorem box17503_9_gram1727_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1727_run0 0 0 1 8 (174126806918569) false = box17503_9_gram1727_left := by decide +kernel

private def box17503_9_gram1727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1727_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram1727_right : Option (Grid 11) := box17503_9_gram1727_rightRows.map Grid.ofRows
private theorem box17503_9_gram1727_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1727_run0 0 0 1 8 (174126806918569) true = box17503_9_gram1727_right := by decide +kernel

private def box17503_9_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1727_left.bind (run row17503Orientation.signs 3 0x51a451a88031))).map Grid.toRows)
private def box17503_9_gram1728_run0 : Option (Grid 11) := box17503_9_gram1728_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1728_run0_eq : (box17503_9_gram1727_left.bind (run row17503Orientation.signs 3 0x51a451a88031)) = box17503_9_gram1728_run0 := by decide +kernel

private theorem box17503_9_gram1728_run : box17503_9_gram1727_left.bind (run row17503Orientation.signs 3 0x51a451a88031) = box17503_9_gram1728_run0 :=
  box17503_9_gram1728_run0_eq

private def box17503_9_gram1728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1728_run0 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram1728_left : Option (Grid 11) := box17503_9_gram1728_leftRows.map Grid.ofRows
private theorem box17503_9_gram1728_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1728_run0 0 0 1 10 (185942216481569) false = box17503_9_gram1728_left := by decide +kernel

private def box17503_9_gram1728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1728_run0 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram1728_right : Option (Grid 11) := box17503_9_gram1728_rightRows.map Grid.ofRows
private theorem box17503_9_gram1728_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1728_run0 0 0 1 10 (185942216481569) true = box17503_9_gram1728_right := by decide +kernel

private def box17503_9_gram1729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1728_left.bind (run row17503Orientation.signs 7 0x84a554a1938191a451a454a1a031))).map Grid.toRows)
private def box17503_9_gram1729_run0 : Option (Grid 11) := box17503_9_gram1729_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1729_run0_eq : (box17503_9_gram1728_left.bind (run row17503Orientation.signs 7 0x84a554a1938191a451a454a1a031)) = box17503_9_gram1729_run0 := by decide +kernel

private theorem box17503_9_gram1729_run : box17503_9_gram1728_left.bind (run row17503Orientation.signs 7 0x84a554a1938191a451a454a1a031) = box17503_9_gram1729_run0 :=
  box17503_9_gram1729_run0_eq

private def box17503_9_gram1729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1729_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1729_left : Option (Grid 11) := box17503_9_gram1729_leftRows.map Grid.ofRows
private theorem box17503_9_gram1729_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1729_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1729_left := by decide +kernel

private def box17503_9_gram1729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1729_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1729_right : Option (Grid 11) := box17503_9_gram1729_rightRows.map Grid.ofRows
private theorem box17503_9_gram1729_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1729_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1729_right := by decide +kernel

private def box17503_9_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1729_left.bind (run row17503Orientation.signs 8 0xa25193a853a884a551a4a94354a1a37193a851a4718354a14381a94191a851a887a387a184a1a381))).map Grid.toRows)
private def box17503_9_gram1730_run0 : Option (Grid 11) := box17503_9_gram1730_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1730_run0_eq : (box17503_9_gram1729_left.bind (run row17503Orientation.signs 8 0xa25193a853a884a551a4a94354a1a37193a851a4718354a14381a94191a851a887a387a184a1a381)) = box17503_9_gram1730_run0 := by decide +kernel

private def box17503_9_gram1730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1730_run0.bind (run row17503Orientation.signs 8 0xa25193a853a884a551a4a94354a1a37193a851a4718354a1))).map Grid.toRows)
private def box17503_9_gram1730_run8 : Option (Grid 11) := box17503_9_gram1730_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1730_run8_eq : (box17503_9_gram1730_run0.bind (run row17503Orientation.signs 8 0xa25193a853a884a551a4a94354a1a37193a851a4718354a1)) = box17503_9_gram1730_run8 := by decide +kernel

private def box17503_9_gram1730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1730_run8.bind (run row17503Orientation.signs 4 0xa25193a853a884a5))).map Grid.toRows)
private def box17503_9_gram1730_run16 : Option (Grid 11) := box17503_9_gram1730_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1730_run16_eq : (box17503_9_gram1730_run8.bind (run row17503Orientation.signs 4 0xa25193a853a884a5)) = box17503_9_gram1730_run16 := by decide +kernel

private theorem box17503_9_gram1730_run : box17503_9_gram1729_left.bind (run row17503Orientation.signs 20 0xa25193a853a884a551a4a94354a1a37193a851a4718354a14381a94191a851a887a387a184a1a381) = box17503_9_gram1730_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa25193a853a884a551a4a94354a1a37193a851a4718354a14381a94191a851a887a387a184a1a381 box17503_9_gram1730_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa25193a853a884a551a4a94354a1a37193a851a4718354a1 box17503_9_gram1730_run8_eq (box17503_9_gram1730_run16_eq))

private def box17503_9_gram1730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1730_run16 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1730_left : Option (Grid 11) := box17503_9_gram1730_leftRows.map Grid.ofRows
private theorem box17503_9_gram1730_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1730_run16 0 0 1 8 (161932018082701) false = box17503_9_gram1730_left := by decide +kernel

private def box17503_9_gram1730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1730_run16 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1730_right : Option (Grid 11) := box17503_9_gram1730_rightRows.map Grid.ofRows
private theorem box17503_9_gram1730_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1730_run16 0 0 1 8 (161932018082701) true = box17503_9_gram1730_right := by decide +kernel

private def box17503_9_gram1731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1730_left.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a285928590839052425182a095a8a285928591a4a293a943438182a095a893a850a8a943954384a150a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1731_run0 : Option (Grid 11) := box17503_9_gram1731_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1731_run0_eq : (box17503_9_gram1730_left.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a285928590839052425182a095a8a285928591a4a293a943438182a095a893a850a8a943954384a150a140a1a3814381a0818031)) = box17503_9_gram1731_run0 := by decide +kernel

private def box17503_9_gram1731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1731_run0.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a285928590839052425182a095a8a285928591a4a293a943438182a095a893a850a8a943))).map Grid.toRows)
private def box17503_9_gram1731_run8 : Option (Grid 11) := box17503_9_gram1731_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1731_run8_eq : (box17503_9_gram1731_run0.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a285928590839052425182a095a8a285928591a4a293a943438182a095a893a850a8a943)) = box17503_9_gram1731_run8 := by decide +kernel

private def box17503_9_gram1731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1731_run8.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a285928590839052425182a095a8a285928591a4))).map Grid.toRows)
private def box17503_9_gram1731_run16 : Option (Grid 11) := box17503_9_gram1731_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1731_run16_eq : (box17503_9_gram1731_run8.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a285928590839052425182a095a8a285928591a4)) = box17503_9_gram1731_run16 := by decide +kernel

private def box17503_9_gram1731_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1731_run16.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a2859285))).map Grid.toRows)
private def box17503_9_gram1731_run24 : Option (Grid 11) := box17503_9_gram1731_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1731_run24_eq : (box17503_9_gram1731_run16.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a2859285)) = box17503_9_gram1731_run24 := by decide +kernel

private def box17503_9_gram1731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1731_run24.bind (run row17503Orientation.signs 8 0xa921a980a2802180824042309130213084104210))).map Grid.toRows)
private def box17503_9_gram1731_run32 : Option (Grid 11) := box17503_9_gram1731_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1731_run32_eq : (box17503_9_gram1731_run24.bind (run row17503Orientation.signs 8 0xa921a980a2802180824042309130213084104210)) = box17503_9_gram1731_run32 := by decide +kernel

private def box17503_9_gram1731_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1731_run32.bind (run row17503Orientation.signs 2 0xa921a980))).map Grid.toRows)
private def box17503_9_gram1731_run40 : Option (Grid 11) := box17503_9_gram1731_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1731_run40_eq : (box17503_9_gram1731_run32.bind (run row17503Orientation.signs 2 0xa921a980)) = box17503_9_gram1731_run40 := by decide +kernel

private theorem box17503_9_gram1731_run : box17503_9_gram1730_left.bind (run row17503Orientation.signs 42 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a285928590839052425182a095a8a285928591a4a293a943438182a095a893a850a8a943954384a150a140a1a3814381a0818031) = box17503_9_gram1731_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a285928590839052425182a095a8a285928591a4a293a943438182a095a893a850a8a943954384a150a140a1a3814381a0818031 box17503_9_gram1731_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a285928590839052425182a095a8a285928591a4a293a943438182a095a893a850a8a943 box17503_9_gram1731_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a285928590839052425182a095a8a285928591a4 box17503_9_gram1731_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a2859285 box17503_9_gram1731_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa921a980a2802180824042309130213084104210 box17503_9_gram1731_run32_eq (box17503_9_gram1731_run40_eq)))))

def box17503_9_gram1731 : Tree 11 := .close 42 0xa921a980a280218082404230913021308410421082a932a8a298219840988295a285928590839052425182a095a8a285928591a4a293a943438182a095a893a850a8a943954384a150a140a1a3814381a0818031
private theorem box17503_9_gram1731_checked : box17503_9_gram1731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1730_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1731_run (by decide +kernel)

private def box17503_9_gram1732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1730_right.bind (run row17503Orientation.signs 8 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a143819271a2517251903182a0215097a895a875a893a851a850a891a47183a943954387a184a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1732_run0 : Option (Grid 11) := box17503_9_gram1732_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1732_run0_eq : (box17503_9_gram1730_right.bind (run row17503Orientation.signs 8 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a143819271a2517251903182a0215097a895a875a893a851a850a891a47183a943954387a184a150a1a3814381a0818031)) = box17503_9_gram1732_run0 := by decide +kernel

private def box17503_9_gram1732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1732_run0.bind (run row17503Orientation.signs 8 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a143819271a2517251903182a0215097a895a875a893a851a850a891a47183a943))).map Grid.toRows)
private def box17503_9_gram1732_run8 : Option (Grid 11) := box17503_9_gram1732_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1732_run8_eq : (box17503_9_gram1732_run0.bind (run row17503Orientation.signs 8 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a143819271a2517251903182a0215097a895a875a893a851a850a891a47183a943)) = box17503_9_gram1732_run8 := by decide +kernel

private def box17503_9_gram1732_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1732_run8.bind (run row17503Orientation.signs 8 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a143819271a2517251903182a0215097a8))).map Grid.toRows)
private def box17503_9_gram1732_run16 : Option (Grid 11) := box17503_9_gram1732_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1732_run16_eq : (box17503_9_gram1732_run8.bind (run row17503Orientation.signs 8 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a143819271a2517251903182a0215097a8)) = box17503_9_gram1732_run16 := by decide +kernel

private def box17503_9_gram1732_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1732_run16.bind (run row17503Orientation.signs 8 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a1))).map Grid.toRows)
private def box17503_9_gram1732_run24 : Option (Grid 11) := box17503_9_gram1732_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1732_run24_eq : (box17503_9_gram1732_run16.bind (run row17503Orientation.signs 8 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a1)) = box17503_9_gram1732_run24 := by decide +kernel

private def box17503_9_gram1732_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1732_run24.bind (run row17503Orientation.signs 8 0x905292a190315031a280918091302130321032a993a8))).map Grid.toRows)
private def box17503_9_gram1732_run32 : Option (Grid 11) := box17503_9_gram1732_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1732_run32_eq : (box17503_9_gram1732_run24.bind (run row17503Orientation.signs 8 0x905292a190315031a280918091302130321032a993a8)) = box17503_9_gram1732_run32 := by decide +kernel

private def box17503_9_gram1732_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1732_run32.bind (run row17503Orientation.signs 3 0x905292a19031))).map Grid.toRows)
private def box17503_9_gram1732_run40 : Option (Grid 11) := box17503_9_gram1732_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1732_run40_eq : (box17503_9_gram1732_run32.bind (run row17503Orientation.signs 3 0x905292a19031)) = box17503_9_gram1732_run40 := by decide +kernel

private theorem box17503_9_gram1732_run : box17503_9_gram1730_right.bind (run row17503Orientation.signs 43 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a143819271a2517251903182a0215097a895a875a893a851a850a891a47183a943954387a184a150a1a3814381a0818031) = box17503_9_gram1732_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a143819271a2517251903182a0215097a895a875a893a851a850a891a47183a943954387a184a150a1a3814381a0818031 box17503_9_gram1732_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a143819271a2517251903182a0215097a895a875a893a851a850a891a47183a943 box17503_9_gram1732_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a143819271a2517251903182a0215097a8 box17503_9_gram1732_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a1 box17503_9_gram1732_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a190315031a280918091302130321032a993a8 box17503_9_gram1732_run32_eq (box17503_9_gram1732_run40_eq)))))

def box17503_9_gram1732 : Tree 11 := .close 43 0x905292a190315031a280918091302130321032a993a8a098829591a451a4a293a943905254a143819271a2517251903182a0215097a895a875a893a851a850a891a47183a943954387a184a150a1a3814381a0818031
private theorem box17503_9_gram1732_checked : box17503_9_gram1732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1730_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1732_run (by decide +kernel)

def box17503_9_gram1730 : Tree 11 := .split 20 0xa25193a853a884a551a4a94354a1a37193a851a4718354a14381a94191a851a887a387a184a1a381 1 8 (161932018082701) box17503_9_gram1731 box17503_9_gram1732
private theorem box17503_9_gram1730_checked : box17503_9_gram1730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1729_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1730_run box17503_9_gram1730_left_eq box17503_9_gram1730_right_eq box17503_9_gram1731_checked box17503_9_gram1732_checked

private def box17503_9_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1729_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a941903191a451a454a1a94191a4a94191a851a8a381))).map Grid.toRows)
private def box17503_9_gram1733_run0 : Option (Grid 11) := box17503_9_gram1733_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1733_run0_eq : (box17503_9_gram1729_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a941903191a451a454a1a94191a4a94191a851a8a381)) = box17503_9_gram1733_run0 := by decide +kernel

private def box17503_9_gram1733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1733_run0.bind (run row17503Orientation.signs 7 0x93a851a454a1a251a941903191a4))).map Grid.toRows)
private def box17503_9_gram1733_run8 : Option (Grid 11) := box17503_9_gram1733_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1733_run8_eq : (box17503_9_gram1733_run0.bind (run row17503Orientation.signs 7 0x93a851a454a1a251a941903191a4)) = box17503_9_gram1733_run8 := by decide +kernel

private theorem box17503_9_gram1733_run : box17503_9_gram1729_right.bind (run row17503Orientation.signs 15 0x93a851a454a1a251a941903191a451a454a1a94191a4a94191a851a8a381) = box17503_9_gram1733_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a851a454a1a251a941903191a451a454a1a94191a4a94191a851a8a381 box17503_9_gram1733_run0_eq (box17503_9_gram1733_run8_eq)

private def box17503_9_gram1733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1733_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1733_left : Option (Grid 11) := box17503_9_gram1733_leftRows.map Grid.ofRows
private theorem box17503_9_gram1733_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1733_run8 0 0 1 8 (161932018082701) false = box17503_9_gram1733_left := by decide +kernel

private def box17503_9_gram1733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1733_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1733_right : Option (Grid 11) := box17503_9_gram1733_rightRows.map Grid.ofRows
private theorem box17503_9_gram1733_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1733_run8 0 0 1 8 (161932018082701) true = box17503_9_gram1733_right := by decide +kernel

private def box17503_9_gram1734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1733_left.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098a285905282a092a8a28595a392a3a29382a093a890a8a285a94382a093a853a850a8a94384a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_9_gram1734_run0 : Option (Grid 11) := box17503_9_gram1734_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1734_run0_eq : (box17503_9_gram1733_left.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098a285905282a092a8a28595a392a3a29382a093a890a8a285a94382a093a853a850a8a94384a140a1a3814381a08150818031)) = box17503_9_gram1734_run0 := by decide +kernel

private def box17503_9_gram1734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1734_run0.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098a285905282a092a8a28595a392a3a29382a093a890a8a285a94382a093a853a850a8))).map Grid.toRows)
private def box17503_9_gram1734_run8 : Option (Grid 11) := box17503_9_gram1734_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1734_run8_eq : (box17503_9_gram1734_run0.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098a285905282a092a8a28595a392a3a29382a093a890a8a285a94382a093a853a850a8)) = box17503_9_gram1734_run8 := by decide +kernel

private def box17503_9_gram1734_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1734_run8.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098a285905282a092a8a28595a392a3a29382a0))).map Grid.toRows)
private def box17503_9_gram1734_run16 : Option (Grid 11) := box17503_9_gram1734_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1734_run16_eq : (box17503_9_gram1734_run8.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098a285905282a092a8a28595a392a3a29382a0)) = box17503_9_gram1734_run16 := by decide +kernel

private def box17503_9_gram1734_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1734_run16.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098a285))).map Grid.toRows)
private def box17503_9_gram1734_run24 : Option (Grid 11) := box17503_9_gram1734_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1734_run24_eq : (box17503_9_gram1734_run16.bind (run row17503Orientation.signs 8 0x8094905250a14081a041849092a84098a285)) = box17503_9_gram1734_run24 := by decide +kernel

private def box17503_9_gram1734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1734_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram1734_run32 : Option (Grid 11) := box17503_9_gram1734_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1734_run32_eq : (box17503_9_gram1734_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram1734_run32 := by decide +kernel

private theorem box17503_9_gram1734_run : box17503_9_gram1733_left.bind (run row17503Orientation.signs 33 0x8094905250a14081a041849092a84098a285905282a092a8a28595a392a3a29382a093a890a8a285a94382a093a853a850a8a94384a140a1a3814381a08150818031) = box17503_9_gram1734_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8094905250a14081a041849092a84098a285905282a092a8a28595a392a3a29382a093a890a8a285a94382a093a853a850a8a94384a140a1a3814381a08150818031 box17503_9_gram1734_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8094905250a14081a041849092a84098a285905282a092a8a28595a392a3a29382a093a890a8a285a94382a093a853a850a8 box17503_9_gram1734_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8094905250a14081a041849092a84098a285905282a092a8a28595a392a3a29382a0 box17503_9_gram1734_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905250a14081a041849092a84098a285 box17503_9_gram1734_run24_eq (box17503_9_gram1734_run32_eq))))

def box17503_9_gram1734 : Tree 11 := .close 33 0x8094905250a14081a041849092a84098a285905282a092a8a28595a392a3a29382a093a890a8a285a94382a093a853a850a8a94384a140a1a3814381a08150818031
private theorem box17503_9_gram1734_checked : box17503_9_gram1734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1733_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1734_run (by decide +kernel)

private def box17503_9_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1733_right.bind (run row17503Orientation.signs 8 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8a083a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_9_gram1735_run0 : Option (Grid 11) := box17503_9_gram1735_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1735_run0_eq : (box17503_9_gram1733_right.bind (run row17503Orientation.signs 8 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8a083a94384a1a3814381a08150818031)) = box17503_9_gram1735_run0 := by decide +kernel

private def box17503_9_gram1735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1735_run0.bind (run row17503Orientation.signs 8 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8))).map Grid.toRows)
private def box17503_9_gram1735_run8 : Option (Grid 11) := box17503_9_gram1735_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1735_run8_eq : (box17503_9_gram1735_run0.bind (run row17503Orientation.signs 8 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8)) = box17503_9_gram1735_run8 := by decide +kernel

private def box17503_9_gram1735_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1735_run8.bind (run row17503Orientation.signs 8 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a890a891a451a492a3a293a943954354a1))).map Grid.toRows)
private def box17503_9_gram1735_run16 : Option (Grid 11) := box17503_9_gram1735_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1735_run16_eq : (box17503_9_gram1735_run8.bind (run row17503Orientation.signs 8 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a890a891a451a492a3a293a943954354a1)) = box17503_9_gram1735_run16 := by decide +kernel

private def box17503_9_gram1735_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1735_run16.bind (run row17503Orientation.signs 8 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a8))).map Grid.toRows)
private def box17503_9_gram1735_run24 : Option (Grid 11) := box17503_9_gram1735_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1735_run24_eq : (box17503_9_gram1735_run16.bind (run row17503Orientation.signs 8 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a8)) = box17503_9_gram1735_run24 := by decide +kernel

private def box17503_9_gram1735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1735_run24.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091802150321050989285))).map Grid.toRows)
private def box17503_9_gram1735_run32 : Option (Grid 11) := box17503_9_gram1735_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1735_run32_eq : (box17503_9_gram1735_run24.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091802150321050989285)) = box17503_9_gram1735_run32 := by decide +kernel

private def box17503_9_gram1735_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1735_run32.bind (run row17503Orientation.signs 2 0xa932a391))).map Grid.toRows)
private def box17503_9_gram1735_run40 : Option (Grid 11) := box17503_9_gram1735_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1735_run40_eq : (box17503_9_gram1735_run32.bind (run row17503Orientation.signs 2 0xa932a391)) = box17503_9_gram1735_run40 := by decide +kernel

private theorem box17503_9_gram1735_run : box17503_9_gram1733_right.bind (run row17503Orientation.signs 42 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8a083a94384a1a3814381a08150818031) = box17503_9_gram1735_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8a083a94384a1a3814381a08150818031 box17503_9_gram1735_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8 box17503_9_gram1735_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a890a891a451a492a3a293a943954354a1 box17503_9_gram1735_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a8 box17503_9_gram1735_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa932a391a251a941329091802150321050989285 box17503_9_gram1735_run32_eq (box17503_9_gram1735_run40_eq)))))

def box17503_9_gram1735 : Tree 11 := .close 42 0xa932a391a251a94132909180215032105098928551a4905254a1503182a0215095a893a890a891a451a492a3a293a943954354a14381a251503193a853a891a851a850a8a083a94384a1a3814381a08150818031
private theorem box17503_9_gram1735_checked : box17503_9_gram1735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1733_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1735_run (by decide +kernel)

def box17503_9_gram1733 : Tree 11 := .split 15 0x93a851a454a1a251a941903191a451a454a1a94191a4a94191a851a8a381 1 8 (161932018082701) box17503_9_gram1734 box17503_9_gram1735
private theorem box17503_9_gram1733_checked : box17503_9_gram1733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1729_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1733_run box17503_9_gram1733_left_eq box17503_9_gram1733_right_eq box17503_9_gram1734_checked box17503_9_gram1735_checked

def box17503_9_gram1729 : Tree 11 := .split 7 0x84a554a1938191a451a454a1a031 8 10 (-35052199176745) box17503_9_gram1730 box17503_9_gram1733
private theorem box17503_9_gram1729_checked : box17503_9_gram1729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1728_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1729_run box17503_9_gram1729_left_eq box17503_9_gram1729_right_eq box17503_9_gram1730_checked box17503_9_gram1733_checked

private def box17503_9_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1728_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081a37193a851a487a37183a94354a193814381a371a94184a091a851a891a451a487a3718387a154a140a1a341a041a031))).map Grid.toRows)
private def box17503_9_gram1736_run0 : Option (Grid 11) := box17503_9_gram1736_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1736_run0_eq : (box17503_9_gram1728_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081a37193a851a487a37183a94354a193814381a371a94184a091a851a891a451a487a3718387a154a140a1a341a041a031)) = box17503_9_gram1736_run0 := by decide +kernel

private def box17503_9_gram1736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1736_run0.bind (run row17503Orientation.signs 8 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081a37193a851a487a37183a94354a193814381a371a94184a091a851a891a451a4))).map Grid.toRows)
private def box17503_9_gram1736_run8 : Option (Grid 11) := box17503_9_gram1736_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1736_run8_eq : (box17503_9_gram1736_run0.bind (run row17503Orientation.signs 8 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081a37193a851a487a37183a94354a193814381a371a94184a091a851a891a451a4)) = box17503_9_gram1736_run8 := by decide +kernel

private def box17503_9_gram1736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1736_run8.bind (run row17503Orientation.signs 8 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081a37193a851a487a37183a94354a19381))).map Grid.toRows)
private def box17503_9_gram1736_run16 : Option (Grid 11) := box17503_9_gram1736_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1736_run16_eq : (box17503_9_gram1736_run8.bind (run row17503Orientation.signs 8 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081a37193a851a487a37183a94354a19381)) = box17503_9_gram1736_run16 := by decide +kernel

private def box17503_9_gram1736_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1736_run16.bind (run row17503Orientation.signs 8 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081))).map Grid.toRows)
private def box17503_9_gram1736_run24 : Option (Grid 11) := box17503_9_gram1736_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1736_run24_eq : (box17503_9_gram1736_run16.bind (run row17503Orientation.signs 8 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081)) = box17503_9_gram1736_run24 := by decide +kernel

private def box17503_9_gram1736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1736_run24.bind (run row17503Orientation.signs 8 0xa25151a454a151a495a3a29354a193a853a891a4))).map Grid.toRows)
private def box17503_9_gram1736_run32 : Option (Grid 11) := box17503_9_gram1736_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1736_run32_eq : (box17503_9_gram1736_run24.bind (run row17503Orientation.signs 8 0xa25151a454a151a495a3a29354a193a853a891a4)) = box17503_9_gram1736_run32 := by decide +kernel

private def box17503_9_gram1736_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1736_run32.bind (run row17503Orientation.signs 2 0xa25151a4))).map Grid.toRows)
private def box17503_9_gram1736_run40 : Option (Grid 11) := box17503_9_gram1736_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1736_run40_eq : (box17503_9_gram1736_run32.bind (run row17503Orientation.signs 2 0xa25151a4)) = box17503_9_gram1736_run40 := by decide +kernel

private theorem box17503_9_gram1736_run : box17503_9_gram1728_right.bind (run row17503Orientation.signs 42 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081a37193a851a487a37183a94354a193814381a371a94184a091a851a891a451a487a3718387a154a140a1a341a041a031) = box17503_9_gram1736_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081a37193a851a487a37183a94354a193814381a371a94184a091a851a891a451a487a3718387a154a140a1a341a041a031 box17503_9_gram1736_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081a37193a851a487a37183a94354a193814381a371a94184a091a851a891a451a4 box17503_9_gram1736_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081a37193a851a487a37183a94354a19381 box17503_9_gram1736_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081 box17503_9_gram1736_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa25151a454a151a495a3a29354a193a853a891a4 box17503_9_gram1736_run32_eq (box17503_9_gram1736_run40_eq)))))

private def box17503_9_gram1736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1736_run40 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1736_left : Option (Grid 11) := box17503_9_gram1736_leftRows.map Grid.ofRows
private theorem box17503_9_gram1736_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1736_run40 0 0 8 10 (-35052199176745) false = box17503_9_gram1736_left := by decide +kernel

private def box17503_9_gram1736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1736_run40 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1736_right : Option (Grid 11) := box17503_9_gram1736_rightRows.map Grid.ofRows
private theorem box17503_9_gram1736_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1736_run40 0 0 8 10 (-35052199176745) true = box17503_9_gram1736_right := by decide +kernel

private def box17503_9_gram1737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1736_left.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5a285a293a943905254a14381a37192717251903182a0215097a895a875a851a850a8a285718387a184a140a1a08182a0))).map Grid.toRows)
private def box17503_9_gram1737_run0 : Option (Grid 11) := box17503_9_gram1737_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1737_run0_eq : (box17503_9_gram1736_left.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5a285a293a943905254a14381a37192717251903182a0215097a895a875a851a850a8a285718387a184a140a1a08182a0)) = box17503_9_gram1737_run0 := by decide +kernel

private def box17503_9_gram1737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1737_run0.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5a285a293a943905254a14381a37192717251903182a0215097a895a875a851a8))).map Grid.toRows)
private def box17503_9_gram1737_run8 : Option (Grid 11) := box17503_9_gram1737_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1737_run8_eq : (box17503_9_gram1737_run0.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5a285a293a943905254a14381a37192717251903182a0215097a895a875a851a8)) = box17503_9_gram1737_run8 := by decide +kernel

private def box17503_9_gram1737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1737_run8.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5a285a293a943905254a14381a3719271))).map Grid.toRows)
private def box17503_9_gram1737_run16 : Option (Grid 11) := box17503_9_gram1737_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1737_run16_eq : (box17503_9_gram1737_run8.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5a285a293a943905254a14381a3719271)) = box17503_9_gram1737_run16 := by decide +kernel

private def box17503_9_gram1737_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1737_run16.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5))).map Grid.toRows)
private def box17503_9_gram1737_run24 : Option (Grid 11) := box17503_9_gram1737_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1737_run24_eq : (box17503_9_gram1737_run16.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5)) = box17503_9_gram1737_run24 := by decide +kernel

private def box17503_9_gram1737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1737_run24.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a285a293a94390524381))).map Grid.toRows)
private def box17503_9_gram1737_run32 : Option (Grid 11) := box17503_9_gram1737_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1737_run32_eq : (box17503_9_gram1737_run24.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a285a293a94390524381)) = box17503_9_gram1737_run32 := by decide +kernel

private def box17503_9_gram1737_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1737_run32.bind (run row17503Orientation.signs 1 0x20a8))).map Grid.toRows)
private def box17503_9_gram1737_run40 : Option (Grid 11) := box17503_9_gram1737_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1737_run40_eq : (box17503_9_gram1737_run32.bind (run row17503Orientation.signs 1 0x20a8)) = box17503_9_gram1737_run40 := by decide +kernel

private theorem box17503_9_gram1737_run : box17503_9_gram1736_left.bind (run row17503Orientation.signs 41 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5a285a293a943905254a14381a37192717251903182a0215097a895a875a851a850a8a285718387a184a140a1a08182a0) = box17503_9_gram1737_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5a285a293a943905254a14381a37192717251903182a0215097a895a875a851a850a8a285718387a184a140a1a08182a0 box17503_9_gram1737_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5a285a293a943905254a14381a37192717251903182a0215097a895a875a851a8 box17503_9_gram1737_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5a285a293a943905254a14381a3719271 box17503_9_gram1737_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5 box17503_9_gram1737_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x20a8a298a09882a5a285a293a94390524381 box17503_9_gram1737_run32_eq (box17503_9_gram1737_run40_eq)))))

def box17503_9_gram1737 : Tree 11 := .close 41 0x20a8a298a09882a5a285a293a94390524381927182a08490321097a895a893a884a5a285a293a943905254a14381a37192717251903182a0215097a895a875a851a850a8a285718387a184a140a1a08182a0
private theorem box17503_9_gram1737_checked : box17503_9_gram1737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1736_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1737_run (by decide +kernel)

private def box17503_9_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1736_right.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941503182a09130928551a4a2937183905254a19271a25172519031503197a895a875a893a853a891a851a850a887a382a0))).map Grid.toRows)
private def box17503_9_gram1738_run0 : Option (Grid 11) := box17503_9_gram1738_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1738_run0_eq : (box17503_9_gram1736_right.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941503182a09130928551a4a2937183905254a19271a25172519031503197a895a875a893a853a891a851a850a887a382a0)) = box17503_9_gram1738_run0 := by decide +kernel

private def box17503_9_gram1738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1738_run0.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941503182a09130928551a4a2937183905254a19271a25172519031503197a895a8))).map Grid.toRows)
private def box17503_9_gram1738_run8 : Option (Grid 11) := box17503_9_gram1738_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1738_run8_eq : (box17503_9_gram1738_run0.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941503182a09130928551a4a2937183905254a19271a25172519031503197a895a8)) = box17503_9_gram1738_run8 := by decide +kernel

private def box17503_9_gram1738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1738_run8.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941503182a09130928551a4a29371839052))).map Grid.toRows)
private def box17503_9_gram1738_run16 : Option (Grid 11) := box17503_9_gram1738_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1738_run16_eq : (box17503_9_gram1738_run8.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941503182a09130928551a4a29371839052)) = box17503_9_gram1738_run16 := by decide +kernel

private def box17503_9_gram1738_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1738_run16.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941))).map Grid.toRows)
private def box17503_9_gram1738_run24 : Option (Grid 11) := box17503_9_gram1738_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1738_run24_eq : (box17503_9_gram1738_run16.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941)) = box17503_9_gram1738_run24 := by decide +kernel

private def box17503_9_gram1738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1738_run24.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5))).map Grid.toRows)
private def box17503_9_gram1738_run32 : Option (Grid 11) := box17503_9_gram1738_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1738_run32_eq : (box17503_9_gram1738_run24.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5)) = box17503_9_gram1738_run32 := by decide +kernel

private def box17503_9_gram1738_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1738_run32.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a94354a1a3914381))).map Grid.toRows)
private def box17503_9_gram1738_run40 : Option (Grid 11) := box17503_9_gram1738_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1738_run40_eq : (box17503_9_gram1738_run32.bind (run row17503Orientation.signs 8 0x321032a993a821a5a28551a4a293a94354a1a3914381)) = box17503_9_gram1738_run40 := by decide +kernel

private def box17503_9_gram1738_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1738_run40.bind (run row17503Orientation.signs 3 0x321032a993a8))).map Grid.toRows)
private def box17503_9_gram1738_run48 : Option (Grid 11) := box17503_9_gram1738_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1738_run48_eq : (box17503_9_gram1738_run40.bind (run row17503Orientation.signs 3 0x321032a993a8)) = box17503_9_gram1738_run48 := by decide +kernel

private theorem box17503_9_gram1738_run : box17503_9_gram1736_right.bind (run row17503Orientation.signs 51 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941503182a09130928551a4a2937183905254a19271a25172519031503197a895a875a893a853a891a851a850a887a382a0) = box17503_9_gram1738_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941503182a09130928551a4a2937183905254a19271a25172519031503197a895a875a893a853a891a851a850a887a382a0 box17503_9_gram1738_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941503182a09130928551a4a2937183905254a19271a25172519031503197a895a8 box17503_9_gram1738_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941503182a09130928551a4a29371839052 box17503_9_gram1738_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941 box17503_9_gram1738_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5 box17503_9_gram1738_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a993a821a5a28551a4a293a94354a1a3914381 box17503_9_gram1738_run40_eq (box17503_9_gram1738_run48_eq))))))

def box17503_9_gram1738 : Tree 11 := .close 51 0x321032a993a821a5a28551a4a293a94354a1a3914381a94182a08490913093a890a8a09884a5a28591a451a4a293905254a1a371a941503182a09130928551a4a2937183905254a19271a25172519031503197a895a875a893a853a891a851a850a887a382a0
private theorem box17503_9_gram1738_checked : box17503_9_gram1738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1736_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1738_run (by decide +kernel)

def box17503_9_gram1736 : Tree 11 := .split 42 0xa25151a454a151a495a3a29354a193a853a891a451a4a94354a1a37193a87183a9435081a37193a851a487a37183a94354a193814381a371a94184a091a851a891a451a487a3718387a154a140a1a341a041a031 8 10 (-35052199176745) box17503_9_gram1737 box17503_9_gram1738
private theorem box17503_9_gram1736_checked : box17503_9_gram1736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1728_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1736_run box17503_9_gram1736_left_eq box17503_9_gram1736_right_eq box17503_9_gram1737_checked box17503_9_gram1738_checked

def box17503_9_gram1728 : Tree 11 := .split 3 0x51a451a88031 1 10 (185942216481569) box17503_9_gram1729 box17503_9_gram1736
private theorem box17503_9_gram1728_checked : box17503_9_gram1728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1727_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1728_run box17503_9_gram1728_left_eq box17503_9_gram1728_right_eq box17503_9_gram1729_checked box17503_9_gram1736_checked

private def box17503_9_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1727_right.bind (run row17503Orientation.signs 5 0x51a454a151a454a151a4))).map Grid.toRows)
private def box17503_9_gram1739_run0 : Option (Grid 11) := box17503_9_gram1739_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1739_run0_eq : (box17503_9_gram1727_right.bind (run row17503Orientation.signs 5 0x51a454a151a454a151a4)) = box17503_9_gram1739_run0 := by decide +kernel

private theorem box17503_9_gram1739_run : box17503_9_gram1727_right.bind (run row17503Orientation.signs 5 0x51a454a151a454a151a4) = box17503_9_gram1739_run0 :=
  box17503_9_gram1739_run0_eq

private def box17503_9_gram1739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1739_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1739_left : Option (Grid 11) := box17503_9_gram1739_leftRows.map Grid.ofRows
private theorem box17503_9_gram1739_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1739_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1739_left := by decide +kernel

private def box17503_9_gram1739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1739_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1739_right : Option (Grid 11) := box17503_9_gram1739_rightRows.map Grid.ofRows
private theorem box17503_9_gram1739_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1739_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1739_right := by decide +kernel

private def box17503_9_gram1740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1739_left.bind (run row17503Orientation.signs 8 0x108551a454a151a851a4a15454a151a8))).map Grid.toRows)
private def box17503_9_gram1740_run0 : Option (Grid 11) := box17503_9_gram1740_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1740_run0_eq : (box17503_9_gram1739_left.bind (run row17503Orientation.signs 8 0x108551a454a151a851a4a15454a151a8)) = box17503_9_gram1740_run0 := by decide +kernel

private theorem box17503_9_gram1740_run : box17503_9_gram1739_left.bind (run row17503Orientation.signs 8 0x108551a454a151a851a4a15454a151a8) = box17503_9_gram1740_run0 :=
  box17503_9_gram1740_run0_eq

def box17503_9_gram1740 : Tree 11 := .close 8 0x108551a454a151a851a4a15454a151a8
private theorem box17503_9_gram1740_checked : box17503_9_gram1740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1739_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1740_run (by decide +kernel)

private def box17503_9_gram1741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1739_right.bind (run row17503Orientation.signs 8 0x108551a454a151a851a4a15454a151a851a454a1))).map Grid.toRows)
private def box17503_9_gram1741_run0 : Option (Grid 11) := box17503_9_gram1741_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1741_run0_eq : (box17503_9_gram1739_right.bind (run row17503Orientation.signs 8 0x108551a454a151a851a4a15454a151a851a454a1)) = box17503_9_gram1741_run0 := by decide +kernel

private def box17503_9_gram1741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1741_run0.bind (run row17503Orientation.signs 2 0x108551a4))).map Grid.toRows)
private def box17503_9_gram1741_run8 : Option (Grid 11) := box17503_9_gram1741_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1741_run8_eq : (box17503_9_gram1741_run0.bind (run row17503Orientation.signs 2 0x108551a4)) = box17503_9_gram1741_run8 := by decide +kernel

private theorem box17503_9_gram1741_run : box17503_9_gram1739_right.bind (run row17503Orientation.signs 10 0x108551a454a151a851a4a15454a151a851a454a1) = box17503_9_gram1741_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x108551a454a151a851a4a15454a151a851a454a1 box17503_9_gram1741_run0_eq (box17503_9_gram1741_run8_eq)

def box17503_9_gram1741 : Tree 11 := .close 10 0x108551a454a151a851a4a15454a151a851a454a1
private theorem box17503_9_gram1741_checked : box17503_9_gram1741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1739_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1741_run (by decide +kernel)

def box17503_9_gram1739 : Tree 11 := .split 5 0x51a454a151a454a151a4 8 10 (-35052199176745) box17503_9_gram1740 box17503_9_gram1741
private theorem box17503_9_gram1739_checked : box17503_9_gram1739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1727_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1739_run box17503_9_gram1739_left_eq box17503_9_gram1739_right_eq box17503_9_gram1740_checked box17503_9_gram1741_checked

def box17503_9_gram1727 : Tree 11 := .split 1 0x91a8 1 8 (174126806918569) box17503_9_gram1728 box17503_9_gram1739
private theorem box17503_9_gram1727_checked : box17503_9_gram1727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1726_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1727_run box17503_9_gram1727_left_eq box17503_9_gram1727_right_eq box17503_9_gram1728_checked box17503_9_gram1739_checked

private def box17503_9_gram1742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1726_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a4518353a8))).map Grid.toRows)
private def box17503_9_gram1742_run0 : Option (Grid 11) := box17503_9_gram1742_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1742_run0_eq : (box17503_9_gram1726_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a4518353a8)) = box17503_9_gram1742_run0 := by decide +kernel

private theorem box17503_9_gram1742_run : box17503_9_gram1726_right.bind (run row17503Orientation.signs 8 0x84a551a454a151a454a151a4518353a8) = box17503_9_gram1742_run0 :=
  box17503_9_gram1742_run0_eq

private def box17503_9_gram1742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1742_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram1742_left : Option (Grid 11) := box17503_9_gram1742_leftRows.map Grid.ofRows
private theorem box17503_9_gram1742_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1742_run0 0 0 1 8 (174126806918569) false = box17503_9_gram1742_left := by decide +kernel

private def box17503_9_gram1742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1742_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram1742_right : Option (Grid 11) := box17503_9_gram1742_rightRows.map Grid.ofRows
private theorem box17503_9_gram1742_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1742_run0 0 0 1 8 (174126806918569) true = box17503_9_gram1742_right := by decide +kernel

private def box17503_9_gram1743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1742_left.bind (run row17503Orientation.signs 8 0x91a491839381a94191a49183938143818031))).map Grid.toRows)
private def box17503_9_gram1743_run0 : Option (Grid 11) := box17503_9_gram1743_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1743_run0_eq : (box17503_9_gram1742_left.bind (run row17503Orientation.signs 8 0x91a491839381a94191a49183938143818031)) = box17503_9_gram1743_run0 := by decide +kernel

private def box17503_9_gram1743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1743_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_9_gram1743_run8 : Option (Grid 11) := box17503_9_gram1743_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1743_run8_eq : (box17503_9_gram1743_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_9_gram1743_run8 := by decide +kernel

private theorem box17503_9_gram1743_run : box17503_9_gram1742_left.bind (run row17503Orientation.signs 9 0x91a491839381a94191a49183938143818031) = box17503_9_gram1743_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a491839381a94191a49183938143818031 box17503_9_gram1743_run0_eq (box17503_9_gram1743_run8_eq)

private def box17503_9_gram1743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1743_run8 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram1743_left : Option (Grid 11) := box17503_9_gram1743_leftRows.map Grid.ofRows
private theorem box17503_9_gram1743_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1743_run8 0 0 1 10 (185942216481569) false = box17503_9_gram1743_left := by decide +kernel

private def box17503_9_gram1743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1743_run8 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram1743_right : Option (Grid 11) := box17503_9_gram1743_rightRows.map Grid.ofRows
private theorem box17503_9_gram1743_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1743_run8 0 0 1 10 (185942216481569) true = box17503_9_gram1743_right := by decide +kernel

private def box17503_9_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1743_left.bind (run row17503Orientation.signs 4 0x9041938191a4a371))).map Grid.toRows)
private def box17503_9_gram1744_run0 : Option (Grid 11) := box17503_9_gram1744_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1744_run0_eq : (box17503_9_gram1743_left.bind (run row17503Orientation.signs 4 0x9041938191a4a371)) = box17503_9_gram1744_run0 := by decide +kernel

private theorem box17503_9_gram1744_run : box17503_9_gram1743_left.bind (run row17503Orientation.signs 4 0x9041938191a4a371) = box17503_9_gram1744_run0 :=
  box17503_9_gram1744_run0_eq

private def box17503_9_gram1744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1744_run0 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1744_left : Option (Grid 11) := box17503_9_gram1744_leftRows.map Grid.ofRows
private theorem box17503_9_gram1744_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1744_run0 0 0 8 10 (-9903862959274) false = box17503_9_gram1744_left := by decide +kernel

private def box17503_9_gram1744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1744_run0 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1744_right : Option (Grid 11) := box17503_9_gram1744_rightRows.map Grid.ofRows
private theorem box17503_9_gram1744_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1744_run0 0 0 8 10 (-9903862959274) true = box17503_9_gram1744_right := by decide +kernel

private def box17503_9_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1744_left.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a941503191a451a454a1a94151a4918354a195a853a851a8))).map Grid.toRows)
private def box17503_9_gram1745_run0 : Option (Grid 11) := box17503_9_gram1745_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1745_run0_eq : (box17503_9_gram1744_left.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a941503191a451a454a1a94151a4918354a195a853a851a8)) = box17503_9_gram1745_run0 := by decide +kernel

private def box17503_9_gram1745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1745_run0.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a941503191a451a4))).map Grid.toRows)
private def box17503_9_gram1745_run8 : Option (Grid 11) := box17503_9_gram1745_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1745_run8_eq : (box17503_9_gram1745_run0.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a941503191a451a4)) = box17503_9_gram1745_run8 := by decide +kernel

private theorem box17503_9_gram1745_run : box17503_9_gram1744_left.bind (run row17503Orientation.signs 16 0x93a851a454a1a251a941503191a451a454a1a94151a4918354a195a853a851a8) = box17503_9_gram1745_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a851a454a1a251a941503191a451a454a1a94151a4918354a195a853a851a8 box17503_9_gram1745_run0_eq (box17503_9_gram1745_run8_eq)

private def box17503_9_gram1745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1745_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1745_left : Option (Grid 11) := box17503_9_gram1745_leftRows.map Grid.ofRows
private theorem box17503_9_gram1745_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1745_run8 0 0 1 8 (161932018082701) false = box17503_9_gram1745_left := by decide +kernel

private def box17503_9_gram1745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1745_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1745_right : Option (Grid 11) := box17503_9_gram1745_rightRows.map Grid.ofRows
private theorem box17503_9_gram1745_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1745_run8 0 0 1 8 (161932018082701) true = box17503_9_gram1745_right := by decide +kernel

private def box17503_9_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1745_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a28582a0a2859285a943954382a093a853a850a8a94384a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_9_gram1746_run0 : Option (Grid 11) := box17503_9_gram1746_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1746_run0_eq : (box17503_9_gram1745_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a28582a0a2859285a943954382a093a853a850a8a94384a140a1a3814381a08150818031)) = box17503_9_gram1746_run0 := by decide +kernel

private def box17503_9_gram1746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1746_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a28582a0a2859285a943954382a093a853a850a8))).map Grid.toRows)
private def box17503_9_gram1746_run8 : Option (Grid 11) := box17503_9_gram1746_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1746_run8_eq : (box17503_9_gram1746_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a28582a0a2859285a943954382a093a853a850a8)) = box17503_9_gram1746_run8 := by decide +kernel

private def box17503_9_gram1746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1746_run8.bind (run row17503Orientation.signs 6 0x84104098905292a8a28582a0))).map Grid.toRows)
private def box17503_9_gram1746_run16 : Option (Grid 11) := box17503_9_gram1746_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1746_run16_eq : (box17503_9_gram1746_run8.bind (run row17503Orientation.signs 6 0x84104098905292a8a28582a0)) = box17503_9_gram1746_run16 := by decide +kernel

private theorem box17503_9_gram1746_run : box17503_9_gram1745_left.bind (run row17503Orientation.signs 22 0x84104098905292a8a28582a0a2859285a943954382a093a853a850a8a94384a140a1a3814381a08150818031) = box17503_9_gram1746_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x84104098905292a8a28582a0a2859285a943954382a093a853a850a8a94384a140a1a3814381a08150818031 box17503_9_gram1746_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x84104098905292a8a28582a0a2859285a943954382a093a853a850a8 box17503_9_gram1746_run8_eq (box17503_9_gram1746_run16_eq))

def box17503_9_gram1746 : Tree 11 := .close 22 0x84104098905292a8a28582a0a2859285a943954382a093a853a850a8a94384a140a1a3814381a08150818031
private theorem box17503_9_gram1746_checked : box17503_9_gram1746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1745_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1746_run (by decide +kernel)

private def box17503_9_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1745_right.bind (run row17503Orientation.signs 8 0x905292a1a25195419180913021303210329492a3905250814351a25142512150321093a890a891a451a492a3a943954354a1a2515031215093a853a851a8a943a3814381a08150818031))).map Grid.toRows)
private def box17503_9_gram1747_run0 : Option (Grid 11) := box17503_9_gram1747_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1747_run0_eq : (box17503_9_gram1745_right.bind (run row17503Orientation.signs 8 0x905292a1a25195419180913021303210329492a3905250814351a25142512150321093a890a891a451a492a3a943954354a1a2515031215093a853a851a8a943a3814381a08150818031)) = box17503_9_gram1747_run0 := by decide +kernel

private def box17503_9_gram1747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1747_run0.bind (run row17503Orientation.signs 8 0x905292a1a25195419180913021303210329492a3905250814351a25142512150321093a890a891a451a492a3a943954354a1a2515031215093a8))).map Grid.toRows)
private def box17503_9_gram1747_run8 : Option (Grid 11) := box17503_9_gram1747_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1747_run8_eq : (box17503_9_gram1747_run0.bind (run row17503Orientation.signs 8 0x905292a1a25195419180913021303210329492a3905250814351a25142512150321093a890a891a451a492a3a943954354a1a2515031215093a8)) = box17503_9_gram1747_run8 := by decide +kernel

private def box17503_9_gram1747_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1747_run8.bind (run row17503Orientation.signs 8 0x905292a1a25195419180913021303210329492a3905250814351a25142512150321093a890a891a451a4))).map Grid.toRows)
private def box17503_9_gram1747_run16 : Option (Grid 11) := box17503_9_gram1747_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1747_run16_eq : (box17503_9_gram1747_run8.bind (run row17503Orientation.signs 8 0x905292a1a25195419180913021303210329492a3905250814351a25142512150321093a890a891a451a4)) = box17503_9_gram1747_run16 := by decide +kernel

private def box17503_9_gram1747_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1747_run16.bind (run row17503Orientation.signs 8 0x905292a1a25195419180913021303210329492a3905250814351))).map Grid.toRows)
private def box17503_9_gram1747_run24 : Option (Grid 11) := box17503_9_gram1747_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1747_run24_eq : (box17503_9_gram1747_run16.bind (run row17503Orientation.signs 8 0x905292a1a25195419180913021303210329492a3905250814351)) = box17503_9_gram1747_run24 := by decide +kernel

private def box17503_9_gram1747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1747_run24.bind (run row17503Orientation.signs 5 0x905292a1a25195419180))).map Grid.toRows)
private def box17503_9_gram1747_run32 : Option (Grid 11) := box17503_9_gram1747_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1747_run32_eq : (box17503_9_gram1747_run24.bind (run row17503Orientation.signs 5 0x905292a1a25195419180)) = box17503_9_gram1747_run32 := by decide +kernel

private theorem box17503_9_gram1747_run : box17503_9_gram1745_right.bind (run row17503Orientation.signs 37 0x905292a1a25195419180913021303210329492a3905250814351a25142512150321093a890a891a451a492a3a943954354a1a2515031215093a853a851a8a943a3814381a08150818031) = box17503_9_gram1747_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x905292a1a25195419180913021303210329492a3905250814351a25142512150321093a890a891a451a492a3a943954354a1a2515031215093a853a851a8a943a3814381a08150818031 box17503_9_gram1747_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x905292a1a25195419180913021303210329492a3905250814351a25142512150321093a890a891a451a492a3a943954354a1a2515031215093a8 box17503_9_gram1747_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x905292a1a25195419180913021303210329492a3905250814351a25142512150321093a890a891a451a4 box17503_9_gram1747_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a1a25195419180913021303210329492a3905250814351 box17503_9_gram1747_run24_eq (box17503_9_gram1747_run32_eq))))

def box17503_9_gram1747 : Tree 11 := .close 37 0x905292a1a25195419180913021303210329492a3905250814351a25142512150321093a890a891a451a492a3a943954354a1a2515031215093a853a851a8a943a3814381a08150818031
private theorem box17503_9_gram1747_checked : box17503_9_gram1747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1745_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1747_run (by decide +kernel)

def box17503_9_gram1745 : Tree 11 := .split 16 0x93a851a454a1a251a941503191a451a454a1a94151a4918354a195a853a851a8 1 8 (161932018082701) box17503_9_gram1746 box17503_9_gram1747
private theorem box17503_9_gram1745_checked : box17503_9_gram1745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1744_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1745_run box17503_9_gram1745_left_eq box17503_9_gram1745_right_eq box17503_9_gram1746_checked box17503_9_gram1747_checked

private def box17503_9_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1744_right.bind (run row17503Orientation.signs 8 0x54a1a2514251213051a4325454a1425193a851a454a1a94195a853a851a842a5a285918484a1))).map Grid.toRows)
private def box17503_9_gram1748_run0 : Option (Grid 11) := box17503_9_gram1748_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1748_run0_eq : (box17503_9_gram1744_right.bind (run row17503Orientation.signs 8 0x54a1a2514251213051a4325454a1425193a851a454a1a94195a853a851a842a5a285918484a1)) = box17503_9_gram1748_run0 := by decide +kernel

private def box17503_9_gram1748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1748_run0.bind (run row17503Orientation.signs 8 0x54a1a2514251213051a4325454a1425193a851a454a1))).map Grid.toRows)
private def box17503_9_gram1748_run8 : Option (Grid 11) := box17503_9_gram1748_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1748_run8_eq : (box17503_9_gram1748_run0.bind (run row17503Orientation.signs 8 0x54a1a2514251213051a4325454a1425193a851a454a1)) = box17503_9_gram1748_run8 := by decide +kernel

private def box17503_9_gram1748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1748_run8.bind (run row17503Orientation.signs 3 0x54a1a2514251))).map Grid.toRows)
private def box17503_9_gram1748_run16 : Option (Grid 11) := box17503_9_gram1748_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1748_run16_eq : (box17503_9_gram1748_run8.bind (run row17503Orientation.signs 3 0x54a1a2514251)) = box17503_9_gram1748_run16 := by decide +kernel

private theorem box17503_9_gram1748_run : box17503_9_gram1744_right.bind (run row17503Orientation.signs 19 0x54a1a2514251213051a4325454a1425193a851a454a1a94195a853a851a842a5a285918484a1) = box17503_9_gram1748_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x54a1a2514251213051a4325454a1425193a851a454a1a94195a853a851a842a5a285918484a1 box17503_9_gram1748_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x54a1a2514251213051a4325454a1425193a851a454a1 box17503_9_gram1748_run8_eq (box17503_9_gram1748_run16_eq))

private def box17503_9_gram1748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1748_run16 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1748_left : Option (Grid 11) := box17503_9_gram1748_leftRows.map Grid.ofRows
private theorem box17503_9_gram1748_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1748_run16 0 0 1 8 (161932018082701) false = box17503_9_gram1748_left := by decide +kernel

private def box17503_9_gram1748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1748_run16 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1748_right : Option (Grid 11) := box17503_9_gram1748_rightRows.map Grid.ofRows
private theorem box17503_9_gram1748_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1748_run16 0 0 1 8 (161932018082701) true = box17503_9_gram1748_right := by decide +kernel

private def box17503_9_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1748_left.bind (run row17503Orientation.signs 8 0x3120329492a3219391834381a251425132a0215093a891a851a850a83254a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_9_gram1749_run0 : Option (Grid 11) := box17503_9_gram1749_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1749_run0_eq : (box17503_9_gram1748_left.bind (run row17503Orientation.signs 8 0x3120329492a3219391834381a251425132a0215093a891a851a850a83254a94384a1a3814381a08150818031)) = box17503_9_gram1749_run0 := by decide +kernel

private def box17503_9_gram1749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1749_run0.bind (run row17503Orientation.signs 8 0x3120329492a3219391834381a251425132a0215093a891a851a850a8))).map Grid.toRows)
private def box17503_9_gram1749_run8 : Option (Grid 11) := box17503_9_gram1749_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1749_run8_eq : (box17503_9_gram1749_run0.bind (run row17503Orientation.signs 8 0x3120329492a3219391834381a251425132a0215093a891a851a850a8)) = box17503_9_gram1749_run8 := by decide +kernel

private def box17503_9_gram1749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1749_run8.bind (run row17503Orientation.signs 6 0x3120329492a3219391834381))).map Grid.toRows)
private def box17503_9_gram1749_run16 : Option (Grid 11) := box17503_9_gram1749_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1749_run16_eq : (box17503_9_gram1749_run8.bind (run row17503Orientation.signs 6 0x3120329492a3219391834381)) = box17503_9_gram1749_run16 := by decide +kernel

private theorem box17503_9_gram1749_run : box17503_9_gram1748_left.bind (run row17503Orientation.signs 22 0x3120329492a3219391834381a251425132a0215093a891a851a850a83254a94384a1a3814381a08150818031) = box17503_9_gram1749_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x3120329492a3219391834381a251425132a0215093a891a851a850a83254a94384a1a3814381a08150818031 box17503_9_gram1749_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x3120329492a3219391834381a251425132a0215093a891a851a850a8 box17503_9_gram1749_run8_eq (box17503_9_gram1749_run16_eq))

def box17503_9_gram1749 : Tree 11 := .close 22 0x3120329492a3219391834381a251425132a0215093a891a851a850a83254a94384a1a3814381a08150818031
private theorem box17503_9_gram1749_checked : box17503_9_gram1749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1748_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1749_run (by decide +kernel)

private def box17503_9_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1748_right.bind (run row17503Orientation.signs 8 0x905292519231215091a890a850a8a9439543a38153814381a08150818031))).map Grid.toRows)
private def box17503_9_gram1750_run0 : Option (Grid 11) := box17503_9_gram1750_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1750_run0_eq : (box17503_9_gram1748_right.bind (run row17503Orientation.signs 8 0x905292519231215091a890a850a8a9439543a38153814381a08150818031)) = box17503_9_gram1750_run0 := by decide +kernel

private def box17503_9_gram1750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1750_run0.bind (run row17503Orientation.signs 7 0x905292519231215091a890a850a8))).map Grid.toRows)
private def box17503_9_gram1750_run8 : Option (Grid 11) := box17503_9_gram1750_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1750_run8_eq : (box17503_9_gram1750_run0.bind (run row17503Orientation.signs 7 0x905292519231215091a890a850a8)) = box17503_9_gram1750_run8 := by decide +kernel

private theorem box17503_9_gram1750_run : box17503_9_gram1748_right.bind (run row17503Orientation.signs 15 0x905292519231215091a890a850a8a9439543a38153814381a08150818031) = box17503_9_gram1750_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x905292519231215091a890a850a8a9439543a38153814381a08150818031 box17503_9_gram1750_run0_eq (box17503_9_gram1750_run8_eq)

def box17503_9_gram1750 : Tree 11 := .close 15 0x905292519231215091a890a850a8a9439543a38153814381a08150818031
private theorem box17503_9_gram1750_checked : box17503_9_gram1750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1748_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1750_run (by decide +kernel)

def box17503_9_gram1748 : Tree 11 := .split 19 0x54a1a2514251213051a4325454a1425193a851a454a1a94195a853a851a842a5a285918484a1 1 8 (161932018082701) box17503_9_gram1749 box17503_9_gram1750
private theorem box17503_9_gram1748_checked : box17503_9_gram1748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1744_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1748_run box17503_9_gram1748_left_eq box17503_9_gram1748_right_eq box17503_9_gram1749_checked box17503_9_gram1750_checked

def box17503_9_gram1744 : Tree 11 := .split 4 0x9041938191a4a371 8 10 (-9903862959274) box17503_9_gram1745 box17503_9_gram1748
private theorem box17503_9_gram1744_checked : box17503_9_gram1744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1743_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1744_run box17503_9_gram1744_left_eq box17503_9_gram1744_right_eq box17503_9_gram1745_checked box17503_9_gram1748_checked

private def box17503_9_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1743_right.bind (run row17503Orientation.signs 8 0x51a4a94393a854a1a9419031a31091a451a4918387a154a19381a941a041a031))).map Grid.toRows)
private def box17503_9_gram1751_run0 : Option (Grid 11) := box17503_9_gram1751_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1751_run0_eq : (box17503_9_gram1743_right.bind (run row17503Orientation.signs 8 0x51a4a94393a854a1a9419031a31091a451a4918387a154a19381a941a041a031)) = box17503_9_gram1751_run0 := by decide +kernel

private def box17503_9_gram1751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1751_run0.bind (run row17503Orientation.signs 8 0x51a4a94393a854a1a9419031a31091a4))).map Grid.toRows)
private def box17503_9_gram1751_run8 : Option (Grid 11) := box17503_9_gram1751_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1751_run8_eq : (box17503_9_gram1751_run0.bind (run row17503Orientation.signs 8 0x51a4a94393a854a1a9419031a31091a4)) = box17503_9_gram1751_run8 := by decide +kernel

private theorem box17503_9_gram1751_run : box17503_9_gram1743_right.bind (run row17503Orientation.signs 16 0x51a4a94393a854a1a9419031a31091a451a4918387a154a19381a941a041a031) = box17503_9_gram1751_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x51a4a94393a854a1a9419031a31091a451a4918387a154a19381a941a041a031 box17503_9_gram1751_run0_eq (box17503_9_gram1751_run8_eq)

private def box17503_9_gram1751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1751_run8 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1751_left : Option (Grid 11) := box17503_9_gram1751_leftRows.map Grid.ofRows
private theorem box17503_9_gram1751_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1751_run8 0 0 8 10 (-9903862959274) false = box17503_9_gram1751_left := by decide +kernel

private def box17503_9_gram1751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1751_run8 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1751_right : Option (Grid 11) := box17503_9_gram1751_rightRows.map Grid.ofRows
private theorem box17503_9_gram1751_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1751_run8 0 0 8 10 (-9903862959274) true = box17503_9_gram1751_right := by decide +kernel

private def box17503_9_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1751_left.bind (run row17503Orientation.signs 8 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4718354a1215093a851a487a3a94354a15081a371503151a4718354a151a487a354a195a893a853a851a851a487a154a1))).map Grid.toRows)
private def box17503_9_gram1752_run0 : Option (Grid 11) := box17503_9_gram1752_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1752_run0_eq : (box17503_9_gram1751_left.bind (run row17503Orientation.signs 8 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4718354a1215093a851a487a3a94354a15081a371503151a4718354a151a487a354a195a893a853a851a851a487a154a1)) = box17503_9_gram1752_run0 := by decide +kernel

private def box17503_9_gram1752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1752_run0.bind (run row17503Orientation.signs 8 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4718354a1215093a851a487a3a94354a15081a371503151a4718354a151a487a3))).map Grid.toRows)
private def box17503_9_gram1752_run8 : Option (Grid 11) := box17503_9_gram1752_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1752_run8_eq : (box17503_9_gram1752_run0.bind (run row17503Orientation.signs 8 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4718354a1215093a851a487a3a94354a15081a371503151a4718354a151a487a3)) = box17503_9_gram1752_run8 := by decide +kernel

private def box17503_9_gram1752_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1752_run8.bind (run row17503Orientation.signs 8 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4718354a1215093a851a487a3a94354a1))).map Grid.toRows)
private def box17503_9_gram1752_run16 : Option (Grid 11) := box17503_9_gram1752_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1752_run16_eq : (box17503_9_gram1752_run8.bind (run row17503Orientation.signs 8 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4718354a1215093a851a487a3a94354a1)) = box17503_9_gram1752_run16 := by decide +kernel

private def box17503_9_gram1752_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1752_run16.bind (run row17503Orientation.signs 8 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4))).map Grid.toRows)
private def box17503_9_gram1752_run24 : Option (Grid 11) := box17503_9_gram1752_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1752_run24_eq : (box17503_9_gram1752_run16.bind (run row17503Orientation.signs 8 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4)) = box17503_9_gram1752_run24 := by decide +kernel

private def box17503_9_gram1752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1752_run24.bind (run row17503Orientation.signs 8 0x95a392a3321051a4a25442514051215093a853a842a5))).map Grid.toRows)
private def box17503_9_gram1752_run32 : Option (Grid 11) := box17503_9_gram1752_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1752_run32_eq : (box17503_9_gram1752_run24.bind (run row17503Orientation.signs 8 0x95a392a3321051a4a25442514051215093a853a842a5)) = box17503_9_gram1752_run32 := by decide +kernel

private def box17503_9_gram1752_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1752_run32.bind (run row17503Orientation.signs 3 0x95a392a33210))).map Grid.toRows)
private def box17503_9_gram1752_run40 : Option (Grid 11) := box17503_9_gram1752_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1752_run40_eq : (box17503_9_gram1752_run32.bind (run row17503Orientation.signs 3 0x95a392a33210)) = box17503_9_gram1752_run40 := by decide +kernel

private theorem box17503_9_gram1752_run : box17503_9_gram1751_left.bind (run row17503Orientation.signs 43 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4718354a1215093a851a487a3a94354a15081a371503151a4718354a151a487a354a195a893a853a851a851a487a154a1) = box17503_9_gram1752_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4718354a1215093a851a487a3a94354a15081a371503151a4718354a151a487a354a195a893a853a851a851a487a154a1 box17503_9_gram1752_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4718354a1215093a851a487a3a94354a15081a371503151a4718354a151a487a3 box17503_9_gram1752_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4718354a1215093a851a487a3a94354a1 box17503_9_gram1752_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4 box17503_9_gram1752_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x95a392a3321051a4a25442514051215093a853a842a5 box17503_9_gram1752_run32_eq (box17503_9_gram1752_run40_eq)))))

private def box17503_9_gram1752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1752_run40 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1752_left : Option (Grid 11) := box17503_9_gram1752_leftRows.map Grid.ofRows
private theorem box17503_9_gram1752_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1752_run40 0 0 1 8 (161932018082701) false = box17503_9_gram1752_left := by decide +kernel

private def box17503_9_gram1752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1752_run40 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1752_right : Option (Grid 11) := box17503_9_gram1752_rightRows.map Grid.ofRows
private theorem box17503_9_gram1752_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1752_run40 0 0 1 8 (161932018082701) true = box17503_9_gram1752_right := by decide +kernel

private def box17503_9_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1752_left.bind (run row17503Orientation.signs 8 0x409343929052438140814251954150318490329091802150321093a851a890a842a521a592a3a293a083a943905284a1a381438150818031))).map Grid.toRows)
private def box17503_9_gram1753_run0 : Option (Grid 11) := box17503_9_gram1753_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1753_run0_eq : (box17503_9_gram1752_left.bind (run row17503Orientation.signs 8 0x409343929052438140814251954150318490329091802150321093a851a890a842a521a592a3a293a083a943905284a1a381438150818031)) = box17503_9_gram1753_run0 := by decide +kernel

private def box17503_9_gram1753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1753_run0.bind (run row17503Orientation.signs 8 0x409343929052438140814251954150318490329091802150321093a851a890a842a521a592a3a293))).map Grid.toRows)
private def box17503_9_gram1753_run8 : Option (Grid 11) := box17503_9_gram1753_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1753_run8_eq : (box17503_9_gram1753_run0.bind (run row17503Orientation.signs 8 0x409343929052438140814251954150318490329091802150321093a851a890a842a521a592a3a293)) = box17503_9_gram1753_run8 := by decide +kernel

private def box17503_9_gram1753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1753_run8.bind (run row17503Orientation.signs 8 0x409343929052438140814251954150318490329091802150))).map Grid.toRows)
private def box17503_9_gram1753_run16 : Option (Grid 11) := box17503_9_gram1753_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1753_run16_eq : (box17503_9_gram1753_run8.bind (run row17503Orientation.signs 8 0x409343929052438140814251954150318490329091802150)) = box17503_9_gram1753_run16 := by decide +kernel

private def box17503_9_gram1753_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1753_run16.bind (run row17503Orientation.signs 4 0x4093439290524381))).map Grid.toRows)
private def box17503_9_gram1753_run24 : Option (Grid 11) := box17503_9_gram1753_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1753_run24_eq : (box17503_9_gram1753_run16.bind (run row17503Orientation.signs 4 0x4093439290524381)) = box17503_9_gram1753_run24 := by decide +kernel

private theorem box17503_9_gram1753_run : box17503_9_gram1752_left.bind (run row17503Orientation.signs 28 0x409343929052438140814251954150318490329091802150321093a851a890a842a521a592a3a293a083a943905284a1a381438150818031) = box17503_9_gram1753_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x409343929052438140814251954150318490329091802150321093a851a890a842a521a592a3a293a083a943905284a1a381438150818031 box17503_9_gram1753_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x409343929052438140814251954150318490329091802150321093a851a890a842a521a592a3a293 box17503_9_gram1753_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x409343929052438140814251954150318490329091802150 box17503_9_gram1753_run16_eq (box17503_9_gram1753_run24_eq)))

def box17503_9_gram1753 : Tree 11 := .close 28 0x409343929052438140814251954150318490329091802150321093a851a890a842a521a592a3a293a083a943905284a1a381438150818031
private theorem box17503_9_gram1753_checked : box17503_9_gram1753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1752_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1753_run (by decide +kernel)

private def box17503_9_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1752_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_9_gram1754_run0 : Option (Grid 11) := box17503_9_gram1754_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1754_run0_eq : (box17503_9_gram1752_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_9_gram1754_run0 := by decide +kernel

private theorem box17503_9_gram1754_run : box17503_9_gram1752_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_9_gram1754_run0 :=
  box17503_9_gram1754_run0_eq

def box17503_9_gram1754 : Tree 11 := .close 1 0x8051
private theorem box17503_9_gram1754_checked : box17503_9_gram1754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1752_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1754_run (by decide +kernel)

def box17503_9_gram1752 : Tree 11 := .split 43 0x95a392a3321051a4a25442514051215093a853a842a5a293a94354a15081a3715031321051a4718354a1215093a851a487a3a94354a15081a371503151a4718354a151a487a354a195a893a853a851a851a487a154a1 1 8 (161932018082701) box17503_9_gram1753 box17503_9_gram1754
private theorem box17503_9_gram1752_checked : box17503_9_gram1752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1751_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1752_run box17503_9_gram1752_left_eq box17503_9_gram1752_right_eq box17503_9_gram1753_checked box17503_9_gram1754_checked

private def box17503_9_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1751_right.bind (run row17503Orientation.signs 8 0x4093906243514051503193a851a851a4a154605492a3a94354a16571a2513251405150312150a31075a893a853a851a890a850a887a3a0835081))).map Grid.toRows)
private def box17503_9_gram1755_run0 : Option (Grid 11) := box17503_9_gram1755_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1755_run0_eq : (box17503_9_gram1751_right.bind (run row17503Orientation.signs 8 0x4093906243514051503193a851a851a4a154605492a3a94354a16571a2513251405150312150a31075a893a853a851a890a850a887a3a0835081)) = box17503_9_gram1755_run0 := by decide +kernel

private def box17503_9_gram1755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1755_run0.bind (run row17503Orientation.signs 8 0x4093906243514051503193a851a851a4a154605492a3a94354a16571a2513251405150312150a31075a8))).map Grid.toRows)
private def box17503_9_gram1755_run8 : Option (Grid 11) := box17503_9_gram1755_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1755_run8_eq : (box17503_9_gram1755_run0.bind (run row17503Orientation.signs 8 0x4093906243514051503193a851a851a4a154605492a3a94354a16571a2513251405150312150a31075a8)) = box17503_9_gram1755_run8 := by decide +kernel

private def box17503_9_gram1755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1755_run8.bind (run row17503Orientation.signs 8 0x4093906243514051503193a851a851a4a154605492a3a94354a1))).map Grid.toRows)
private def box17503_9_gram1755_run16 : Option (Grid 11) := box17503_9_gram1755_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1755_run16_eq : (box17503_9_gram1755_run8.bind (run row17503Orientation.signs 8 0x4093906243514051503193a851a851a4a154605492a3a94354a1)) = box17503_9_gram1755_run16 := by decide +kernel

private def box17503_9_gram1755_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1755_run16.bind (run row17503Orientation.signs 5 0x40939062435140515031))).map Grid.toRows)
private def box17503_9_gram1755_run24 : Option (Grid 11) := box17503_9_gram1755_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1755_run24_eq : (box17503_9_gram1755_run16.bind (run row17503Orientation.signs 5 0x40939062435140515031)) = box17503_9_gram1755_run24 := by decide +kernel

private theorem box17503_9_gram1755_run : box17503_9_gram1751_right.bind (run row17503Orientation.signs 29 0x4093906243514051503193a851a851a4a154605492a3a94354a16571a2513251405150312150a31075a893a853a851a890a850a887a3a0835081) = box17503_9_gram1755_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x4093906243514051503193a851a851a4a154605492a3a94354a16571a2513251405150312150a31075a893a853a851a890a850a887a3a0835081 box17503_9_gram1755_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x4093906243514051503193a851a851a4a154605492a3a94354a16571a2513251405150312150a31075a8 box17503_9_gram1755_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x4093906243514051503193a851a851a4a154605492a3a94354a1 box17503_9_gram1755_run16_eq (box17503_9_gram1755_run24_eq)))

def box17503_9_gram1755 : Tree 11 := .close 29 0x4093906243514051503193a851a851a4a154605492a3a94354a16571a2513251405150312150a31075a893a853a851a890a850a887a3a0835081
private theorem box17503_9_gram1755_checked : box17503_9_gram1755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1751_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1755_run (by decide +kernel)

def box17503_9_gram1751 : Tree 11 := .split 16 0x51a4a94393a854a1a9419031a31091a451a4918387a154a19381a941a041a031 8 10 (-9903862959274) box17503_9_gram1752 box17503_9_gram1755
private theorem box17503_9_gram1751_checked : box17503_9_gram1751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1743_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1751_run box17503_9_gram1751_left_eq box17503_9_gram1751_right_eq box17503_9_gram1752_checked box17503_9_gram1755_checked

def box17503_9_gram1743 : Tree 11 := .split 9 0x91a491839381a94191a49183938143818031 1 10 (185942216481569) box17503_9_gram1744 box17503_9_gram1751
private theorem box17503_9_gram1743_checked : box17503_9_gram1743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1742_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1743_run box17503_9_gram1743_left_eq box17503_9_gram1743_right_eq box17503_9_gram1744_checked box17503_9_gram1751_checked

private def box17503_9_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1742_right.bind (run row17503Orientation.signs 8 0x108551a454a151a4a154518354a1538151835381))).map Grid.toRows)
private def box17503_9_gram1756_run0 : Option (Grid 11) := box17503_9_gram1756_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1756_run0_eq : (box17503_9_gram1742_right.bind (run row17503Orientation.signs 8 0x108551a454a151a4a154518354a1538151835381)) = box17503_9_gram1756_run0 := by decide +kernel

private def box17503_9_gram1756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1756_run0.bind (run row17503Orientation.signs 2 0x108551a4))).map Grid.toRows)
private def box17503_9_gram1756_run8 : Option (Grid 11) := box17503_9_gram1756_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1756_run8_eq : (box17503_9_gram1756_run0.bind (run row17503Orientation.signs 2 0x108551a4)) = box17503_9_gram1756_run8 := by decide +kernel

private theorem box17503_9_gram1756_run : box17503_9_gram1742_right.bind (run row17503Orientation.signs 10 0x108551a454a151a4a154518354a1538151835381) = box17503_9_gram1756_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x108551a454a151a4a154518354a1538151835381 box17503_9_gram1756_run0_eq (box17503_9_gram1756_run8_eq)

def box17503_9_gram1756 : Tree 11 := .close 10 0x108551a454a151a4a154518354a1538151835381
private theorem box17503_9_gram1756_checked : box17503_9_gram1756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1742_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1756_run (by decide +kernel)

def box17503_9_gram1742 : Tree 11 := .split 8 0x84a551a454a151a454a151a4518353a8 1 8 (174126806918569) box17503_9_gram1743 box17503_9_gram1756
private theorem box17503_9_gram1742_checked : box17503_9_gram1742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1726_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1742_run box17503_9_gram1742_left_eq box17503_9_gram1742_right_eq box17503_9_gram1743_checked box17503_9_gram1756_checked

def box17503_9_gram1726 : Tree 11 := .split 1 0xa041 8 10 (-22478031068009) box17503_9_gram1727 box17503_9_gram1742
theorem box17503_9_gram1726_checked : box17503_9_gram1726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1656_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1726_run box17503_9_gram1726_left_eq box17503_9_gram1726_right_eq box17503_9_gram1727_checked box17503_9_gram1742_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
