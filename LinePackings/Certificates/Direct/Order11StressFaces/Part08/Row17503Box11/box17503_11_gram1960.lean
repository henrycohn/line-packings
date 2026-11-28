module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1940_right.bind (run row17503Orientation.signs 2 0x938191a8))).map Grid.toRows)
private def box17503_11_gram1960_run0 : Option (Grid 11) := box17503_11_gram1960_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1960_run0_eq : (box17503_11_gram1940_right.bind (run row17503Orientation.signs 2 0x938191a8)) = box17503_11_gram1960_run0 := by decide +kernel

private theorem box17503_11_gram1960_run : box17503_11_gram1940_right.bind (run row17503Orientation.signs 2 0x938191a8) = box17503_11_gram1960_run0 :=
  box17503_11_gram1960_run0_eq

private def box17503_11_gram1960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1960_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1960_left : Option (Grid 11) := box17503_11_gram1960_leftRows.map Grid.ofRows
private theorem box17503_11_gram1960_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1960_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1960_left := by decide +kernel

private def box17503_11_gram1960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1960_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1960_right : Option (Grid 11) := box17503_11_gram1960_rightRows.map Grid.ofRows
private theorem box17503_11_gram1960_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1960_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1960_right := by decide +kernel

private theorem box17503_11_gram1961_run : box17503_11_gram1960_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1960_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1960_left

private def box17503_11_gram1961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1960_left 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1961_left : Option (Grid 11) := box17503_11_gram1961_leftRows.map Grid.ofRows
private theorem box17503_11_gram1961_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1960_left 0 0 8 10 (-37184014893588) false = box17503_11_gram1961_left := by decide +kernel

private def box17503_11_gram1961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1960_left 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1961_right : Option (Grid 11) := box17503_11_gram1961_rightRows.map Grid.ofRows
private theorem box17503_11_gram1961_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1960_left 0 0 8 10 (-37184014893588) true = box17503_11_gram1961_right := by decide +kernel

private def box17503_11_gram1962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1961_left.bind (run row17503Orientation.signs 8 0x93a884a554a1a94191a451a454a151a453a891a851a884a1))).map Grid.toRows)
private def box17503_11_gram1962_run0 : Option (Grid 11) := box17503_11_gram1962_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1962_run0_eq : (box17503_11_gram1961_left.bind (run row17503Orientation.signs 8 0x93a884a554a1a94191a451a454a151a453a891a851a884a1)) = box17503_11_gram1962_run0 := by decide +kernel

private def box17503_11_gram1962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1962_run0.bind (run row17503Orientation.signs 4 0x93a884a554a1a941))).map Grid.toRows)
private def box17503_11_gram1962_run8 : Option (Grid 11) := box17503_11_gram1962_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1962_run8_eq : (box17503_11_gram1962_run0.bind (run row17503Orientation.signs 4 0x93a884a554a1a941)) = box17503_11_gram1962_run8 := by decide +kernel

private theorem box17503_11_gram1962_run : box17503_11_gram1961_left.bind (run row17503Orientation.signs 12 0x93a884a554a1a94191a451a454a151a453a891a851a884a1) = box17503_11_gram1962_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a884a554a1a94191a451a454a151a453a891a851a884a1 box17503_11_gram1962_run0_eq (box17503_11_gram1962_run8_eq)

private def box17503_11_gram1962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1962_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1962_left : Option (Grid 11) := box17503_11_gram1962_leftRows.map Grid.ofRows
private theorem box17503_11_gram1962_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1962_run8 0 0 1 8 (187267179800668) false = box17503_11_gram1962_left := by decide +kernel

private def box17503_11_gram1962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1962_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1962_right : Option (Grid 11) := box17503_11_gram1962_rightRows.map Grid.ofRows
private theorem box17503_11_gram1962_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1962_run8 0 0 1 8 (187267179800668) true = box17503_11_gram1962_right := by decide +kernel

private def box17503_11_gram1963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1962_left.bind (run row17503Orientation.signs 8 0xa2858295928551a495a893a882a5a9434381a251903193a8a943954384a1a381438150818031))).map Grid.toRows)
private def box17503_11_gram1963_run0 : Option (Grid 11) := box17503_11_gram1963_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1963_run0_eq : (box17503_11_gram1962_left.bind (run row17503Orientation.signs 8 0xa2858295928551a495a893a882a5a9434381a251903193a8a943954384a1a381438150818031)) = box17503_11_gram1963_run0 := by decide +kernel

private def box17503_11_gram1963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1963_run0.bind (run row17503Orientation.signs 8 0xa2858295928551a495a893a882a5a9434381a2519031))).map Grid.toRows)
private def box17503_11_gram1963_run8 : Option (Grid 11) := box17503_11_gram1963_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1963_run8_eq : (box17503_11_gram1963_run0.bind (run row17503Orientation.signs 8 0xa2858295928551a495a893a882a5a9434381a2519031)) = box17503_11_gram1963_run8 := by decide +kernel

private def box17503_11_gram1963_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1963_run8.bind (run row17503Orientation.signs 3 0xa28582959285))).map Grid.toRows)
private def box17503_11_gram1963_run16 : Option (Grid 11) := box17503_11_gram1963_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1963_run16_eq : (box17503_11_gram1963_run8.bind (run row17503Orientation.signs 3 0xa28582959285)) = box17503_11_gram1963_run16 := by decide +kernel

private theorem box17503_11_gram1963_run : box17503_11_gram1962_left.bind (run row17503Orientation.signs 19 0xa2858295928551a495a893a882a5a9434381a251903193a8a943954384a1a381438150818031) = box17503_11_gram1963_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa2858295928551a495a893a882a5a9434381a251903193a8a943954384a1a381438150818031 box17503_11_gram1963_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa2858295928551a495a893a882a5a9434381a2519031 box17503_11_gram1963_run8_eq (box17503_11_gram1963_run16_eq))

private def box17503_11_gram1963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1963_run16 0 0 1 10 (155709010922258) false).map Grid.toRows)
private def box17503_11_gram1963_left : Option (Grid 11) := box17503_11_gram1963_leftRows.map Grid.ofRows
private theorem box17503_11_gram1963_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1963_run16 0 0 1 10 (155709010922258) false = box17503_11_gram1963_left := by decide +kernel

private def box17503_11_gram1963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1963_run16 0 0 1 10 (155709010922258) true).map Grid.toRows)
private def box17503_11_gram1963_right : Option (Grid 11) := box17503_11_gram1963_rightRows.map Grid.ofRows
private theorem box17503_11_gram1963_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1963_run16 0 0 1 10 (155709010922258) true = box17503_11_gram1963_right := by decide +kernel

private def box17503_11_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1963_left.bind (run row17503Orientation.signs 8 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a882959285a9435043905254a14381503182a095a893a853a892a851a850a882a551a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1964_run0 : Option (Grid 11) := box17503_11_gram1964_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1964_run0_eq : (box17503_11_gram1963_left.bind (run row17503Orientation.signs 8 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a882959285a9435043905254a14381503182a095a893a853a892a851a850a882a551a4a94384a154a140a1a381a081a251)) = box17503_11_gram1964_run0 := by decide +kernel

private def box17503_11_gram1964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1964_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a882959285a9435043905254a14381503182a095a893a853a892a851a850a882a5))).map Grid.toRows)
private def box17503_11_gram1964_run8 : Option (Grid 11) := box17503_11_gram1964_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1964_run8_eq : (box17503_11_gram1964_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a882959285a9435043905254a14381503182a095a893a853a892a851a850a882a5)) = box17503_11_gram1964_run8 := by decide +kernel

private def box17503_11_gram1964_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1964_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a882959285a9435043905254a143815031))).map Grid.toRows)
private def box17503_11_gram1964_run16 : Option (Grid 11) := box17503_11_gram1964_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1964_run16_eq : (box17503_11_gram1964_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a882959285a9435043905254a143815031)) = box17503_11_gram1964_run16 := by decide +kernel

private def box17503_11_gram1964_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1964_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a8))).map Grid.toRows)
private def box17503_11_gram1964_run24 : Option (Grid 11) := box17503_11_gram1964_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1964_run24_eq : (box17503_11_gram1964_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a8)) = box17503_11_gram1964_run24 := by decide +kernel

private def box17503_11_gram1964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1964_run24.bind (run row17503Orientation.signs 8 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043))).map Grid.toRows)
private def box17503_11_gram1964_run32 : Option (Grid 11) := box17503_11_gram1964_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1964_run32_eq : (box17503_11_gram1964_run24.bind (run row17503Orientation.signs 8 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043)) = box17503_11_gram1964_run32 := by decide +kernel

private def box17503_11_gram1964_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1964_run32.bind (run row17503Orientation.signs 8 0x409880944093905292a14381a25121a084909180))).map Grid.toRows)
private def box17503_11_gram1964_run40 : Option (Grid 11) := box17503_11_gram1964_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1964_run40_eq : (box17503_11_gram1964_run32.bind (run row17503Orientation.signs 8 0x409880944093905292a14381a25121a084909180)) = box17503_11_gram1964_run40 := by decide +kernel

private def box17503_11_gram1964_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1964_run40.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_11_gram1964_run48 : Option (Grid 11) := box17503_11_gram1964_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1964_run48_eq : (box17503_11_gram1964_run40.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_11_gram1964_run48 := by decide +kernel

private theorem box17503_11_gram1964_run : box17503_11_gram1963_left.bind (run row17503Orientation.signs 50 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a882959285a9435043905254a14381503182a095a893a853a892a851a850a882a551a4a94384a154a140a1a381a081a251) = box17503_11_gram1964_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a882959285a9435043905254a14381503182a095a893a853a892a851a850a882a551a4a94384a154a140a1a381a081a251 box17503_11_gram1964_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a882959285a9435043905254a14381503182a095a893a853a892a851a850a882a5 box17503_11_gram1964_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a882959285a9435043905254a143815031 box17503_11_gram1964_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a8 box17503_11_gram1964_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043 box17503_11_gram1964_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x409880944093905292a14381a25121a084909180 box17503_11_gram1964_run40_eq (box17503_11_gram1964_run48_eq))))))

def box17503_11_gram1964 : Tree 11 := .close 50 0x409880944093905292a14381a25121a08490918095a893a8a0985098a28591a4a9439043504390524381a25121a0849095a893a882959285a9435043905254a14381503182a095a893a853a892a851a850a882a551a4a94384a154a140a1a381a081a251
private theorem box17503_11_gram1964_checked : box17503_11_gram1964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1963_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1964_run (by decide +kernel)

private def box17503_11_gram1965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1963_right.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381a251425184902150509851a49043905254a1503195a893a892a851a850a882a551a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1965_run0 : Option (Grid 11) := box17503_11_gram1965_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1965_run0_eq : (box17503_11_gram1963_right.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381a251425184902150509851a49043905254a1503195a893a892a851a850a882a551a4a94384a154a140a1a381a081a251)) = box17503_11_gram1965_run0 := by decide +kernel

private def box17503_11_gram1965_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1965_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381a251425184902150509851a49043905254a1503195a893a892a851a850a882a5))).map Grid.toRows)
private def box17503_11_gram1965_run8 : Option (Grid 11) := box17503_11_gram1965_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1965_run8_eq : (box17503_11_gram1965_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381a251425184902150509851a49043905254a1503195a893a892a851a850a882a5)) = box17503_11_gram1965_run8 := by decide +kernel

private def box17503_11_gram1965_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1965_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381a251425184902150509851a490439052))).map Grid.toRows)
private def box17503_11_gram1965_run16 : Option (Grid 11) := box17503_11_gram1965_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1965_run16_eq : (box17503_11_gram1965_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381a251425184902150509851a490439052)) = box17503_11_gram1965_run16 := by decide +kernel

private def box17503_11_gram1965_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1965_run16.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381))).map Grid.toRows)
private def box17503_11_gram1965_run24 : Option (Grid 11) := box17503_11_gram1965_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1965_run24_eq : (box17503_11_gram1965_run16.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381)) = box17503_11_gram1965_run24 := by decide +kernel

private def box17503_11_gram1965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1965_run24.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a8))).map Grid.toRows)
private def box17503_11_gram1965_run32 : Option (Grid 11) := box17503_11_gram1965_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1965_run32_eq : (box17503_11_gram1965_run24.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a932a993a8)) = box17503_11_gram1965_run32 := by decide +kernel

private def box17503_11_gram1965_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1965_run32.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_11_gram1965_run40 : Option (Grid 11) := box17503_11_gram1965_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1965_run40_eq : (box17503_11_gram1965_run32.bind (run row17503Orientation.signs 1 0xa291)) = box17503_11_gram1965_run40 := by decide +kernel

private theorem box17503_11_gram1965_run : box17503_11_gram1963_right.bind (run row17503Orientation.signs 41 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381a251425184902150509851a49043905254a1503195a893a892a851a850a882a551a4a94384a154a140a1a381a081a251) = box17503_11_gram1965_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381a251425184902150509851a49043905254a1503195a893a892a851a850a882a551a4a94384a154a140a1a381a081a251 box17503_11_gram1965_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381a251425184902150509851a49043905254a1503195a893a892a851a850a882a5 box17503_11_gram1965_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381a251425184902150509851a490439052 box17503_11_gram1965_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381 box17503_11_gram1965_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a921a28091302130321082a932a993a8 box17503_11_gram1965_run32_eq (box17503_11_gram1965_run40_eq)))))

def box17503_11_gram1965 : Tree 11 := .close 41 0xa291a921a28091302130321082a932a993a892a8a29882a5829591a4a94392434381a251425184902150509851a49043905254a1503195a893a892a851a850a882a551a4a94384a154a140a1a381a081a251
private theorem box17503_11_gram1965_checked : box17503_11_gram1965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1963_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1965_run (by decide +kernel)

def box17503_11_gram1963 : Tree 11 := .split 19 0xa2858295928551a495a893a882a5a9434381a251903193a8a943954384a1a381438150818031 1 10 (155709010922258) box17503_11_gram1964 box17503_11_gram1965
private theorem box17503_11_gram1963_checked : box17503_11_gram1963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1962_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1963_run box17503_11_gram1963_left_eq box17503_11_gram1963_right_eq box17503_11_gram1964_checked box17503_11_gram1965_checked

private def box17503_11_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1962_right.bind (run row17503Orientation.signs 8 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5829551a492a3a94354a140a14381a25190315031215095a893a851a850a8a083a943954384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_11_gram1966_run0 : Option (Grid 11) := box17503_11_gram1966_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1966_run0_eq : (box17503_11_gram1962_right.bind (run row17503Orientation.signs 8 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5829551a492a3a94354a140a14381a25190315031215095a893a851a850a8a083a943954384a1a3814381a08150818031)) = box17503_11_gram1966_run0 := by decide +kernel

private def box17503_11_gram1966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1966_run0.bind (run row17503Orientation.signs 8 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5829551a492a3a94354a140a14381a25190315031215095a893a851a850a8a083))).map Grid.toRows)
private def box17503_11_gram1966_run8 : Option (Grid 11) := box17503_11_gram1966_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1966_run8_eq : (box17503_11_gram1966_run0.bind (run row17503Orientation.signs 8 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5829551a492a3a94354a140a14381a25190315031215095a893a851a850a8a083)) = box17503_11_gram1966_run8 := by decide +kernel

private def box17503_11_gram1966_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1966_run8.bind (run row17503Orientation.signs 8 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5829551a492a3a94354a140a14381a251))).map Grid.toRows)
private def box17503_11_gram1966_run16 : Option (Grid 11) := box17503_11_gram1966_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1966_run16_eq : (box17503_11_gram1966_run8.bind (run row17503Orientation.signs 8 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5829551a492a3a94354a140a14381a251)) = box17503_11_gram1966_run16 := by decide +kernel

private def box17503_11_gram1966_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1966_run16.bind (run row17503Orientation.signs 8 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5))).map Grid.toRows)
private def box17503_11_gram1966_run24 : Option (Grid 11) := box17503_11_gram1966_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1966_run24_eq : (box17503_11_gram1966_run16.bind (run row17503Orientation.signs 8 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5)) = box17503_11_gram1966_run24 := by decide +kernel

private def box17503_11_gram1966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1966_run24.bind (run row17503Orientation.signs 8 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381))).map Grid.toRows)
private def box17503_11_gram1966_run32 : Option (Grid 11) := box17503_11_gram1966_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1966_run32_eq : (box17503_11_gram1966_run24.bind (run row17503Orientation.signs 8 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381)) = box17503_11_gram1966_run32 := by decide +kernel

private def box17503_11_gram1966_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1966_run32.bind (run row17503Orientation.signs 8 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a8))).map Grid.toRows)
private def box17503_11_gram1966_run40 : Option (Grid 11) := box17503_11_gram1966_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1966_run40_eq : (box17503_11_gram1966_run32.bind (run row17503Orientation.signs 8 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a8)) = box17503_11_gram1966_run40 := by decide +kernel

private def box17503_11_gram1966_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1966_run40.bind (run row17503Orientation.signs 8 0x3210329421544293924343814251849021303210))).map Grid.toRows)
private def box17503_11_gram1966_run48 : Option (Grid 11) := box17503_11_gram1966_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1966_run48_eq : (box17503_11_gram1966_run40.bind (run row17503Orientation.signs 8 0x3210329421544293924343814251849021303210)) = box17503_11_gram1966_run48 := by decide +kernel

private def box17503_11_gram1966_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1966_run48.bind (run row17503Orientation.signs 2 0x32103294))).map Grid.toRows)
private def box17503_11_gram1966_run56 : Option (Grid 11) := box17503_11_gram1966_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1966_run56_eq : (box17503_11_gram1966_run48.bind (run row17503Orientation.signs 2 0x32103294)) = box17503_11_gram1966_run56 := by decide +kernel

private theorem box17503_11_gram1966_run : box17503_11_gram1962_right.bind (run row17503Orientation.signs 58 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5829551a492a3a94354a140a14381a25190315031215095a893a851a850a8a083a943954384a1a3814381a08150818031) = box17503_11_gram1966_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5829551a492a3a94354a140a14381a25190315031215095a893a851a850a8a083a943954384a1a3814381a08150818031 box17503_11_gram1966_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5829551a492a3a94354a140a14381a25190315031215095a893a851a850a8a083 box17503_11_gram1966_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5829551a492a3a94354a140a14381a251 box17503_11_gram1966_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5 box17503_11_gram1966_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381 box17503_11_gram1966_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a8 box17503_11_gram1966_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x3210329421544293924343814251849021303210 box17503_11_gram1966_run48_eq (box17503_11_gram1966_run56_eq)))))))

def box17503_11_gram1966 : Tree 11 := .close 58 0x321032942154429392434381425184902130321032a8429682959052215064a995a893a892a8509882a58295a943905254a14381a2515031215095a893a892a884a582a5829551a492a3a94354a140a14381a25190315031215095a893a851a850a8a083a943954384a1a3814381a08150818031
private theorem box17503_11_gram1966_checked : box17503_11_gram1966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1962_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1966_run (by decide +kernel)

def box17503_11_gram1962 : Tree 11 := .split 12 0x93a884a554a1a94191a451a454a151a453a891a851a884a1 1 8 (187267179800668) box17503_11_gram1963 box17503_11_gram1966
private theorem box17503_11_gram1962_checked : box17503_11_gram1962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1961_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1962_run box17503_11_gram1962_left_eq box17503_11_gram1962_right_eq box17503_11_gram1963_checked box17503_11_gram1966_checked

private def box17503_11_gram1967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1961_right.bind (run row17503Orientation.signs 8 0x93a884a551a454a1a94191a451a454a151a451a8))).map Grid.toRows)
private def box17503_11_gram1967_run0 : Option (Grid 11) := box17503_11_gram1967_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1967_run0_eq : (box17503_11_gram1961_right.bind (run row17503Orientation.signs 8 0x93a884a551a454a1a94191a451a454a151a451a8)) = box17503_11_gram1967_run0 := by decide +kernel

private def box17503_11_gram1967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1967_run0.bind (run row17503Orientation.signs 2 0x93a884a5))).map Grid.toRows)
private def box17503_11_gram1967_run8 : Option (Grid 11) := box17503_11_gram1967_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1967_run8_eq : (box17503_11_gram1967_run0.bind (run row17503Orientation.signs 2 0x93a884a5)) = box17503_11_gram1967_run8 := by decide +kernel

private theorem box17503_11_gram1967_run : box17503_11_gram1961_right.bind (run row17503Orientation.signs 10 0x93a884a551a454a1a94191a451a454a151a451a8) = box17503_11_gram1967_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a884a551a454a1a94191a451a454a151a451a8 box17503_11_gram1967_run0_eq (box17503_11_gram1967_run8_eq)

private def box17503_11_gram1967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1967_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1967_left : Option (Grid 11) := box17503_11_gram1967_leftRows.map Grid.ofRows
private theorem box17503_11_gram1967_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1967_run8 0 0 1 8 (187267179800668) false = box17503_11_gram1967_left := by decide +kernel

private def box17503_11_gram1967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1967_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1967_right : Option (Grid 11) := box17503_11_gram1967_rightRows.map Grid.ofRows
private theorem box17503_11_gram1967_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1967_run8 0 0 1 8 (187267179800668) true = box17503_11_gram1967_right := by decide +kernel

private def box17503_11_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1967_left.bind (run row17503Orientation.signs 8 0x82a54381a25193a853a8a94384a1a3814381508190318031))).map Grid.toRows)
private def box17503_11_gram1968_run0 : Option (Grid 11) := box17503_11_gram1968_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1968_run0_eq : (box17503_11_gram1967_left.bind (run row17503Orientation.signs 8 0x82a54381a25193a853a8a94384a1a3814381508190318031)) = box17503_11_gram1968_run0 := by decide +kernel

private def box17503_11_gram1968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1968_run0.bind (run row17503Orientation.signs 4 0x82a54381a25193a8))).map Grid.toRows)
private def box17503_11_gram1968_run8 : Option (Grid 11) := box17503_11_gram1968_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1968_run8_eq : (box17503_11_gram1968_run0.bind (run row17503Orientation.signs 4 0x82a54381a25193a8)) = box17503_11_gram1968_run8 := by decide +kernel

private theorem box17503_11_gram1968_run : box17503_11_gram1967_left.bind (run row17503Orientation.signs 12 0x82a54381a25193a853a8a94384a1a3814381508190318031) = box17503_11_gram1968_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x82a54381a25193a853a8a94384a1a3814381508190318031 box17503_11_gram1968_run0_eq (box17503_11_gram1968_run8_eq)

private def box17503_11_gram1968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1968_run8 0 0 1 10 (155709010922258) false).map Grid.toRows)
private def box17503_11_gram1968_left : Option (Grid 11) := box17503_11_gram1968_leftRows.map Grid.ofRows
private theorem box17503_11_gram1968_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1968_run8 0 0 1 10 (155709010922258) false = box17503_11_gram1968_left := by decide +kernel

private def box17503_11_gram1968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1968_run8 0 0 1 10 (155709010922258) true).map Grid.toRows)
private def box17503_11_gram1968_right : Option (Grid 11) := box17503_11_gram1968_rightRows.map Grid.ofRows
private theorem box17503_11_gram1968_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1968_run8 0 0 1 10 (155709010922258) true = box17503_11_gram1968_right := by decide +kernel

private def box17503_11_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1968_left.bind (run row17503Orientation.signs 8 0x8490905240a1a04195a840989285a9439052438182a095a850a89285a943954384a154a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1969_run0 : Option (Grid 11) := box17503_11_gram1969_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1969_run0_eq : (box17503_11_gram1968_left.bind (run row17503Orientation.signs 8 0x8490905240a1a04195a840989285a9439052438182a095a850a89285a943954384a154a1a381a081a251)) = box17503_11_gram1969_run0 := by decide +kernel

private def box17503_11_gram1969_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1969_run0.bind (run row17503Orientation.signs 8 0x8490905240a1a04195a840989285a9439052438182a095a850a8))).map Grid.toRows)
private def box17503_11_gram1969_run8 : Option (Grid 11) := box17503_11_gram1969_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1969_run8_eq : (box17503_11_gram1969_run0.bind (run row17503Orientation.signs 8 0x8490905240a1a04195a840989285a9439052438182a095a850a8)) = box17503_11_gram1969_run8 := by decide +kernel

private def box17503_11_gram1969_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1969_run8.bind (run row17503Orientation.signs 5 0x8490905240a1a04195a8))).map Grid.toRows)
private def box17503_11_gram1969_run16 : Option (Grid 11) := box17503_11_gram1969_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1969_run16_eq : (box17503_11_gram1969_run8.bind (run row17503Orientation.signs 5 0x8490905240a1a04195a8)) = box17503_11_gram1969_run16 := by decide +kernel

private theorem box17503_11_gram1969_run : box17503_11_gram1968_left.bind (run row17503Orientation.signs 21 0x8490905240a1a04195a840989285a9439052438182a095a850a89285a943954384a154a1a381a081a251) = box17503_11_gram1969_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8490905240a1a04195a840989285a9439052438182a095a850a89285a943954384a154a1a381a081a251 box17503_11_gram1969_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8490905240a1a04195a840989285a9439052438182a095a850a8 box17503_11_gram1969_run8_eq (box17503_11_gram1969_run16_eq))

def box17503_11_gram1969 : Tree 11 := .close 21 0x8490905240a1a04195a840989285a9439052438182a095a850a89285a943954384a154a1a381a081a251
private theorem box17503_11_gram1969_checked : box17503_11_gram1969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1968_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1969_run (by decide +kernel)

private def box17503_11_gram1970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1968_right.bind (run row17503Orientation.signs 8 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a25150318490913095a8928551a4a9439043905254a14381503182a095a893a853a851a850a8928551a4a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1970_run0 : Option (Grid 11) := box17503_11_gram1970_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1970_run0_eq : (box17503_11_gram1968_right.bind (run row17503Orientation.signs 8 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a25150318490913095a8928551a4a9439043905254a14381503182a095a893a853a851a850a8928551a4a943954384a154a140a1a381a081)) = box17503_11_gram1970_run0 := by decide +kernel

private def box17503_11_gram1970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1970_run0.bind (run row17503Orientation.signs 8 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a25150318490913095a8928551a4a9439043905254a14381503182a095a893a853a851a850a89285))).map Grid.toRows)
private def box17503_11_gram1970_run8 : Option (Grid 11) := box17503_11_gram1970_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1970_run8_eq : (box17503_11_gram1970_run0.bind (run row17503Orientation.signs 8 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a25150318490913095a8928551a4a9439043905254a14381503182a095a893a853a851a850a89285)) = box17503_11_gram1970_run8 := by decide +kernel

private def box17503_11_gram1970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1970_run8.bind (run row17503Orientation.signs 8 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a25150318490913095a8928551a4a9439043905254a14381))).map Grid.toRows)
private def box17503_11_gram1970_run16 : Option (Grid 11) := box17503_11_gram1970_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1970_run16_eq : (box17503_11_gram1970_run8.bind (run row17503Orientation.signs 8 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a25150318490913095a8928551a4a9439043905254a14381)) = box17503_11_gram1970_run16 := by decide +kernel

private def box17503_11_gram1970_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1970_run16.bind (run row17503Orientation.signs 8 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a251503184909130))).map Grid.toRows)
private def box17503_11_gram1970_run24 : Option (Grid 11) := box17503_11_gram1970_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1970_run24_eq : (box17503_11_gram1970_run16.bind (run row17503Orientation.signs 8 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a251503184909130)) = box17503_11_gram1970_run24 := by decide +kernel

private def box17503_11_gram1970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1970_run24.bind (run row17503Orientation.signs 8 0xa932a381a251a941a84121a084903290914093a891a890a8a098))).map Grid.toRows)
private def box17503_11_gram1970_run32 : Option (Grid 11) := box17503_11_gram1970_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1970_run32_eq : (box17503_11_gram1970_run24.bind (run row17503Orientation.signs 8 0xa932a381a251a941a84121a084903290914093a891a890a8a098)) = box17503_11_gram1970_run32 := by decide +kernel

private def box17503_11_gram1970_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1970_run32.bind (run row17503Orientation.signs 5 0xa932a381a251a941a841))).map Grid.toRows)
private def box17503_11_gram1970_run40 : Option (Grid 11) := box17503_11_gram1970_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1970_run40_eq : (box17503_11_gram1970_run32.bind (run row17503Orientation.signs 5 0xa932a381a251a941a841)) = box17503_11_gram1970_run40 := by decide +kernel

private theorem box17503_11_gram1970_run : box17503_11_gram1968_right.bind (run row17503Orientation.signs 45 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a25150318490913095a8928551a4a9439043905254a14381503182a095a893a853a851a850a8928551a4a943954384a154a140a1a381a081) = box17503_11_gram1970_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a25150318490913095a8928551a4a9439043905254a14381503182a095a893a853a851a850a8928551a4a943954384a154a140a1a381a081 box17503_11_gram1970_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a25150318490913095a8928551a4a9439043905254a14381503182a095a893a853a851a850a89285 box17503_11_gram1970_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a25150318490913095a8928551a4a9439043905254a14381 box17503_11_gram1970_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a251503184909130 box17503_11_gram1970_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa932a381a251a941a84121a084903290914093a891a890a8a098 box17503_11_gram1970_run32_eq (box17503_11_gram1970_run40_eq)))))

def box17503_11_gram1970 : Tree 11 := .close 45 0xa932a381a251a941a84121a084903290914093a891a890a8a0984098a94390524381a25150318490913095a8928551a4a9439043905254a14381503182a095a893a853a851a850a8928551a4a943954384a154a140a1a381a081
private theorem box17503_11_gram1970_checked : box17503_11_gram1970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1968_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1970_run (by decide +kernel)

def box17503_11_gram1968 : Tree 11 := .split 12 0x82a54381a25193a853a8a94384a1a3814381508190318031 1 10 (155709010922258) box17503_11_gram1969 box17503_11_gram1970
private theorem box17503_11_gram1968_checked : box17503_11_gram1968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1967_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1968_run box17503_11_gram1968_left_eq box17503_11_gram1968_right_eq box17503_11_gram1969_checked box17503_11_gram1970_checked

private def box17503_11_gram1971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1967_right.bind (run row17503Orientation.signs 8 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a25142519031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a083a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_11_gram1971_run0 : Option (Grid 11) := box17503_11_gram1971_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1971_run0_eq : (box17503_11_gram1967_right.bind (run row17503Orientation.signs 8 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a25142519031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a083a94384a1a3814381a08150818031)) = box17503_11_gram1971_run0 := by decide +kernel

private def box17503_11_gram1971_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1971_run0.bind (run row17503Orientation.signs 8 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a25142519031215095a893a891a451a49183a943954354a140a14381503193a853a851a8))).map Grid.toRows)
private def box17503_11_gram1971_run8 : Option (Grid 11) := box17503_11_gram1971_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1971_run8_eq : (box17503_11_gram1971_run0.bind (run row17503Orientation.signs 8 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a25142519031215095a893a891a451a49183a943954354a140a14381503193a853a851a8)) = box17503_11_gram1971_run8 := by decide +kernel

private def box17503_11_gram1971_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1971_run8.bind (run row17503Orientation.signs 8 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a25142519031215095a893a891a451a49183a943))).map Grid.toRows)
private def box17503_11_gram1971_run16 : Option (Grid 11) := box17503_11_gram1971_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1971_run16_eq : (box17503_11_gram1971_run8.bind (run row17503Orientation.signs 8 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a25142519031215095a893a891a451a49183a943)) = box17503_11_gram1971_run16 := by decide +kernel

private def box17503_11_gram1971_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1971_run16.bind (run row17503Orientation.signs 8 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a2514251))).map Grid.toRows)
private def box17503_11_gram1971_run24 : Option (Grid 11) := box17503_11_gram1971_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1971_run24_eq : (box17503_11_gram1971_run16.bind (run row17503Orientation.signs 8 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a2514251)) = box17503_11_gram1971_run24 := by decide +kernel

private def box17503_11_gram1971_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1971_run24.bind (run row17503Orientation.signs 8 0x321032a921544293a94392434381425184902130421032104098))).map Grid.toRows)
private def box17503_11_gram1971_run32 : Option (Grid 11) := box17503_11_gram1971_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1971_run32_eq : (box17503_11_gram1971_run24.bind (run row17503Orientation.signs 8 0x321032a921544293a94392434381425184902130421032104098)) = box17503_11_gram1971_run32 := by decide +kernel

private def box17503_11_gram1971_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1971_run32.bind (run row17503Orientation.signs 5 0x321032a921544293a943))).map Grid.toRows)
private def box17503_11_gram1971_run40 : Option (Grid 11) := box17503_11_gram1971_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1971_run40_eq : (box17503_11_gram1971_run32.bind (run row17503Orientation.signs 5 0x321032a921544293a943)) = box17503_11_gram1971_run40 := by decide +kernel

private theorem box17503_11_gram1971_run : box17503_11_gram1967_right.bind (run row17503Orientation.signs 45 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a25142519031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a083a94384a1a3814381a08150818031) = box17503_11_gram1971_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a25142519031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a083a94384a1a3814381a08150818031 box17503_11_gram1971_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a25142519031215095a893a891a451a49183a943954354a140a14381503193a853a851a8 box17503_11_gram1971_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a25142519031215095a893a891a451a49183a943 box17503_11_gram1971_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a2514251 box17503_11_gram1971_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921544293a94392434381425184902130421032104098 box17503_11_gram1971_run32_eq (box17503_11_gram1971_run40_eq)))))

def box17503_11_gram1971 : Tree 11 := .close 45 0x321032a921544293a9439243438142518490213042103210409884a53294905254a192a15081a25142519031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a083a94384a1a3814381a08150818031
private theorem box17503_11_gram1971_checked : box17503_11_gram1971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1967_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1971_run (by decide +kernel)

def box17503_11_gram1967 : Tree 11 := .split 10 0x93a884a551a454a1a94191a451a454a151a451a8 1 8 (187267179800668) box17503_11_gram1968 box17503_11_gram1971
private theorem box17503_11_gram1967_checked : box17503_11_gram1967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1961_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1967_run box17503_11_gram1967_left_eq box17503_11_gram1967_right_eq box17503_11_gram1968_checked box17503_11_gram1971_checked

def box17503_11_gram1961 : Tree 11 := .split 0 0x0 8 10 (-37184014893588) box17503_11_gram1962 box17503_11_gram1967
private theorem box17503_11_gram1961_checked : box17503_11_gram1961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1960_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1961_run box17503_11_gram1961_left_eq box17503_11_gram1961_right_eq box17503_11_gram1962_checked box17503_11_gram1967_checked

private def box17503_11_gram1972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1960_right.bind (run row17503Orientation.signs 8 0xa94184a591a451a454a151a851a4a371a031))).map Grid.toRows)
private def box17503_11_gram1972_run0 : Option (Grid 11) := box17503_11_gram1972_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1972_run0_eq : (box17503_11_gram1960_right.bind (run row17503Orientation.signs 8 0xa94184a591a451a454a151a851a4a371a031)) = box17503_11_gram1972_run0 := by decide +kernel

private def box17503_11_gram1972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1972_run0.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_11_gram1972_run8 : Option (Grid 11) := box17503_11_gram1972_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1972_run8_eq : (box17503_11_gram1972_run0.bind (run row17503Orientation.signs 1 0xa941)) = box17503_11_gram1972_run8 := by decide +kernel

private theorem box17503_11_gram1972_run : box17503_11_gram1960_right.bind (run row17503Orientation.signs 9 0xa94184a591a451a454a151a851a4a371a031) = box17503_11_gram1972_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa94184a591a451a454a151a851a4a371a031 box17503_11_gram1972_run0_eq (box17503_11_gram1972_run8_eq)

private def box17503_11_gram1972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1972_run8 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1972_left : Option (Grid 11) := box17503_11_gram1972_leftRows.map Grid.ofRows
private theorem box17503_11_gram1972_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1972_run8 0 0 8 10 (-37184014893588) false = box17503_11_gram1972_left := by decide +kernel

private def box17503_11_gram1972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1972_run8 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1972_right : Option (Grid 11) := box17503_11_gram1972_rightRows.map Grid.ofRows
private theorem box17503_11_gram1972_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1972_run8 0 0 8 10 (-37184014893588) true = box17503_11_gram1972_right := by decide +kernel

private def box17503_11_gram1973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1972_left.bind (run row17503Orientation.signs 8 0x928595a893a884a582a5a941503191a451a4954354a14381a25193a853a891a851a884a140a1a081))).map Grid.toRows)
private def box17503_11_gram1973_run0 : Option (Grid 11) := box17503_11_gram1973_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1973_run0_eq : (box17503_11_gram1972_left.bind (run row17503Orientation.signs 8 0x928595a893a884a582a5a941503191a451a4954354a14381a25193a853a891a851a884a140a1a081)) = box17503_11_gram1973_run0 := by decide +kernel

private def box17503_11_gram1973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1973_run0.bind (run row17503Orientation.signs 8 0x928595a893a884a582a5a941503191a451a4954354a14381))).map Grid.toRows)
private def box17503_11_gram1973_run8 : Option (Grid 11) := box17503_11_gram1973_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1973_run8_eq : (box17503_11_gram1973_run0.bind (run row17503Orientation.signs 8 0x928595a893a884a582a5a941503191a451a4954354a14381)) = box17503_11_gram1973_run8 := by decide +kernel

private def box17503_11_gram1973_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1973_run8.bind (run row17503Orientation.signs 4 0x928595a893a884a5))).map Grid.toRows)
private def box17503_11_gram1973_run16 : Option (Grid 11) := box17503_11_gram1973_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1973_run16_eq : (box17503_11_gram1973_run8.bind (run row17503Orientation.signs 4 0x928595a893a884a5)) = box17503_11_gram1973_run16 := by decide +kernel

private theorem box17503_11_gram1973_run : box17503_11_gram1972_left.bind (run row17503Orientation.signs 20 0x928595a893a884a582a5a941503191a451a4954354a14381a25193a853a891a851a884a140a1a081) = box17503_11_gram1973_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x928595a893a884a582a5a941503191a451a4954354a14381a25193a853a891a851a884a140a1a081 box17503_11_gram1973_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x928595a893a884a582a5a941503191a451a4954354a14381 box17503_11_gram1973_run8_eq (box17503_11_gram1973_run16_eq))

private def box17503_11_gram1973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1973_run16 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1973_left : Option (Grid 11) := box17503_11_gram1973_leftRows.map Grid.ofRows
private theorem box17503_11_gram1973_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1973_run16 0 0 1 8 (187267179800668) false = box17503_11_gram1973_left := by decide +kernel

private def box17503_11_gram1973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1973_run16 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1973_right : Option (Grid 11) := box17503_11_gram1973_rightRows.map Grid.ofRows
private theorem box17503_11_gram1973_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1973_run16 0 0 1 8 (187267179800668) true = box17503_11_gram1973_right := by decide +kernel

private def box17503_11_gram1974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1973_left.bind (run row17503Orientation.signs 8 0x20544293509292a1a2519031503191302130321093a832a850984296829591a4a293a943905254a14381a25142519031215064a995a893a851a850a891a4a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_11_gram1974_run0 : Option (Grid 11) := box17503_11_gram1974_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1974_run0_eq : (box17503_11_gram1973_left.bind (run row17503Orientation.signs 8 0x20544293509292a1a2519031503191302130321093a832a850984296829591a4a293a943905254a14381a25142519031215064a995a893a851a850a891a4a94384a1a3814381a08150818031)) = box17503_11_gram1974_run0 := by decide +kernel

private def box17503_11_gram1974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1974_run0.bind (run row17503Orientation.signs 8 0x20544293509292a1a2519031503191302130321093a832a850984296829591a4a293a943905254a14381a25142519031215064a995a893a851a850a8))).map Grid.toRows)
private def box17503_11_gram1974_run8 : Option (Grid 11) := box17503_11_gram1974_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1974_run8_eq : (box17503_11_gram1974_run0.bind (run row17503Orientation.signs 8 0x20544293509292a1a2519031503191302130321093a832a850984296829591a4a293a943905254a14381a25142519031215064a995a893a851a850a8)) = box17503_11_gram1974_run8 := by decide +kernel

private def box17503_11_gram1974_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1974_run8.bind (run row17503Orientation.signs 8 0x20544293509292a1a2519031503191302130321093a832a850984296829591a4a293a943905254a14381a251))).map Grid.toRows)
private def box17503_11_gram1974_run16 : Option (Grid 11) := box17503_11_gram1974_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1974_run16_eq : (box17503_11_gram1974_run8.bind (run row17503Orientation.signs 8 0x20544293509292a1a2519031503191302130321093a832a850984296829591a4a293a943905254a14381a251)) = box17503_11_gram1974_run16 := by decide +kernel

private def box17503_11_gram1974_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1974_run16.bind (run row17503Orientation.signs 8 0x20544293509292a1a2519031503191302130321093a832a850984296))).map Grid.toRows)
private def box17503_11_gram1974_run24 : Option (Grid 11) := box17503_11_gram1974_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1974_run24_eq : (box17503_11_gram1974_run16.bind (run row17503Orientation.signs 8 0x20544293509292a1a2519031503191302130321093a832a850984296)) = box17503_11_gram1974_run24 := by decide +kernel

private def box17503_11_gram1974_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1974_run24.bind (run row17503Orientation.signs 6 0x20544293509292a1a2519031))).map Grid.toRows)
private def box17503_11_gram1974_run32 : Option (Grid 11) := box17503_11_gram1974_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1974_run32_eq : (box17503_11_gram1974_run24.bind (run row17503Orientation.signs 6 0x20544293509292a1a2519031)) = box17503_11_gram1974_run32 := by decide +kernel

private theorem box17503_11_gram1974_run : box17503_11_gram1973_left.bind (run row17503Orientation.signs 38 0x20544293509292a1a2519031503191302130321093a832a850984296829591a4a293a943905254a14381a25142519031215064a995a893a851a850a891a4a94384a1a3814381a08150818031) = box17503_11_gram1974_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x20544293509292a1a2519031503191302130321093a832a850984296829591a4a293a943905254a14381a25142519031215064a995a893a851a850a891a4a94384a1a3814381a08150818031 box17503_11_gram1974_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x20544293509292a1a2519031503191302130321093a832a850984296829591a4a293a943905254a14381a25142519031215064a995a893a851a850a8 box17503_11_gram1974_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x20544293509292a1a2519031503191302130321093a832a850984296829591a4a293a943905254a14381a251 box17503_11_gram1974_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x20544293509292a1a2519031503191302130321093a832a850984296 box17503_11_gram1974_run24_eq (box17503_11_gram1974_run32_eq))))

def box17503_11_gram1974 : Tree 11 := .close 38 0x20544293509292a1a2519031503191302130321093a832a850984296829591a4a293a943905254a14381a25142519031215064a995a893a851a850a891a4a94384a1a3814381a08150818031
private theorem box17503_11_gram1974_checked : box17503_11_gram1974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1973_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1974_run (by decide +kernel)

private def box17503_11_gram1975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1973_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_11_gram1975_run0 : Option (Grid 11) := box17503_11_gram1975_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1975_run0_eq : (box17503_11_gram1973_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_11_gram1975_run0 := by decide +kernel

private theorem box17503_11_gram1975_run : box17503_11_gram1973_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_11_gram1975_run0 :=
  box17503_11_gram1975_run0_eq

def box17503_11_gram1975 : Tree 11 := .close 1 0x8051
private theorem box17503_11_gram1975_checked : box17503_11_gram1975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1973_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1975_run (by decide +kernel)

def box17503_11_gram1973 : Tree 11 := .split 20 0x928595a893a884a582a5a941503191a451a4954354a14381a25193a853a891a851a884a140a1a081 1 8 (187267179800668) box17503_11_gram1974 box17503_11_gram1975
private theorem box17503_11_gram1973_checked : box17503_11_gram1973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1972_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1973_run box17503_11_gram1973_left_eq box17503_11_gram1973_right_eq box17503_11_gram1974_checked box17503_11_gram1975_checked

private def box17503_11_gram1976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1972_right.bind (run row17503Orientation.signs 8 0xa2512150321093a884a551a454a1a9415031215091a451a454a1508151a454a1503153a891a851a8))).map Grid.toRows)
private def box17503_11_gram1976_run0 : Option (Grid 11) := box17503_11_gram1976_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1976_run0_eq : (box17503_11_gram1972_right.bind (run row17503Orientation.signs 8 0xa2512150321093a884a551a454a1a9415031215091a451a454a1508151a454a1503153a891a851a8)) = box17503_11_gram1976_run0 := by decide +kernel

private def box17503_11_gram1976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1976_run0.bind (run row17503Orientation.signs 8 0xa2512150321093a884a551a454a1a9415031215091a451a4))).map Grid.toRows)
private def box17503_11_gram1976_run8 : Option (Grid 11) := box17503_11_gram1976_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1976_run8_eq : (box17503_11_gram1976_run0.bind (run row17503Orientation.signs 8 0xa2512150321093a884a551a454a1a9415031215091a451a4)) = box17503_11_gram1976_run8 := by decide +kernel

private def box17503_11_gram1976_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1976_run8.bind (run row17503Orientation.signs 4 0xa2512150321093a8))).map Grid.toRows)
private def box17503_11_gram1976_run16 : Option (Grid 11) := box17503_11_gram1976_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1976_run16_eq : (box17503_11_gram1976_run8.bind (run row17503Orientation.signs 4 0xa2512150321093a8)) = box17503_11_gram1976_run16 := by decide +kernel

private theorem box17503_11_gram1976_run : box17503_11_gram1972_right.bind (run row17503Orientation.signs 20 0xa2512150321093a884a551a454a1a9415031215091a451a454a1508151a454a1503153a891a851a8) = box17503_11_gram1976_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa2512150321093a884a551a454a1a9415031215091a451a454a1508151a454a1503153a891a851a8 box17503_11_gram1976_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa2512150321093a884a551a454a1a9415031215091a451a4 box17503_11_gram1976_run8_eq (box17503_11_gram1976_run16_eq))

private def box17503_11_gram1976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1976_run16 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1976_left : Option (Grid 11) := box17503_11_gram1976_leftRows.map Grid.ofRows
private theorem box17503_11_gram1976_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1976_run16 0 0 1 8 (187267179800668) false = box17503_11_gram1976_left := by decide +kernel

private def box17503_11_gram1976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1976_run16 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1976_right : Option (Grid 11) := box17503_11_gram1976_rightRows.map Grid.ofRows
private theorem box17503_11_gram1976_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1976_run16 0 0 1 8 (187267179800668) true = box17503_11_gram1976_right := by decide +kernel

private def box17503_11_gram1977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1976_left.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a5329492a3a943905254a140a14381425190315031215095a893a851a892a3a083a943954384a1a38153814381a08150818031))).map Grid.toRows)
private def box17503_11_gram1977_run0 : Option (Grid 11) := box17503_11_gram1977_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1977_run0_eq : (box17503_11_gram1976_left.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a5329492a3a943905254a140a14381425190315031215095a893a851a892a3a083a943954384a1a38153814381a08150818031)) = box17503_11_gram1977_run0 := by decide +kernel

private def box17503_11_gram1977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1977_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a5329492a3a943905254a140a14381425190315031215095a893a851a892a3a083a943))).map Grid.toRows)
private def box17503_11_gram1977_run8 : Option (Grid 11) := box17503_11_gram1977_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1977_run8_eq : (box17503_11_gram1977_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a5329492a3a943905254a140a14381425190315031215095a893a851a892a3a083a943)) = box17503_11_gram1977_run8 := by decide +kernel

private def box17503_11_gram1977_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1977_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a5329492a3a943905254a140a1438142519031))).map Grid.toRows)
private def box17503_11_gram1977_run16 : Option (Grid 11) := box17503_11_gram1977_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1977_run16_eq : (box17503_11_gram1977_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a5329492a3a943905254a140a1438142519031)) = box17503_11_gram1977_run16 := by decide +kernel

private def box17503_11_gram1977_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1977_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a53294))).map Grid.toRows)
private def box17503_11_gram1977_run24 : Option (Grid 11) := box17503_11_gram1977_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1977_run24_eq : (box17503_11_gram1977_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a53294)) = box17503_11_gram1977_run24 := by decide +kernel

private def box17503_11_gram1977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1977_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a492a3a293a943))).map Grid.toRows)
private def box17503_11_gram1977_run32 : Option (Grid 11) := box17503_11_gram1977_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1977_run32_eq : (box17503_11_gram1977_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a492a3a293a943)) = box17503_11_gram1977_run32 := by decide +kernel

private def box17503_11_gram1977_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1977_run32.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_11_gram1977_run40 : Option (Grid 11) := box17503_11_gram1977_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1977_run40_eq : (box17503_11_gram1977_run32.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_11_gram1977_run40 := by decide +kernel

private theorem box17503_11_gram1977_run : box17503_11_gram1976_left.bind (run row17503Orientation.signs 43 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a5329492a3a943905254a140a14381425190315031215095a893a851a892a3a083a943954384a1a38153814381a08150818031) = box17503_11_gram1977_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a5329492a3a943905254a140a14381425190315031215095a893a851a892a3a083a943954384a1a38153814381a08150818031 box17503_11_gram1977_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a5329492a3a943905254a140a14381425190315031215095a893a851a892a3a083a943 box17503_11_gram1977_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a5329492a3a943905254a140a1438142519031 box17503_11_gram1977_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a53294 box17503_11_gram1977_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a892a8a29882a591a492a3a293a943 box17503_11_gram1977_run32_eq (box17503_11_gram1977_run40_eq)))))

def box17503_11_gram1977 : Tree 11 := .close 43 0x321032a921a993a892a8a29882a591a492a3a293a9434381a25184902130321093a884a5329492a3a943905254a140a14381425190315031215095a893a851a892a3a083a943954384a1a38153814381a08150818031
private theorem box17503_11_gram1977_checked : box17503_11_gram1977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1976_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1977_run (by decide +kernel)

private def box17503_11_gram1978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1976_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_11_gram1978_run0 : Option (Grid 11) := box17503_11_gram1978_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1978_run0_eq : (box17503_11_gram1976_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_11_gram1978_run0 := by decide +kernel

private theorem box17503_11_gram1978_run : box17503_11_gram1976_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_11_gram1978_run0 :=
  box17503_11_gram1978_run0_eq

def box17503_11_gram1978 : Tree 11 := .close 1 0x8051
private theorem box17503_11_gram1978_checked : box17503_11_gram1978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1976_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1978_run (by decide +kernel)

def box17503_11_gram1976 : Tree 11 := .split 20 0xa2512150321093a884a551a454a1a9415031215091a451a454a1508151a454a1503153a891a851a8 1 8 (187267179800668) box17503_11_gram1977 box17503_11_gram1978
private theorem box17503_11_gram1976_checked : box17503_11_gram1976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1972_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1976_run box17503_11_gram1976_left_eq box17503_11_gram1976_right_eq box17503_11_gram1977_checked box17503_11_gram1978_checked

def box17503_11_gram1972 : Tree 11 := .split 9 0xa94184a591a451a454a151a851a4a371a031 8 10 (-37184014893588) box17503_11_gram1973 box17503_11_gram1976
private theorem box17503_11_gram1972_checked : box17503_11_gram1972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1960_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1972_run box17503_11_gram1972_left_eq box17503_11_gram1972_right_eq box17503_11_gram1973_checked box17503_11_gram1976_checked

def box17503_11_gram1960 : Tree 11 := .split 2 0x938191a8 1 10 (161947168607978) box17503_11_gram1961 box17503_11_gram1972
theorem box17503_11_gram1960_checked : box17503_11_gram1960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1940_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1960_run box17503_11_gram1960_left_eq box17503_11_gram1960_right_eq box17503_11_gram1961_checked box17503_11_gram1972_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
