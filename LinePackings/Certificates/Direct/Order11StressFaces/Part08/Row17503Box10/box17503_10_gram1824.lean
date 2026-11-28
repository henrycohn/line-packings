module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1806_right.bind (run row17503Orientation.signs 2 0x938191a8))).map Grid.toRows)
private def box17503_10_gram1824_run0 : Option (Grid 11) := box17503_10_gram1824_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1824_run0_eq : (box17503_10_gram1806_right.bind (run row17503Orientation.signs 2 0x938191a8)) = box17503_10_gram1824_run0 := by decide +kernel

private theorem box17503_10_gram1824_run : box17503_10_gram1806_right.bind (run row17503Orientation.signs 2 0x938191a8) = box17503_10_gram1824_run0 :=
  box17503_10_gram1824_run0_eq

private def box17503_10_gram1824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1824_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1824_left : Option (Grid 11) := box17503_10_gram1824_leftRows.map Grid.ofRows
private theorem box17503_10_gram1824_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1824_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1824_left := by decide +kernel

private def box17503_10_gram1824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1824_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1824_right : Option (Grid 11) := box17503_10_gram1824_rightRows.map Grid.ofRows
private theorem box17503_10_gram1824_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1824_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1824_right := by decide +kernel

private def box17503_10_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1824_left.bind (run row17503Orientation.signs 4 0x84a554a151a851a4))).map Grid.toRows)
private def box17503_10_gram1825_run0 : Option (Grid 11) := box17503_10_gram1825_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1825_run0_eq : (box17503_10_gram1824_left.bind (run row17503Orientation.signs 4 0x84a554a151a851a4)) = box17503_10_gram1825_run0 := by decide +kernel

private theorem box17503_10_gram1825_run : box17503_10_gram1824_left.bind (run row17503Orientation.signs 4 0x84a554a151a851a4) = box17503_10_gram1825_run0 :=
  box17503_10_gram1825_run0_eq

private def box17503_10_gram1825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1825_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1825_left : Option (Grid 11) := box17503_10_gram1825_leftRows.map Grid.ofRows
private theorem box17503_10_gram1825_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1825_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1825_left := by decide +kernel

private def box17503_10_gram1825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1825_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1825_right : Option (Grid 11) := box17503_10_gram1825_rightRows.map Grid.ofRows
private theorem box17503_10_gram1825_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1825_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1825_right := by decide +kernel

private def box17503_10_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1825_left.bind (run row17503Orientation.signs 8 0x84a551a454a193a851a4a94153a891a851a891a484a1))).map Grid.toRows)
private def box17503_10_gram1826_run0 : Option (Grid 11) := box17503_10_gram1826_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1826_run0_eq : (box17503_10_gram1825_left.bind (run row17503Orientation.signs 8 0x84a551a454a193a851a4a94153a891a851a891a484a1)) = box17503_10_gram1826_run0 := by decide +kernel

private def box17503_10_gram1826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1826_run0.bind (run row17503Orientation.signs 3 0x84a551a454a1))).map Grid.toRows)
private def box17503_10_gram1826_run8 : Option (Grid 11) := box17503_10_gram1826_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1826_run8_eq : (box17503_10_gram1826_run0.bind (run row17503Orientation.signs 3 0x84a551a454a1)) = box17503_10_gram1826_run8 := by decide +kernel

private theorem box17503_10_gram1826_run : box17503_10_gram1825_left.bind (run row17503Orientation.signs 11 0x84a551a454a193a851a4a94153a891a851a891a484a1) = box17503_10_gram1826_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x84a551a454a193a851a4a94153a891a851a891a484a1 box17503_10_gram1826_run0_eq (box17503_10_gram1826_run8_eq)

private def box17503_10_gram1826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1826_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1826_left : Option (Grid 11) := box17503_10_gram1826_leftRows.map Grid.ofRows
private theorem box17503_10_gram1826_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1826_run8 0 0 1 8 (186794272551659) false = box17503_10_gram1826_left := by decide +kernel

private def box17503_10_gram1826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1826_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1826_right : Option (Grid 11) := box17503_10_gram1826_rightRows.map Grid.ofRows
private theorem box17503_10_gram1826_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1826_run8 0 0 1 8 (186794272551659) true = box17503_10_gram1826_right := by decide +kernel

private def box17503_10_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1826_left.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a9434381a251903193a8a943954384a1a381438150818031))).map Grid.toRows)
private def box17503_10_gram1827_run0 : Option (Grid 11) := box17503_10_gram1827_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1827_run0_eq : (box17503_10_gram1826_left.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a9434381a251903193a8a943954384a1a381438150818031)) = box17503_10_gram1827_run0 := by decide +kernel

private def box17503_10_gram1827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1827_run0.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a9434381a2519031))).map Grid.toRows)
private def box17503_10_gram1827_run8 : Option (Grid 11) := box17503_10_gram1827_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1827_run8_eq : (box17503_10_gram1827_run0.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a9434381a2519031)) = box17503_10_gram1827_run8 := by decide +kernel

private def box17503_10_gram1827_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1827_run8.bind (run row17503Orientation.signs 2 0xa2858295))).map Grid.toRows)
private def box17503_10_gram1827_run16 : Option (Grid 11) := box17503_10_gram1827_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1827_run16_eq : (box17503_10_gram1827_run8.bind (run row17503Orientation.signs 2 0xa2858295)) = box17503_10_gram1827_run16 := by decide +kernel

private theorem box17503_10_gram1827_run : box17503_10_gram1826_left.bind (run row17503Orientation.signs 18 0xa2858295928595a893a882a5a9434381a251903193a8a943954384a1a381438150818031) = box17503_10_gram1827_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa2858295928595a893a882a5a9434381a251903193a8a943954384a1a381438150818031 box17503_10_gram1827_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa2858295928595a893a882a5a9434381a2519031 box17503_10_gram1827_run8_eq (box17503_10_gram1827_run16_eq))

private def box17503_10_gram1827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1827_run16 0 0 1 10 (155107616354001) false).map Grid.toRows)
private def box17503_10_gram1827_left : Option (Grid 11) := box17503_10_gram1827_leftRows.map Grid.ofRows
private theorem box17503_10_gram1827_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1827_run16 0 0 1 10 (155107616354001) false = box17503_10_gram1827_left := by decide +kernel

private def box17503_10_gram1827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1827_run16 0 0 1 10 (155107616354001) true).map Grid.toRows)
private def box17503_10_gram1827_right : Option (Grid 11) := box17503_10_gram1827_rightRows.map Grid.ofRows
private theorem box17503_10_gram1827_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1827_run16 0 0 1 10 (155107616354001) true = box17503_10_gram1827_right := by decide +kernel

private def box17503_10_gram1828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1827_left.bind (run row17503Orientation.signs 8 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a2859285a94390435043905254a143814251503182a095a853a892a851a850a882a551a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram1828_run0 : Option (Grid 11) := box17503_10_gram1828_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1828_run0_eq : (box17503_10_gram1827_left.bind (run row17503Orientation.signs 8 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a2859285a94390435043905254a143814251503182a095a853a892a851a850a882a551a4a94384a154a140a1a381a081a251)) = box17503_10_gram1828_run0 := by decide +kernel

private def box17503_10_gram1828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1828_run0.bind (run row17503Orientation.signs 8 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a2859285a94390435043905254a143814251503182a095a853a892a851a850a882a5))).map Grid.toRows)
private def box17503_10_gram1828_run8 : Option (Grid 11) := box17503_10_gram1828_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1828_run8_eq : (box17503_10_gram1828_run0.bind (run row17503Orientation.signs 8 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a2859285a94390435043905254a143814251503182a095a853a892a851a850a882a5)) = box17503_10_gram1828_run8 := by decide +kernel

private def box17503_10_gram1828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1828_run8.bind (run row17503Orientation.signs 8 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a2859285a94390435043905254a143814251))).map Grid.toRows)
private def box17503_10_gram1828_run16 : Option (Grid 11) := box17503_10_gram1828_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1828_run16_eq : (box17503_10_gram1828_run8.bind (run row17503Orientation.signs 8 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a2859285a94390435043905254a143814251)) = box17503_10_gram1828_run16 := by decide +kernel

private def box17503_10_gram1828_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1828_run16.bind (run row17503Orientation.signs 8 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a285))).map Grid.toRows)
private def box17503_10_gram1828_run24 : Option (Grid 11) := box17503_10_gram1828_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1828_run24_eq : (box17503_10_gram1828_run16.bind (run row17503Orientation.signs 8 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a285)) = box17503_10_gram1828_run24 := by decide +kernel

private def box17503_10_gram1828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1828_run24.bind (run row17503Orientation.signs 8 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a9439043))).map Grid.toRows)
private def box17503_10_gram1828_run32 : Option (Grid 11) := box17503_10_gram1828_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1828_run32_eq : (box17503_10_gram1828_run24.bind (run row17503Orientation.signs 8 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a9439043)) = box17503_10_gram1828_run32 := by decide +kernel

private def box17503_10_gram1828_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1828_run32.bind (run row17503Orientation.signs 7 0xa92121a0a290a2808240914091a8))).map Grid.toRows)
private def box17503_10_gram1828_run40 : Option (Grid 11) := box17503_10_gram1828_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1828_run40_eq : (box17503_10_gram1828_run32.bind (run row17503Orientation.signs 7 0xa92121a0a290a2808240914091a8)) = box17503_10_gram1828_run40 := by decide +kernel

private theorem box17503_10_gram1828_run : box17503_10_gram1827_left.bind (run row17503Orientation.signs 47 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a2859285a94390435043905254a143814251503182a095a853a892a851a850a882a551a4a94384a154a140a1a381a081a251) = box17503_10_gram1828_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a2859285a94390435043905254a143814251503182a095a853a892a851a850a882a551a4a94384a154a140a1a381a081a251 box17503_10_gram1828_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a2859285a94390435043905254a143814251503182a095a853a892a851a850a882a5 box17503_10_gram1828_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a2859285a94390435043905254a143814251 box17503_10_gram1828_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a285 box17503_10_gram1828_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a9439043 box17503_10_gram1828_run32_eq (box17503_10_gram1828_run40_eq)))))

def box17503_10_gram1828 : Tree 11 := .close 47 0xa92121a0a290a2808240914091a8a2984298a09840988295a285a94390439052438182a08490913095a893a8a2859285a94390435043905254a143814251503182a095a853a892a851a850a882a551a4a94384a154a140a1a381a081a251
private theorem box17503_10_gram1828_checked : box17503_10_gram1828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1827_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1828_run (by decide +kernel)

private def box17503_10_gram1829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1827_right.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a9434381a2518490215093a85098a9435043905254a14381503195a853a892a851a850a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1829_run0 : Option (Grid 11) := box17503_10_gram1829_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1829_run0_eq : (box17503_10_gram1827_right.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a9434381a2518490215093a85098a9435043905254a14381503195a853a892a851a850a851a4a94384a154a140a1a381a081)) = box17503_10_gram1829_run0 := by decide +kernel

private def box17503_10_gram1829_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1829_run0.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a9434381a2518490215093a85098a9435043905254a14381503195a853a892a851a8))).map Grid.toRows)
private def box17503_10_gram1829_run8 : Option (Grid 11) := box17503_10_gram1829_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1829_run8_eq : (box17503_10_gram1829_run0.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a9434381a2518490215093a85098a9435043905254a14381503195a853a892a851a8)) = box17503_10_gram1829_run8 := by decide +kernel

private def box17503_10_gram1829_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1829_run8.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a9434381a2518490215093a85098a9435043))).map Grid.toRows)
private def box17503_10_gram1829_run16 : Option (Grid 11) := box17503_10_gram1829_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1829_run16_eq : (box17503_10_gram1829_run8.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a9434381a2518490215093a85098a9435043)) = box17503_10_gram1829_run16 := by decide +kernel

private def box17503_10_gram1829_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1829_run16.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a943))).map Grid.toRows)
private def box17503_10_gram1829_run24 : Option (Grid 11) := box17503_10_gram1829_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1829_run24_eq : (box17503_10_gram1829_run16.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a943)) = box17503_10_gram1829_run24 := by decide +kernel

private def box17503_10_gram1829_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1829_run24.bind (run row17503Orientation.signs 6 0xa921a2802130321082a932a9))).map Grid.toRows)
private def box17503_10_gram1829_run32 : Option (Grid 11) := box17503_10_gram1829_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1829_run32_eq : (box17503_10_gram1829_run24.bind (run row17503Orientation.signs 6 0xa921a2802130321082a932a9)) = box17503_10_gram1829_run32 := by decide +kernel

private theorem box17503_10_gram1829_run : box17503_10_gram1827_right.bind (run row17503Orientation.signs 38 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a9434381a2518490215093a85098a9435043905254a14381503195a853a892a851a850a851a4a94384a154a140a1a381a081) = box17503_10_gram1829_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a9434381a2518490215093a85098a9435043905254a14381503195a853a892a851a850a851a4a94384a154a140a1a381a081 box17503_10_gram1829_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a9434381a2518490215093a85098a9435043905254a14381503195a853a892a851a8 box17503_10_gram1829_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a9434381a2518490215093a85098a9435043 box17503_10_gram1829_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a943 box17503_10_gram1829_run24_eq (box17503_10_gram1829_run32_eq))))

def box17503_10_gram1829 : Tree 11 := .close 38 0xa921a2802130321082a932a993a892a8a29882a58295928591a4a9434381a2518490215093a85098a9435043905254a14381503195a853a892a851a850a851a4a94384a154a140a1a381a081
private theorem box17503_10_gram1829_checked : box17503_10_gram1829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1827_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1829_run (by decide +kernel)

def box17503_10_gram1827 : Tree 11 := .split 18 0xa2858295928595a893a882a5a9434381a251903193a8a943954384a1a381438150818031 1 10 (155107616354001) box17503_10_gram1828 box17503_10_gram1829
private theorem box17503_10_gram1827_checked : box17503_10_gram1827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1826_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1827_run box17503_10_gram1827_left_eq box17503_10_gram1827_right_eq box17503_10_gram1828_checked box17503_10_gram1829_checked

private def box17503_10_gram1830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1826_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a582a5829591a451a492a3a94354a14381a2515031215095a893a851a850a8a083a943954384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_10_gram1830_run0 : Option (Grid 11) := box17503_10_gram1830_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1830_run0_eq : (box17503_10_gram1826_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a582a5829591a451a492a3a94354a14381a2515031215095a893a851a850a8a083a943954384a1a3814381a08150818031)) = box17503_10_gram1830_run0 := by decide +kernel

private def box17503_10_gram1830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1830_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a582a5829591a451a492a3a94354a14381a2515031215095a893a851a850a8a083))).map Grid.toRows)
private def box17503_10_gram1830_run8 : Option (Grid 11) := box17503_10_gram1830_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1830_run8_eq : (box17503_10_gram1830_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a582a5829591a451a492a3a94354a14381a2515031215095a893a851a850a8a083)) = box17503_10_gram1830_run8 := by decide +kernel

private def box17503_10_gram1830_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1830_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a582a5829591a451a492a3a94354a14381))).map Grid.toRows)
private def box17503_10_gram1830_run16 : Option (Grid 11) := box17503_10_gram1830_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1830_run16_eq : (box17503_10_gram1830_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a582a5829591a451a492a3a94354a14381)) = box17503_10_gram1830_run16 := by decide +kernel

private def box17503_10_gram1830_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1830_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a5))).map Grid.toRows)
private def box17503_10_gram1830_run24 : Option (Grid 11) := box17503_10_gram1830_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1830_run24_eq : (box17503_10_gram1830_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a5)) = box17503_10_gram1830_run24 := by decide +kernel

private def box17503_10_gram1830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1830_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381))).map Grid.toRows)
private def box17503_10_gram1830_run32 : Option (Grid 11) := box17503_10_gram1830_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1830_run32_eq : (box17503_10_gram1830_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381)) = box17503_10_gram1830_run32 := by decide +kernel

private def box17503_10_gram1830_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1830_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a8))).map Grid.toRows)
private def box17503_10_gram1830_run40 : Option (Grid 11) := box17503_10_gram1830_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1830_run40_eq : (box17503_10_gram1830_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a8)) = box17503_10_gram1830_run40 := by decide +kernel

private def box17503_10_gram1830_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1830_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a58295))).map Grid.toRows)
private def box17503_10_gram1830_run48 : Option (Grid 11) := box17503_10_gram1830_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1830_run48_eq : (box17503_10_gram1830_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a58295)) = box17503_10_gram1830_run48 := by decide +kernel

private def box17503_10_gram1830_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1830_run48.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941))).map Grid.toRows)
private def box17503_10_gram1830_run56 : Option (Grid 11) := box17503_10_gram1830_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1830_run56_eq : (box17503_10_gram1830_run48.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941)) = box17503_10_gram1830_run56 := by decide +kernel

private def box17503_10_gram1830_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1830_run56.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_10_gram1830_run64 : Option (Grid 11) := box17503_10_gram1830_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1830_run64_eq : (box17503_10_gram1830_run56.bind (run row17503Orientation.signs 1 0x3210)) = box17503_10_gram1830_run64 := by decide +kernel

private theorem box17503_10_gram1830_run : box17503_10_gram1826_right.bind (run row17503Orientation.signs 65 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a582a5829591a451a492a3a94354a14381a2515031215095a893a851a850a8a083a943954384a1a3814381a08150818031) = box17503_10_gram1830_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a582a5829591a451a492a3a94354a14381a2515031215095a893a851a850a8a083a943954384a1a3814381a08150818031 box17503_10_gram1830_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a582a5829591a451a492a3a94354a14381a2515031215095a893a851a850a8a083 box17503_10_gram1830_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a582a5829591a451a492a3a94354a14381 box17503_10_gram1830_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a5 box17503_10_gram1830_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381 box17503_10_gram1830_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a8 box17503_10_gram1830_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a58295 box17503_10_gram1830_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a8a29882a591a4a251a941 box17503_10_gram1830_run56_eq (box17503_10_gram1830_run64_eq))))))))

def box17503_10_gram1830 : Tree 11 := .close 65 0x321032a921a993a8a29882a591a4a251a94191802130a310321032a8a09882a5829591a49052a251925190312150913095a893a892a8509882a58295a94390524381a25190315031215095a893a892a884a582a5829591a451a492a3a94354a14381a2515031215095a893a851a850a8a083a943954384a1a3814381a08150818031
private theorem box17503_10_gram1830_checked : box17503_10_gram1830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1826_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1830_run (by decide +kernel)

def box17503_10_gram1826 : Tree 11 := .split 11 0x84a551a454a193a851a4a94153a891a851a891a484a1 1 8 (186794272551659) box17503_10_gram1827 box17503_10_gram1830
private theorem box17503_10_gram1826_checked : box17503_10_gram1826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1825_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1826_run box17503_10_gram1826_left_eq box17503_10_gram1826_right_eq box17503_10_gram1827_checked box17503_10_gram1830_checked

private def box17503_10_gram1831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1825_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a94191a451a451a884a1))).map Grid.toRows)
private def box17503_10_gram1831_run0 : Option (Grid 11) := box17503_10_gram1831_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1831_run0_eq : (box17503_10_gram1825_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a94191a451a451a884a1)) = box17503_10_gram1831_run0 := by decide +kernel

private theorem box17503_10_gram1831_run : box17503_10_gram1825_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a94191a451a451a884a1) = box17503_10_gram1831_run0 :=
  box17503_10_gram1831_run0_eq

private def box17503_10_gram1831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1831_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1831_left : Option (Grid 11) := box17503_10_gram1831_leftRows.map Grid.ofRows
private theorem box17503_10_gram1831_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1831_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1831_left := by decide +kernel

private def box17503_10_gram1831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1831_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1831_right : Option (Grid 11) := box17503_10_gram1831_rightRows.map Grid.ofRows
private theorem box17503_10_gram1831_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1831_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1831_right := by decide +kernel

private def box17503_10_gram1832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1831_left.bind (run row17503Orientation.signs 8 0x95434381a25193a853a8a94384a1a3814381508190318031))).map Grid.toRows)
private def box17503_10_gram1832_run0 : Option (Grid 11) := box17503_10_gram1832_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1832_run0_eq : (box17503_10_gram1831_left.bind (run row17503Orientation.signs 8 0x95434381a25193a853a8a94384a1a3814381508190318031)) = box17503_10_gram1832_run0 := by decide +kernel

private def box17503_10_gram1832_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1832_run0.bind (run row17503Orientation.signs 4 0x95434381a25193a8))).map Grid.toRows)
private def box17503_10_gram1832_run8 : Option (Grid 11) := box17503_10_gram1832_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1832_run8_eq : (box17503_10_gram1832_run0.bind (run row17503Orientation.signs 4 0x95434381a25193a8)) = box17503_10_gram1832_run8 := by decide +kernel

private theorem box17503_10_gram1832_run : box17503_10_gram1831_left.bind (run row17503Orientation.signs 12 0x95434381a25193a853a8a94384a1a3814381508190318031) = box17503_10_gram1832_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x95434381a25193a853a8a94384a1a3814381508190318031 box17503_10_gram1832_run0_eq (box17503_10_gram1832_run8_eq)

private def box17503_10_gram1832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1832_run8 0 0 8 10 (-29854378347437) false).map Grid.toRows)
private def box17503_10_gram1832_left : Option (Grid 11) := box17503_10_gram1832_leftRows.map Grid.ofRows
private theorem box17503_10_gram1832_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1832_run8 0 0 8 10 (-29854378347437) false = box17503_10_gram1832_left := by decide +kernel

private def box17503_10_gram1832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1832_run8 0 0 8 10 (-29854378347437) true).map Grid.toRows)
private def box17503_10_gram1832_right : Option (Grid 11) := box17503_10_gram1832_rightRows.map Grid.ofRows
private theorem box17503_10_gram1832_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1832_run8 0 0 8 10 (-29854378347437) true = box17503_10_gram1832_right := by decide +kernel

private def box17503_10_gram1833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1832_left.bind (run row17503Orientation.signs 8 0x4098905250a140a1a041849095a840989285a943905292a14381a25182a0215095a851a850a891a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1833_run0 : Option (Grid 11) := box17503_10_gram1833_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1833_run0_eq : (box17503_10_gram1832_left.bind (run row17503Orientation.signs 8 0x4098905250a140a1a041849095a840989285a943905292a14381a25182a0215095a851a850a891a4a94384a140a1a381a081)) = box17503_10_gram1833_run0 := by decide +kernel

private def box17503_10_gram1833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1833_run0.bind (run row17503Orientation.signs 8 0x4098905250a140a1a041849095a840989285a943905292a14381a25182a0215095a8))).map Grid.toRows)
private def box17503_10_gram1833_run8 : Option (Grid 11) := box17503_10_gram1833_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1833_run8_eq : (box17503_10_gram1833_run0.bind (run row17503Orientation.signs 8 0x4098905250a140a1a041849095a840989285a943905292a14381a25182a0215095a8)) = box17503_10_gram1833_run8 := by decide +kernel

private def box17503_10_gram1833_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1833_run8.bind (run row17503Orientation.signs 8 0x4098905250a140a1a041849095a840989285))).map Grid.toRows)
private def box17503_10_gram1833_run16 : Option (Grid 11) := box17503_10_gram1833_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1833_run16_eq : (box17503_10_gram1833_run8.bind (run row17503Orientation.signs 8 0x4098905250a140a1a041849095a840989285)) = box17503_10_gram1833_run16 := by decide +kernel

private def box17503_10_gram1833_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1833_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_10_gram1833_run24 : Option (Grid 11) := box17503_10_gram1833_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1833_run24_eq : (box17503_10_gram1833_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_10_gram1833_run24 := by decide +kernel

private theorem box17503_10_gram1833_run : box17503_10_gram1832_left.bind (run row17503Orientation.signs 25 0x4098905250a140a1a041849095a840989285a943905292a14381a25182a0215095a851a850a891a4a94384a140a1a381a081) = box17503_10_gram1833_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4098905250a140a1a041849095a840989285a943905292a14381a25182a0215095a851a850a891a4a94384a140a1a381a081 box17503_10_gram1833_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4098905250a140a1a041849095a840989285a943905292a14381a25182a0215095a8 box17503_10_gram1833_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4098905250a140a1a041849095a840989285 box17503_10_gram1833_run16_eq (box17503_10_gram1833_run24_eq)))

def box17503_10_gram1833 : Tree 11 := .close 25 0x4098905250a140a1a041849095a840989285a943905292a14381a25182a0215095a851a850a891a4a94384a140a1a381a081
private theorem box17503_10_gram1833_checked : box17503_10_gram1833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1832_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1833_run (by decide +kernel)

private def box17503_10_gram1834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1832_right.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a182a051a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1834_run0 : Option (Grid 11) := box17503_10_gram1834_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1834_run0_eq : (box17503_10_gram1832_right.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a182a051a850a8a285a94384a140a1a381a081)) = box17503_10_gram1834_run0 := by decide +kernel

private def box17503_10_gram1834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1834_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a182a0))).map Grid.toRows)
private def box17503_10_gram1834_run8 : Option (Grid 11) := box17503_10_gram1834_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1834_run8_eq : (box17503_10_gram1834_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a182a0)) = box17503_10_gram1834_run8 := by decide +kernel

private theorem box17503_10_gram1834_run : box17503_10_gram1832_right.bind (run row17503Orientation.signs 16 0x84104098905295a89285954354a182a051a850a8a285a94384a140a1a381a081) = box17503_10_gram1834_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x84104098905295a89285954354a182a051a850a8a285a94384a140a1a381a081 box17503_10_gram1834_run0_eq (box17503_10_gram1834_run8_eq)

def box17503_10_gram1834 : Tree 11 := .close 16 0x84104098905295a89285954354a182a051a850a8a285a94384a140a1a381a081
private theorem box17503_10_gram1834_checked : box17503_10_gram1834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1832_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1834_run (by decide +kernel)

def box17503_10_gram1832 : Tree 11 := .split 12 0x95434381a25193a853a8a94384a1a3814381508190318031 8 10 (-29854378347437) box17503_10_gram1833 box17503_10_gram1834
private theorem box17503_10_gram1832_checked : box17503_10_gram1832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1831_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1832_run box17503_10_gram1832_left_eq box17503_10_gram1832_right_eq box17503_10_gram1833_checked box17503_10_gram1834_checked

private def box17503_10_gram1835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1831_right.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a083a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_10_gram1835_run0 : Option (Grid 11) := box17503_10_gram1835_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1835_run0_eq : (box17503_10_gram1831_right.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a083a94384a1a3814381a08150818031)) = box17503_10_gram1835_run0 := by decide +kernel

private def box17503_10_gram1835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1835_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8))).map Grid.toRows)
private def box17503_10_gram1835_run8 : Option (Grid 11) := box17503_10_gram1835_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1835_run8_eq : (box17503_10_gram1835_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8)) = box17503_10_gram1835_run8 := by decide +kernel

private def box17503_10_gram1835_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1835_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a25190315031215095a893a891a451a49183a943))).map Grid.toRows)
private def box17503_10_gram1835_run16 : Option (Grid 11) := box17503_10_gram1835_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1835_run16_eq : (box17503_10_gram1835_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a25190315031215095a893a891a451a49183a943)) = box17503_10_gram1835_run16 := by decide +kernel

private def box17503_10_gram1835_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1835_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a2519031))).map Grid.toRows)
private def box17503_10_gram1835_run24 : Option (Grid 11) := box17503_10_gram1835_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1835_run24_eq : (box17503_10_gram1835_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a2519031)) = box17503_10_gram1835_run24 := by decide +kernel

private def box17503_10_gram1835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1835_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a5))).map Grid.toRows)
private def box17503_10_gram1835_run32 : Option (Grid 11) := box17503_10_gram1835_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1835_run32_eq : (box17503_10_gram1835_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a5)) = box17503_10_gram1835_run32 := by decide +kernel

private def box17503_10_gram1835_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1835_run32.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041))).map Grid.toRows)
private def box17503_10_gram1835_run40 : Option (Grid 11) := box17503_10_gram1835_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1835_run40_eq : (box17503_10_gram1835_run32.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041)) = box17503_10_gram1835_run40 := by decide +kernel

private def box17503_10_gram1835_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1835_run40.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5))).map Grid.toRows)
private def box17503_10_gram1835_run48 : Option (Grid 11) := box17503_10_gram1835_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1835_run48_eq : (box17503_10_gram1835_run40.bind (run row17503Orientation.signs 8 0x84208410421082a921a992a8a298409882a5)) = box17503_10_gram1835_run48 := by decide +kernel

private def box17503_10_gram1835_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1835_run48.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_10_gram1835_run56 : Option (Grid 11) := box17503_10_gram1835_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1835_run56_eq : (box17503_10_gram1835_run48.bind (run row17503Orientation.signs 1 0x8420)) = box17503_10_gram1835_run56 := by decide +kernel

private theorem box17503_10_gram1835_run : box17503_10_gram1831_right.bind (run row17503Orientation.signs 57 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a083a94384a1a3814381a08150818031) = box17503_10_gram1835_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a083a94384a1a3814381a08150818031 box17503_10_gram1835_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8 box17503_10_gram1835_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a25190315031215095a893a891a451a49183a943 box17503_10_gram1835_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a2519031 box17503_10_gram1835_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a5 box17503_10_gram1835_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041 box17503_10_gram1835_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x84208410421082a921a992a8a298409882a5 box17503_10_gram1835_run48_eq (box17503_10_gram1835_run56_eq)))))))

def box17503_10_gram1835 : Tree 11 := .close 57 0x84208410421082a921a992a8a298409882a5829591a49052a2514251a94195415041849091802150913092a85098409884a582a58295905254a192a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a083a94384a1a3814381a08150818031
private theorem box17503_10_gram1835_checked : box17503_10_gram1835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1831_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1835_run (by decide +kernel)

def box17503_10_gram1831 : Tree 11 := .split 8 0x93a851a454a1a94191a451a451a884a1 1 8 (186794272551659) box17503_10_gram1832 box17503_10_gram1835
private theorem box17503_10_gram1831_checked : box17503_10_gram1831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1825_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1831_run box17503_10_gram1831_left_eq box17503_10_gram1831_right_eq box17503_10_gram1832_checked box17503_10_gram1835_checked

def box17503_10_gram1825 : Tree 11 := .split 4 0x84a554a151a851a4 8 10 (-36117040247765) box17503_10_gram1826 box17503_10_gram1831
private theorem box17503_10_gram1825_checked : box17503_10_gram1825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1824_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1825_run box17503_10_gram1825_left_eq box17503_10_gram1825_right_eq box17503_10_gram1826_checked box17503_10_gram1831_checked

private def box17503_10_gram1836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1824_right.bind (run row17503Orientation.signs 8 0x84a551a454a1a94151a891a451a4a031))).map Grid.toRows)
private def box17503_10_gram1836_run0 : Option (Grid 11) := box17503_10_gram1836_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1836_run0_eq : (box17503_10_gram1824_right.bind (run row17503Orientation.signs 8 0x84a551a454a1a94151a891a451a4a031)) = box17503_10_gram1836_run0 := by decide +kernel

private theorem box17503_10_gram1836_run : box17503_10_gram1824_right.bind (run row17503Orientation.signs 8 0x84a551a454a1a94151a891a451a4a031) = box17503_10_gram1836_run0 :=
  box17503_10_gram1836_run0_eq

private def box17503_10_gram1836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1836_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1836_left : Option (Grid 11) := box17503_10_gram1836_leftRows.map Grid.ofRows
private theorem box17503_10_gram1836_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1836_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1836_left := by decide +kernel

private def box17503_10_gram1836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1836_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1836_right : Option (Grid 11) := box17503_10_gram1836_rightRows.map Grid.ofRows
private theorem box17503_10_gram1836_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1836_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1836_right := by decide +kernel

private def box17503_10_gram1837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1836_left.bind (run row17503Orientation.signs 8 0x503193a884a551a4954354a14381a941a31093a853a891a851a884a1a381a081))).map Grid.toRows)
private def box17503_10_gram1837_run0 : Option (Grid 11) := box17503_10_gram1837_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1837_run0_eq : (box17503_10_gram1836_left.bind (run row17503Orientation.signs 8 0x503193a884a551a4954354a14381a941a31093a853a891a851a884a1a381a081)) = box17503_10_gram1837_run0 := by decide +kernel

private def box17503_10_gram1837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1837_run0.bind (run row17503Orientation.signs 8 0x503193a884a551a4954354a14381a941))).map Grid.toRows)
private def box17503_10_gram1837_run8 : Option (Grid 11) := box17503_10_gram1837_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1837_run8_eq : (box17503_10_gram1837_run0.bind (run row17503Orientation.signs 8 0x503193a884a551a4954354a14381a941)) = box17503_10_gram1837_run8 := by decide +kernel

private theorem box17503_10_gram1837_run : box17503_10_gram1836_left.bind (run row17503Orientation.signs 16 0x503193a884a551a4954354a14381a941a31093a853a891a851a884a1a381a081) = box17503_10_gram1837_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x503193a884a551a4954354a14381a941a31093a853a891a851a884a1a381a081 box17503_10_gram1837_run0_eq (box17503_10_gram1837_run8_eq)

private def box17503_10_gram1837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1837_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1837_left : Option (Grid 11) := box17503_10_gram1837_leftRows.map Grid.ofRows
private theorem box17503_10_gram1837_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1837_run8 0 0 1 8 (186794272551659) false = box17503_10_gram1837_left := by decide +kernel

private def box17503_10_gram1837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1837_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1837_right : Option (Grid 11) := box17503_10_gram1837_rightRows.map Grid.ofRows
private theorem box17503_10_gram1837_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1837_run8 0 0 1 8 (186794272551659) true = box17503_10_gram1837_right := by decide +kernel

private def box17503_10_gram1838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1837_left.bind (run row17503Orientation.signs 8 0x321021544293924342512130321093a832a8429682a5829592a3a94354a14381a251215064a995a893a851a850a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_10_gram1838_run0 : Option (Grid 11) := box17503_10_gram1838_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1838_run0_eq : (box17503_10_gram1837_left.bind (run row17503Orientation.signs 8 0x321021544293924342512130321093a832a8429682a5829592a3a94354a14381a251215064a995a893a851a850a8a94384a1a3814381a08150818031)) = box17503_10_gram1838_run0 := by decide +kernel

private def box17503_10_gram1838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1838_run0.bind (run row17503Orientation.signs 8 0x321021544293924342512130321093a832a8429682a5829592a3a94354a14381a251215064a995a893a851a8))).map Grid.toRows)
private def box17503_10_gram1838_run8 : Option (Grid 11) := box17503_10_gram1838_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1838_run8_eq : (box17503_10_gram1838_run0.bind (run row17503Orientation.signs 8 0x321021544293924342512130321093a832a8429682a5829592a3a94354a14381a251215064a995a893a851a8)) = box17503_10_gram1838_run8 := by decide +kernel

private def box17503_10_gram1838_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1838_run8.bind (run row17503Orientation.signs 8 0x321021544293924342512130321093a832a8429682a5829592a3a943))).map Grid.toRows)
private def box17503_10_gram1838_run16 : Option (Grid 11) := box17503_10_gram1838_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1838_run16_eq : (box17503_10_gram1838_run8.bind (run row17503Orientation.signs 8 0x321021544293924342512130321093a832a8429682a5829592a3a943)) = box17503_10_gram1838_run16 := by decide +kernel

private def box17503_10_gram1838_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1838_run16.bind (run row17503Orientation.signs 6 0x321021544293924342512130))).map Grid.toRows)
private def box17503_10_gram1838_run24 : Option (Grid 11) := box17503_10_gram1838_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1838_run24_eq : (box17503_10_gram1838_run16.bind (run row17503Orientation.signs 6 0x321021544293924342512130)) = box17503_10_gram1838_run24 := by decide +kernel

private theorem box17503_10_gram1838_run : box17503_10_gram1837_left.bind (run row17503Orientation.signs 30 0x321021544293924342512130321093a832a8429682a5829592a3a94354a14381a251215064a995a893a851a850a8a94384a1a3814381a08150818031) = box17503_10_gram1838_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321021544293924342512130321093a832a8429682a5829592a3a94354a14381a251215064a995a893a851a850a8a94384a1a3814381a08150818031 box17503_10_gram1838_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321021544293924342512130321093a832a8429682a5829592a3a94354a14381a251215064a995a893a851a8 box17503_10_gram1838_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321021544293924342512130321093a832a8429682a5829592a3a943 box17503_10_gram1838_run16_eq (box17503_10_gram1838_run24_eq)))

def box17503_10_gram1838 : Tree 11 := .close 30 0x321021544293924342512130321093a832a8429682a5829592a3a94354a14381a251215064a995a893a851a850a8a94384a1a3814381a08150818031
private theorem box17503_10_gram1838_checked : box17503_10_gram1838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1837_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1838_run (by decide +kernel)

private def box17503_10_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1837_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_10_gram1839_run0 : Option (Grid 11) := box17503_10_gram1839_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1839_run0_eq : (box17503_10_gram1837_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_10_gram1839_run0 := by decide +kernel

private theorem box17503_10_gram1839_run : box17503_10_gram1837_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_10_gram1839_run0 :=
  box17503_10_gram1839_run0_eq

def box17503_10_gram1839 : Tree 11 := .close 1 0x8051
private theorem box17503_10_gram1839_checked : box17503_10_gram1839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1837_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1839_run (by decide +kernel)

def box17503_10_gram1837 : Tree 11 := .split 16 0x503193a884a551a4954354a14381a941a31093a853a891a851a884a1a381a081 1 8 (186794272551659) box17503_10_gram1838 box17503_10_gram1839
private theorem box17503_10_gram1837_checked : box17503_10_gram1837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1836_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1837_run box17503_10_gram1837_left_eq box17503_10_gram1837_right_eq box17503_10_gram1838_checked box17503_10_gram1839_checked

private def box17503_10_gram1840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1836_right.bind (run row17503Orientation.signs 8 0x503193a884a554a1a94191a451a454a153a891a851a8))).map Grid.toRows)
private def box17503_10_gram1840_run0 : Option (Grid 11) := box17503_10_gram1840_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1840_run0_eq : (box17503_10_gram1836_right.bind (run row17503Orientation.signs 8 0x503193a884a554a1a94191a451a454a153a891a851a8)) = box17503_10_gram1840_run0 := by decide +kernel

private def box17503_10_gram1840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1840_run0.bind (run row17503Orientation.signs 3 0x503193a884a5))).map Grid.toRows)
private def box17503_10_gram1840_run8 : Option (Grid 11) := box17503_10_gram1840_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1840_run8_eq : (box17503_10_gram1840_run0.bind (run row17503Orientation.signs 3 0x503193a884a5)) = box17503_10_gram1840_run8 := by decide +kernel

private theorem box17503_10_gram1840_run : box17503_10_gram1836_right.bind (run row17503Orientation.signs 11 0x503193a884a554a1a94191a451a454a153a891a851a8) = box17503_10_gram1840_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x503193a884a554a1a94191a451a454a153a891a851a8 box17503_10_gram1840_run0_eq (box17503_10_gram1840_run8_eq)

private def box17503_10_gram1840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1840_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1840_left : Option (Grid 11) := box17503_10_gram1840_leftRows.map Grid.ofRows
private theorem box17503_10_gram1840_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1840_run8 0 0 1 8 (186794272551659) false = box17503_10_gram1840_left := by decide +kernel

private def box17503_10_gram1840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1840_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1840_right : Option (Grid 11) := box17503_10_gram1840_rightRows.map Grid.ofRows
private theorem box17503_10_gram1840_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1840_run8 0 0 1 8 (186794272551659) true = box17503_10_gram1840_right := by decide +kernel

private def box17503_10_gram1841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1840_left.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a451a4a943905292a140a14381a25190315031215095a893a851a891a4a083a943954384a1a38153814381a08150818031))).map Grid.toRows)
private def box17503_10_gram1841_run0 : Option (Grid 11) := box17503_10_gram1841_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1841_run0_eq : (box17503_10_gram1840_left.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a451a4a943905292a140a14381a25190315031215095a893a851a891a4a083a943954384a1a38153814381a08150818031)) = box17503_10_gram1841_run0 := by decide +kernel

private def box17503_10_gram1841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1841_run0.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a451a4a943905292a140a14381a25190315031215095a893a851a891a4a083a943))).map Grid.toRows)
private def box17503_10_gram1841_run8 : Option (Grid 11) := box17503_10_gram1841_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1841_run8_eq : (box17503_10_gram1841_run0.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a451a4a943905292a140a14381a25190315031215095a893a851a891a4a083a943)) = box17503_10_gram1841_run8 := by decide +kernel

private def box17503_10_gram1841_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1841_run8.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a451a4a943905292a140a14381a2519031))).map Grid.toRows)
private def box17503_10_gram1841_run16 : Option (Grid 11) := box17503_10_gram1841_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1841_run16_eq : (box17503_10_gram1841_run8.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a451a4a943905292a140a14381a2519031)) = box17503_10_gram1841_run16 := by decide +kernel

private def box17503_10_gram1841_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1841_run16.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a4))).map Grid.toRows)
private def box17503_10_gram1841_run24 : Option (Grid 11) := box17503_10_gram1841_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1841_run24_eq : (box17503_10_gram1841_run16.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a4)) = box17503_10_gram1841_run24 := by decide +kernel

private def box17503_10_gram1841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1841_run24.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381))).map Grid.toRows)
private def box17503_10_gram1841_run32 : Option (Grid 11) := box17503_10_gram1841_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1841_run32_eq : (box17503_10_gram1841_run24.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381)) = box17503_10_gram1841_run32 := by decide +kernel

private def box17503_10_gram1841_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1841_run32.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a3103210))).map Grid.toRows)
private def box17503_10_gram1841_run40 : Option (Grid 11) := box17503_10_gram1841_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1841_run40_eq : (box17503_10_gram1841_run32.bind (run row17503Orientation.signs 8 0xa932a251a941329091302130a3103210)) = box17503_10_gram1841_run40 := by decide +kernel

private theorem box17503_10_gram1841_run : box17503_10_gram1840_left.bind (run row17503Orientation.signs 48 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a451a4a943905292a140a14381a25190315031215095a893a851a891a4a083a943954384a1a38153814381a08150818031) = box17503_10_gram1841_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a451a4a943905292a140a14381a25190315031215095a893a851a891a4a083a943954384a1a38153814381a08150818031 box17503_10_gram1841_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a451a4a943905292a140a14381a25190315031215095a893a851a891a4a083a943 box17503_10_gram1841_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a451a4a943905292a140a14381a2519031 box17503_10_gram1841_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a4 box17503_10_gram1841_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381 box17503_10_gram1841_run32_eq (box17503_10_gram1841_run40_eq)))))

def box17503_10_gram1841 : Tree 11 := .close 48 0xa932a251a941329091302130a310321032a993a892a890a8a098a94390524381a2518490215095a892a882a5829591a451a4a943905292a140a14381a25190315031215095a893a851a891a4a083a943954384a1a38153814381a08150818031
private theorem box17503_10_gram1841_checked : box17503_10_gram1841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1840_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1841_run (by decide +kernel)

private def box17503_10_gram1842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1840_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_10_gram1842_run0 : Option (Grid 11) := box17503_10_gram1842_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1842_run0_eq : (box17503_10_gram1840_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_10_gram1842_run0 := by decide +kernel

private theorem box17503_10_gram1842_run : box17503_10_gram1840_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_10_gram1842_run0 :=
  box17503_10_gram1842_run0_eq

def box17503_10_gram1842 : Tree 11 := .close 1 0x8051
private theorem box17503_10_gram1842_checked : box17503_10_gram1842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1840_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1842_run (by decide +kernel)

def box17503_10_gram1840 : Tree 11 := .split 11 0x503193a884a554a1a94191a451a454a153a891a851a8 1 8 (186794272551659) box17503_10_gram1841 box17503_10_gram1842
private theorem box17503_10_gram1840_checked : box17503_10_gram1840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1836_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1840_run box17503_10_gram1840_left_eq box17503_10_gram1840_right_eq box17503_10_gram1841_checked box17503_10_gram1842_checked

def box17503_10_gram1836 : Tree 11 := .split 8 0x84a551a454a1a94151a891a451a4a031 8 10 (-36117040247765) box17503_10_gram1837 box17503_10_gram1840
private theorem box17503_10_gram1836_checked : box17503_10_gram1836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1824_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1836_run box17503_10_gram1836_left_eq box17503_10_gram1836_right_eq box17503_10_gram1837_checked box17503_10_gram1840_checked

def box17503_10_gram1824 : Tree 11 := .split 2 0x938191a8 1 10 (161370278254329) box17503_10_gram1825 box17503_10_gram1836
theorem box17503_10_gram1824_checked : box17503_10_gram1824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1806_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1824_run box17503_10_gram1824_left_eq box17503_10_gram1824_right_eq box17503_10_gram1825_checked box17503_10_gram1836_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
