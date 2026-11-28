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
private def box17503_10_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1690_right.bind (run row17503Orientation.signs 8 0x519891a451a4938191a8a08184318031))).map Grid.toRows)
private def box17503_10_gram1708_run0 : Option (Grid 11) := box17503_10_gram1708_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1708_run0_eq : (box17503_10_gram1690_right.bind (run row17503Orientation.signs 8 0x519891a451a4938191a8a08184318031)) = box17503_10_gram1708_run0 := by decide +kernel

private theorem box17503_10_gram1708_run : box17503_10_gram1690_right.bind (run row17503Orientation.signs 8 0x519891a451a4938191a8a08184318031) = box17503_10_gram1708_run0 :=
  box17503_10_gram1708_run0_eq

private def box17503_10_gram1708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1708_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1708_left : Option (Grid 11) := box17503_10_gram1708_leftRows.map Grid.ofRows
private theorem box17503_10_gram1708_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1708_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1708_left := by decide +kernel

private def box17503_10_gram1708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1708_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1708_right : Option (Grid 11) := box17503_10_gram1708_rightRows.map Grid.ofRows
private theorem box17503_10_gram1708_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1708_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1708_right := by decide +kernel

private def box17503_10_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1708_left.bind (run row17503Orientation.signs 8 0x954393a853a891a451a454a14381a941a31091a451a484a154a140a1a941a031))).map Grid.toRows)
private def box17503_10_gram1709_run0 : Option (Grid 11) := box17503_10_gram1709_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1709_run0_eq : (box17503_10_gram1708_left.bind (run row17503Orientation.signs 8 0x954393a853a891a451a454a14381a941a31091a451a484a154a140a1a941a031)) = box17503_10_gram1709_run0 := by decide +kernel

private def box17503_10_gram1709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1709_run0.bind (run row17503Orientation.signs 8 0x954393a853a891a451a454a14381a941))).map Grid.toRows)
private def box17503_10_gram1709_run8 : Option (Grid 11) := box17503_10_gram1709_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1709_run8_eq : (box17503_10_gram1709_run0.bind (run row17503Orientation.signs 8 0x954393a853a891a451a454a14381a941)) = box17503_10_gram1709_run8 := by decide +kernel

private theorem box17503_10_gram1709_run : box17503_10_gram1708_left.bind (run row17503Orientation.signs 16 0x954393a853a891a451a454a14381a941a31091a451a484a154a140a1a941a031) = box17503_10_gram1709_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x954393a853a891a451a454a14381a941a31091a451a484a154a140a1a941a031 box17503_10_gram1709_run0_eq (box17503_10_gram1709_run8_eq)

private def box17503_10_gram1709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1709_run8 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1709_left : Option (Grid 11) := box17503_10_gram1709_leftRows.map Grid.ofRows
private theorem box17503_10_gram1709_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1709_run8 0 0 8 10 (-61167687849078) false = box17503_10_gram1709_left := by decide +kernel

private def box17503_10_gram1709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1709_run8 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1709_right : Option (Grid 11) := box17503_10_gram1709_rightRows.map Grid.ofRows
private theorem box17503_10_gram1709_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1709_run8 0 0 8 10 (-61167687849078) true = box17503_10_gram1709_right := by decide +kernel

private def box17503_10_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1709_left.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a892a832a882a58295928591a4a251a9419031215095a882a591a451a454a1a251a9412150a31091a851a850a850a1a081))).map Grid.toRows)
private def box17503_10_gram1710_run0 : Option (Grid 11) := box17503_10_gram1710_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1710_run0_eq : (box17503_10_gram1709_left.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a892a832a882a58295928591a4a251a9419031215095a882a591a451a454a1a251a9412150a31091a851a850a850a1a081)) = box17503_10_gram1710_run0 := by decide +kernel

private def box17503_10_gram1710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1710_run0.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a892a832a882a58295928591a4a251a9419031215095a882a591a451a454a1a251))).map Grid.toRows)
private def box17503_10_gram1710_run8 : Option (Grid 11) := box17503_10_gram1710_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1710_run8_eq : (box17503_10_gram1710_run0.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a892a832a882a58295928591a4a251a9419031215095a882a591a451a454a1a251)) = box17503_10_gram1710_run8 := by decide +kernel

private def box17503_10_gram1710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1710_run8.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a892a832a882a58295928591a4a251a941))).map Grid.toRows)
private def box17503_10_gram1710_run16 : Option (Grid 11) := box17503_10_gram1710_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1710_run16_eq : (box17503_10_gram1710_run8.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a892a832a882a58295928591a4a251a941)) = box17503_10_gram1710_run16 := by decide +kernel

private def box17503_10_gram1710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1710_run16.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a8))).map Grid.toRows)
private def box17503_10_gram1710_run24 : Option (Grid 11) := box17503_10_gram1710_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1710_run24_eq : (box17503_10_gram1710_run16.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a8)) = box17503_10_gram1710_run24 := by decide +kernel

private def box17503_10_gram1710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1710_run24.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a86598))).map Grid.toRows)
private def box17503_10_gram1710_run32 : Option (Grid 11) := box17503_10_gram1710_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1710_run32_eq : (box17503_10_gram1710_run24.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a86598)) = box17503_10_gram1710_run32 := by decide +kernel

private def box17503_10_gram1710_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1710_run32.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a285619461529052))).map Grid.toRows)
private def box17503_10_gram1710_run40 : Option (Grid 11) := box17503_10_gram1710_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1710_run40_eq : (box17503_10_gram1710_run32.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a285619461529052)) = box17503_10_gram1710_run40 := by decide +kernel

private def box17503_10_gram1710_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1710_run40.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a9))).map Grid.toRows)
private def box17503_10_gram1710_run48 : Option (Grid 11) := box17503_10_gram1710_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1710_run48_eq : (box17503_10_gram1710_run40.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a9)) = box17503_10_gram1710_run48 := by decide +kernel

private def box17503_10_gram1710_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1710_run48.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231))).map Grid.toRows)
private def box17503_10_gram1710_run56 : Option (Grid 11) := box17503_10_gram1710_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1710_run56_eq : (box17503_10_gram1710_run48.bind (run row17503Orientation.signs 8 0x806440938692649260929052605292a16451a2514251a9418231)) = box17503_10_gram1710_run56 := by decide +kernel

private def box17503_10_gram1710_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1710_run56.bind (run row17503Orientation.signs 5 0x80644093869264926092))).map Grid.toRows)
private def box17503_10_gram1710_run64 : Option (Grid 11) := box17503_10_gram1710_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1710_run64_eq : (box17503_10_gram1710_run56.bind (run row17503Orientation.signs 5 0x80644093869264926092)) = box17503_10_gram1710_run64 := by decide +kernel

private theorem box17503_10_gram1710_run : box17503_10_gram1709_left.bind (run row17503Orientation.signs 69 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a892a832a882a58295928591a4a251a9419031215095a882a591a451a454a1a251a9412150a31091a851a850a850a1a081) = box17503_10_gram1710_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a892a832a882a58295928591a4a251a9419031215095a882a591a451a454a1a251a9412150a31091a851a850a850a1a081 box17503_10_gram1710_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a892a832a882a58295928591a4a251a9419031215095a882a591a451a454a1a251 box17503_10_gram1710_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a892a832a882a58295928591a4a251a941 box17503_10_gram1710_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a8 box17503_10_gram1710_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a86598 box17503_10_gram1710_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a285619461529052 box17503_10_gram1710_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a9 box17503_10_gram1710_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x806440938692649260929052605292a16451a2514251a9418231 box17503_10_gram1710_run56_eq (box17503_10_gram1710_run64_eq))))))))

def box17503_10_gram1710 : Tree 11 := .close 69 0x806440938692649260929052605292a16451a2514251a9418231903165215021849091302130321082a932a85098429682a5a28561946152905292a1a25150212130321064a932a8659882a58295a285a2512130321095a893a892a832a882a58295928591a4a251a9419031215095a882a591a451a454a1a251a9412150a31091a851a850a850a1a081
private theorem box17503_10_gram1710_checked : box17503_10_gram1710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1709_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1710_run (by decide +kernel)

private def box17503_10_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1709_right.bind (run row17503Orientation.signs 4 0x84a554a1503151a8))).map Grid.toRows)
private def box17503_10_gram1711_run0 : Option (Grid 11) := box17503_10_gram1711_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1711_run0_eq : (box17503_10_gram1709_right.bind (run row17503Orientation.signs 4 0x84a554a1503151a8)) = box17503_10_gram1711_run0 := by decide +kernel

private theorem box17503_10_gram1711_run : box17503_10_gram1709_right.bind (run row17503Orientation.signs 4 0x84a554a1503151a8) = box17503_10_gram1711_run0 :=
  box17503_10_gram1711_run0_eq

private def box17503_10_gram1711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1711_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1711_left : Option (Grid 11) := box17503_10_gram1711_leftRows.map Grid.ofRows
private theorem box17503_10_gram1711_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1711_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1711_left := by decide +kernel

private def box17503_10_gram1711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1711_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1711_right : Option (Grid 11) := box17503_10_gram1711_rightRows.map Grid.ofRows
private theorem box17503_10_gram1711_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1711_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1711_right := by decide +kernel

private def box17503_10_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1711_left.bind (run row17503Orientation.signs 8 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a892a8509882a58295a9439052a2519031928595a893a882a551a4a94354a14381a25193a851a8a94384a1a38143818031))).map Grid.toRows)
private def box17503_10_gram1712_run0 : Option (Grid 11) := box17503_10_gram1712_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1712_run0_eq : (box17503_10_gram1711_left.bind (run row17503Orientation.signs 8 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a892a8509882a58295a9439052a2519031928595a893a882a551a4a94354a14381a25193a851a8a94384a1a38143818031)) = box17503_10_gram1712_run0 := by decide +kernel

private def box17503_10_gram1712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1712_run0.bind (run row17503Orientation.signs 8 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a892a8509882a58295a9439052a2519031928595a893a882a551a4a94354a14381))).map Grid.toRows)
private def box17503_10_gram1712_run8 : Option (Grid 11) := box17503_10_gram1712_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1712_run8_eq : (box17503_10_gram1712_run0.bind (run row17503Orientation.signs 8 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a892a8509882a58295a9439052a2519031928595a893a882a551a4a94354a14381)) = box17503_10_gram1712_run8 := by decide +kernel

private def box17503_10_gram1712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1712_run8.bind (run row17503Orientation.signs 8 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a892a8509882a58295a9439052a2519031))).map Grid.toRows)
private def box17503_10_gram1712_run16 : Option (Grid 11) := box17503_10_gram1712_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1712_run16_eq : (box17503_10_gram1712_run8.bind (run row17503Orientation.signs 8 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a892a8509882a58295a9439052a2519031)) = box17503_10_gram1712_run16 := by decide +kernel

private def box17503_10_gram1712_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1712_run16.bind (run row17503Orientation.signs 8 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a8))).map Grid.toRows)
private def box17503_10_gram1712_run24 : Option (Grid 11) := box17503_10_gram1712_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1712_run24_eq : (box17503_10_gram1712_run16.bind (run row17503Orientation.signs 8 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a8)) = box17503_10_gram1712_run24 := by decide +kernel

private def box17503_10_gram1712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1712_run24.bind (run row17503Orientation.signs 8 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a8))).map Grid.toRows)
private def box17503_10_gram1712_run32 : Option (Grid 11) := box17503_10_gram1712_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1712_run32_eq : (box17503_10_gram1712_run24.bind (run row17503Orientation.signs 8 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a8)) = box17503_10_gram1712_run32 := by decide +kernel

private def box17503_10_gram1712_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1712_run32.bind (run row17503Orientation.signs 8 0x5098905292a882a5a25121505098905292a85098a285))).map Grid.toRows)
private def box17503_10_gram1712_run40 : Option (Grid 11) := box17503_10_gram1712_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1712_run40_eq : (box17503_10_gram1712_run32.bind (run row17503Orientation.signs 8 0x5098905292a882a5a25121505098905292a85098a285)) = box17503_10_gram1712_run40 := by decide +kernel

private def box17503_10_gram1712_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1712_run40.bind (run row17503Orientation.signs 3 0x5098905292a8))).map Grid.toRows)
private def box17503_10_gram1712_run48 : Option (Grid 11) := box17503_10_gram1712_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1712_run48_eq : (box17503_10_gram1712_run40.bind (run row17503Orientation.signs 3 0x5098905292a8)) = box17503_10_gram1712_run48 := by decide +kernel

private theorem box17503_10_gram1712_run : box17503_10_gram1711_left.bind (run row17503Orientation.signs 51 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a892a8509882a58295a9439052a2519031928595a893a882a551a4a94354a14381a25193a851a8a94384a1a38143818031) = box17503_10_gram1712_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a892a8509882a58295a9439052a2519031928595a893a882a551a4a94354a14381a25193a851a8a94384a1a38143818031 box17503_10_gram1712_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a892a8509882a58295a9439052a2519031928595a893a882a551a4a94354a14381 box17503_10_gram1712_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a892a8509882a58295a9439052a2519031 box17503_10_gram1712_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a8 box17503_10_gram1712_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a8 box17503_10_gram1712_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x5098905292a882a5a25121505098905292a85098a285 box17503_10_gram1712_run40_eq (box17503_10_gram1712_run48_eq))))))

private def box17503_10_gram1712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1712_run48 0 0 8 10 (-54905025948750) false).map Grid.toRows)
private def box17503_10_gram1712_left : Option (Grid 11) := box17503_10_gram1712_leftRows.map Grid.ofRows
private theorem box17503_10_gram1712_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1712_run48 0 0 8 10 (-54905025948750) false = box17503_10_gram1712_left := by decide +kernel

private def box17503_10_gram1712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1712_run48 0 0 8 10 (-54905025948750) true).map Grid.toRows)
private def box17503_10_gram1712_right : Option (Grid 11) := box17503_10_gram1712_rightRows.map Grid.ofRows
private theorem box17503_10_gram1712_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1712_run48 0 0 8 10 (-54905025948750) true = box17503_10_gram1712_right := by decide +kernel

private def box17503_10_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1712_left.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321095a832a882a5829591a451a4a943905254a192a14351a2519031502191802130321095a893a853a832a891a851a882a5a28591a4a943a381a2512150))).map Grid.toRows)
private def box17503_10_gram1713_run0 : Option (Grid 11) := box17503_10_gram1713_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1713_run0_eq : (box17503_10_gram1712_left.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321095a832a882a5829591a451a4a943905254a192a14351a2519031502191802130321095a893a853a832a891a851a882a5a28591a4a943a381a2512150)) = box17503_10_gram1713_run0 := by decide +kernel

private def box17503_10_gram1713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1713_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321095a832a882a5829591a451a4a943905254a192a14351a2519031502191802130321095a893a853a832a891a8))).map Grid.toRows)
private def box17503_10_gram1713_run8 : Option (Grid 11) := box17503_10_gram1713_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1713_run8_eq : (box17503_10_gram1713_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321095a832a882a5829591a451a4a943905254a192a14351a2519031502191802130321095a893a853a832a891a8)) = box17503_10_gram1713_run8 := by decide +kernel

private def box17503_10_gram1713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1713_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321095a832a882a5829591a451a4a943905254a192a14351a25190315021))).map Grid.toRows)
private def box17503_10_gram1713_run16 : Option (Grid 11) := box17503_10_gram1713_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1713_run16_eq : (box17503_10_gram1713_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321095a832a882a5829591a451a4a943905254a192a14351a25190315021)) = box17503_10_gram1713_run16 := by decide +kernel

private def box17503_10_gram1713_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1713_run16.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321095a832a882a5829591a451a4))).map Grid.toRows)
private def box17503_10_gram1713_run24 : Option (Grid 11) := box17503_10_gram1713_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1713_run24_eq : (box17503_10_gram1713_run16.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321095a832a882a5829591a451a4)) = box17503_10_gram1713_run24 := by decide +kernel

private def box17503_10_gram1713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1713_run24.bind (run row17503Orientation.signs 5 0xa291a2519251a9419180))).map Grid.toRows)
private def box17503_10_gram1713_run32 : Option (Grid 11) := box17503_10_gram1713_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1713_run32_eq : (box17503_10_gram1713_run24.bind (run row17503Orientation.signs 5 0xa291a2519251a9419180)) = box17503_10_gram1713_run32 := by decide +kernel

private theorem box17503_10_gram1713_run : box17503_10_gram1712_left.bind (run row17503Orientation.signs 37 0xa291a2519251a94191802130321095a832a882a5829591a451a4a943905254a192a14351a2519031502191802130321095a893a853a832a891a851a882a5a28591a4a943a381a2512150) = box17503_10_gram1713_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa291a2519251a94191802130321095a832a882a5829591a451a4a943905254a192a14351a2519031502191802130321095a893a853a832a891a851a882a5a28591a4a943a381a2512150 box17503_10_gram1713_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa291a2519251a94191802130321095a832a882a5829591a451a4a943905254a192a14351a2519031502191802130321095a893a853a832a891a8 box17503_10_gram1713_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a2519251a94191802130321095a832a882a5829591a451a4a943905254a192a14351a25190315021 box17503_10_gram1713_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a2519251a94191802130321095a832a882a5829591a451a4 box17503_10_gram1713_run24_eq (box17503_10_gram1713_run32_eq))))

def box17503_10_gram1713 : Tree 11 := .close 37 0xa291a2519251a94191802130321095a832a882a5829591a451a4a943905254a192a14351a2519031502191802130321095a893a853a832a891a851a882a5a28591a4a943a381a2512150
private theorem box17503_10_gram1713_checked : box17503_10_gram1713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1712_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1713_run (by decide +kernel)

private def box17503_10_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1712_right.bind (run row17503Orientation.signs 8 0x21a4429392a1a25142512130321093a832a8429682a582959285a9434381a2512130321064a995a832a851a882a5a285a94384a1a381a2512150))).map Grid.toRows)
private def box17503_10_gram1714_run0 : Option (Grid 11) := box17503_10_gram1714_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1714_run0_eq : (box17503_10_gram1712_right.bind (run row17503Orientation.signs 8 0x21a4429392a1a25142512130321093a832a8429682a582959285a9434381a2512130321064a995a832a851a882a5a285a94384a1a381a2512150)) = box17503_10_gram1714_run0 := by decide +kernel

private def box17503_10_gram1714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1714_run0.bind (run row17503Orientation.signs 8 0x21a4429392a1a25142512130321093a832a8429682a582959285a9434381a2512130321064a995a832a8))).map Grid.toRows)
private def box17503_10_gram1714_run8 : Option (Grid 11) := box17503_10_gram1714_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1714_run8_eq : (box17503_10_gram1714_run0.bind (run row17503Orientation.signs 8 0x21a4429392a1a25142512130321093a832a8429682a582959285a9434381a2512130321064a995a832a8)) = box17503_10_gram1714_run8 := by decide +kernel

private def box17503_10_gram1714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1714_run8.bind (run row17503Orientation.signs 8 0x21a4429392a1a25142512130321093a832a8429682a582959285))).map Grid.toRows)
private def box17503_10_gram1714_run16 : Option (Grid 11) := box17503_10_gram1714_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1714_run16_eq : (box17503_10_gram1714_run8.bind (run row17503Orientation.signs 8 0x21a4429392a1a25142512130321093a832a8429682a582959285)) = box17503_10_gram1714_run16 := by decide +kernel

private def box17503_10_gram1714_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1714_run16.bind (run row17503Orientation.signs 5 0x21a4429392a1a2514251))).map Grid.toRows)
private def box17503_10_gram1714_run24 : Option (Grid 11) := box17503_10_gram1714_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1714_run24_eq : (box17503_10_gram1714_run16.bind (run row17503Orientation.signs 5 0x21a4429392a1a2514251)) = box17503_10_gram1714_run24 := by decide +kernel

private theorem box17503_10_gram1714_run : box17503_10_gram1712_right.bind (run row17503Orientation.signs 29 0x21a4429392a1a25142512130321093a832a8429682a582959285a9434381a2512130321064a995a832a851a882a5a285a94384a1a381a2512150) = box17503_10_gram1714_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a4429392a1a25142512130321093a832a8429682a582959285a9434381a2512130321064a995a832a851a882a5a285a94384a1a381a2512150 box17503_10_gram1714_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a4429392a1a25142512130321093a832a8429682a582959285a9434381a2512130321064a995a832a8 box17503_10_gram1714_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a4429392a1a25142512130321093a832a8429682a582959285 box17503_10_gram1714_run16_eq (box17503_10_gram1714_run24_eq)))

def box17503_10_gram1714 : Tree 11 := .close 29 0x21a4429392a1a25142512130321093a832a8429682a582959285a9434381a2512130321064a995a832a851a882a5a285a94384a1a381a2512150
private theorem box17503_10_gram1714_checked : box17503_10_gram1714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1712_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1714_run (by decide +kernel)

def box17503_10_gram1712 : Tree 11 := .split 51 0x5098905292a882a5a25121505098905292a85098a2859052a251215050988295905295a893a892a850988295a285a943905295a893a892a8509882a58295a9439052a2519031928595a893a882a551a4a94354a14381a25193a851a8a94384a1a38143818031 8 10 (-54905025948750) box17503_10_gram1713 box17503_10_gram1714
private theorem box17503_10_gram1712_checked : box17503_10_gram1712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1711_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1712_run box17503_10_gram1712_left_eq box17503_10_gram1712_right_eq box17503_10_gram1713_checked box17503_10_gram1714_checked

private def box17503_10_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1711_right.bind (run row17503Orientation.signs 8 0x321021a93294a293a9434351a251925142512130321032a993a892a882a5829591a492a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a081))).map Grid.toRows)
private def box17503_10_gram1715_run0 : Option (Grid 11) := box17503_10_gram1715_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1715_run0_eq : (box17503_10_gram1711_right.bind (run row17503Orientation.signs 8 0x321021a93294a293a9434351a251925142512130321032a993a892a882a5829591a492a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a081)) = box17503_10_gram1715_run0 := by decide +kernel

private def box17503_10_gram1715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1715_run0.bind (run row17503Orientation.signs 8 0x321021a93294a293a9434351a251925142512130321032a993a892a882a5829591a492a3a94354a14351a251215095a893a8))).map Grid.toRows)
private def box17503_10_gram1715_run8 : Option (Grid 11) := box17503_10_gram1715_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1715_run8_eq : (box17503_10_gram1715_run0.bind (run row17503Orientation.signs 8 0x321021a93294a293a9434351a251925142512130321032a993a892a882a5829591a492a3a94354a14351a251215095a893a8)) = box17503_10_gram1715_run8 := by decide +kernel

private def box17503_10_gram1715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1715_run8.bind (run row17503Orientation.signs 8 0x321021a93294a293a9434351a251925142512130321032a993a892a882a5829591a4))).map Grid.toRows)
private def box17503_10_gram1715_run16 : Option (Grid 11) := box17503_10_gram1715_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1715_run16_eq : (box17503_10_gram1715_run8.bind (run row17503Orientation.signs 8 0x321021a93294a293a9434351a251925142512130321032a993a892a882a5829591a4)) = box17503_10_gram1715_run16 := by decide +kernel

private def box17503_10_gram1715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1715_run16.bind (run row17503Orientation.signs 8 0x321021a93294a293a9434351a25192514251))).map Grid.toRows)
private def box17503_10_gram1715_run24 : Option (Grid 11) := box17503_10_gram1715_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1715_run24_eq : (box17503_10_gram1715_run16.bind (run row17503Orientation.signs 8 0x321021a93294a293a9434351a25192514251)) = box17503_10_gram1715_run24 := by decide +kernel

private def box17503_10_gram1715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1715_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_10_gram1715_run32 : Option (Grid 11) := box17503_10_gram1715_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1715_run32_eq : (box17503_10_gram1715_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_10_gram1715_run32 := by decide +kernel

private theorem box17503_10_gram1715_run : box17503_10_gram1711_right.bind (run row17503Orientation.signs 33 0x321021a93294a293a9434351a251925142512130321032a993a892a882a5829591a492a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a081) = box17503_10_gram1715_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321021a93294a293a9434351a251925142512130321032a993a892a882a5829591a492a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a081 box17503_10_gram1715_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a93294a293a9434351a251925142512130321032a993a892a882a5829591a492a3a94354a14351a251215095a893a8 box17503_10_gram1715_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a93294a293a9434351a251925142512130321032a993a892a882a5829591a4 box17503_10_gram1715_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a93294a293a9434351a25192514251 box17503_10_gram1715_run24_eq (box17503_10_gram1715_run32_eq))))

def box17503_10_gram1715 : Tree 11 := .close 33 0x321021a93294a293a9434351a251925142512130321032a993a892a882a5829591a492a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a081
private theorem box17503_10_gram1715_checked : box17503_10_gram1715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1711_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1715_run (by decide +kernel)

def box17503_10_gram1711 : Tree 11 := .split 4 0x84a554a1503151a8 1 8 (186794272551659) box17503_10_gram1712 box17503_10_gram1715
private theorem box17503_10_gram1711_checked : box17503_10_gram1711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1709_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1711_run box17503_10_gram1711_left_eq box17503_10_gram1711_right_eq box17503_10_gram1712_checked box17503_10_gram1715_checked

def box17503_10_gram1709 : Tree 11 := .split 16 0x954393a853a891a451a454a14381a941a31091a451a484a154a140a1a941a031 8 10 (-61167687849078) box17503_10_gram1710 box17503_10_gram1711
private theorem box17503_10_gram1709_checked : box17503_10_gram1709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1708_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1709_run box17503_10_gram1709_left_eq box17503_10_gram1709_right_eq box17503_10_gram1710_checked box17503_10_gram1711_checked

private def box17503_10_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1708_right.bind (run row17503Orientation.signs 8 0x51a492a354a1a251a941215064a993a8519891a4a9419541a31091a850a891a451a487a154a150a140a1a081a941a031))).map Grid.toRows)
private def box17503_10_gram1716_run0 : Option (Grid 11) := box17503_10_gram1716_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1716_run0_eq : (box17503_10_gram1708_right.bind (run row17503Orientation.signs 8 0x51a492a354a1a251a941215064a993a8519891a4a9419541a31091a850a891a451a487a154a150a140a1a081a941a031)) = box17503_10_gram1716_run0 := by decide +kernel

private def box17503_10_gram1716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1716_run0.bind (run row17503Orientation.signs 8 0x51a492a354a1a251a941215064a993a8519891a4a9419541a31091a850a891a4))).map Grid.toRows)
private def box17503_10_gram1716_run8 : Option (Grid 11) := box17503_10_gram1716_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1716_run8_eq : (box17503_10_gram1716_run0.bind (run row17503Orientation.signs 8 0x51a492a354a1a251a941215064a993a8519891a4a9419541a31091a850a891a4)) = box17503_10_gram1716_run8 := by decide +kernel

private def box17503_10_gram1716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1716_run8.bind (run row17503Orientation.signs 8 0x51a492a354a1a251a941215064a993a8))).map Grid.toRows)
private def box17503_10_gram1716_run16 : Option (Grid 11) := box17503_10_gram1716_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1716_run16_eq : (box17503_10_gram1716_run8.bind (run row17503Orientation.signs 8 0x51a492a354a1a251a941215064a993a8)) = box17503_10_gram1716_run16 := by decide +kernel

private theorem box17503_10_gram1716_run : box17503_10_gram1708_right.bind (run row17503Orientation.signs 24 0x51a492a354a1a251a941215064a993a8519891a4a9419541a31091a850a891a451a487a154a150a140a1a081a941a031) = box17503_10_gram1716_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x51a492a354a1a251a941215064a993a8519891a4a9419541a31091a850a891a451a487a154a150a140a1a081a941a031 box17503_10_gram1716_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x51a492a354a1a251a941215064a993a8519891a4a9419541a31091a850a891a4 box17503_10_gram1716_run8_eq (box17503_10_gram1716_run16_eq))

private def box17503_10_gram1716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1716_run16 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1716_left : Option (Grid 11) := box17503_10_gram1716_leftRows.map Grid.ofRows
private theorem box17503_10_gram1716_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1716_run16 0 0 8 10 (-61167687849078) false = box17503_10_gram1716_left := by decide +kernel

private def box17503_10_gram1716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1716_run16 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1716_right : Option (Grid 11) := box17503_10_gram1716_rightRows.map Grid.ofRows
private theorem box17503_10_gram1716_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1716_run16 0 0 8 10 (-61167687849078) true = box17503_10_gram1716_right := by decide +kernel

private def box17503_10_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1716_left.bind (run row17503Orientation.signs 8 0x312032a921a991a4a293a251a9412150a31093a891a851a850a8a081))).map Grid.toRows)
private def box17503_10_gram1717_run0 : Option (Grid 11) := box17503_10_gram1717_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1717_run0_eq : (box17503_10_gram1716_left.bind (run row17503Orientation.signs 8 0x312032a921a991a4a293a251a9412150a31093a891a851a850a8a081)) = box17503_10_gram1717_run0 := by decide +kernel

private def box17503_10_gram1717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1717_run0.bind (run row17503Orientation.signs 6 0x312032a921a991a4a293a251))).map Grid.toRows)
private def box17503_10_gram1717_run8 : Option (Grid 11) := box17503_10_gram1717_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1717_run8_eq : (box17503_10_gram1717_run0.bind (run row17503Orientation.signs 6 0x312032a921a991a4a293a251)) = box17503_10_gram1717_run8 := by decide +kernel

private theorem box17503_10_gram1717_run : box17503_10_gram1716_left.bind (run row17503Orientation.signs 14 0x312032a921a991a4a293a251a9412150a31093a891a851a850a8a081) = box17503_10_gram1717_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x312032a921a991a4a293a251a9412150a31093a891a851a850a8a081 box17503_10_gram1717_run0_eq (box17503_10_gram1717_run8_eq)

def box17503_10_gram1717 : Tree 11 := .close 14 0x312032a921a991a4a293a251a9412150a31093a891a851a850a8a081
private theorem box17503_10_gram1717_checked : box17503_10_gram1717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1716_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1717_run (by decide +kernel)

private def box17503_10_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1716_right.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a25190315031652150212130321093a832a8659886a7a697829591a451a46194a293924354a14351a2514251a941215097a895a893a853a891a861a851a850a8429682a5))).map Grid.toRows)
private def box17503_10_gram1718_run0 : Option (Grid 11) := box17503_10_gram1718_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1718_run0_eq : (box17503_10_gram1716_right.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a25190315031652150212130321093a832a8659886a7a697829591a451a46194a293924354a14351a2514251a941215097a895a893a853a891a861a851a850a8429682a5)) = box17503_10_gram1718_run0 := by decide +kernel

private def box17503_10_gram1718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1718_run0.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a25190315031652150212130321093a832a8659886a7a697829591a451a46194a293924354a14351a2514251a941215097a895a8))).map Grid.toRows)
private def box17503_10_gram1718_run8 : Option (Grid 11) := box17503_10_gram1718_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1718_run8_eq : (box17503_10_gram1718_run0.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a25190315031652150212130321093a832a8659886a7a697829591a451a46194a293924354a14351a2514251a941215097a895a8)) = box17503_10_gram1718_run8 := by decide +kernel

private def box17503_10_gram1718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1718_run8.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a25190315031652150212130321093a832a8659886a7a697829591a451a46194a2939243))).map Grid.toRows)
private def box17503_10_gram1718_run16 : Option (Grid 11) := box17503_10_gram1718_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1718_run16_eq : (box17503_10_gram1718_run8.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a25190315031652150212130321093a832a8659886a7a697829591a451a46194a2939243)) = box17503_10_gram1718_run16 := by decide +kernel

private def box17503_10_gram1718_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1718_run16.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a25190315031652150212130321093a832a86598))).map Grid.toRows)
private def box17503_10_gram1718_run24 : Option (Grid 11) := box17503_10_gram1718_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1718_run24_eq : (box17503_10_gram1718_run16.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a25190315031652150212130321093a832a86598)) = box17503_10_gram1718_run24 := by decide +kernel

private def box17503_10_gram1718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1718_run24.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a2519031))).map Grid.toRows)
private def box17503_10_gram1718_run32 : Option (Grid 11) := box17503_10_gram1718_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1718_run32_eq : (box17503_10_gram1718_run24.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a2519031)) = box17503_10_gram1718_run32 := by decide +kernel

private def box17503_10_gram1718_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1718_run32.bind (run row17503Orientation.signs 1 0x6094))).map Grid.toRows)
private def box17503_10_gram1718_run40 : Option (Grid 11) := box17503_10_gram1718_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1718_run40_eq : (box17503_10_gram1718_run32.bind (run row17503Orientation.signs 1 0x6094)) = box17503_10_gram1718_run40 := by decide +kernel

private theorem box17503_10_gram1718_run : box17503_10_gram1716_right.bind (run row17503Orientation.signs 41 0x6094605460929052605292a16451a25190315031652150212130321093a832a8659886a7a697829591a451a46194a293924354a14351a2514251a941215097a895a893a853a891a861a851a850a8429682a5) = box17503_10_gram1718_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x6094605460929052605292a16451a25190315031652150212130321093a832a8659886a7a697829591a451a46194a293924354a14351a2514251a941215097a895a893a853a891a861a851a850a8429682a5 box17503_10_gram1718_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x6094605460929052605292a16451a25190315031652150212130321093a832a8659886a7a697829591a451a46194a293924354a14351a2514251a941215097a895a8 box17503_10_gram1718_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x6094605460929052605292a16451a25190315031652150212130321093a832a8659886a7a697829591a451a46194a2939243 box17503_10_gram1718_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x6094605460929052605292a16451a25190315031652150212130321093a832a86598 box17503_10_gram1718_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x6094605460929052605292a16451a2519031 box17503_10_gram1718_run32_eq (box17503_10_gram1718_run40_eq)))))

def box17503_10_gram1718 : Tree 11 := .close 41 0x6094605460929052605292a16451a25190315031652150212130321093a832a8659886a7a697829591a451a46194a293924354a14351a2514251a941215097a895a893a853a891a861a851a850a8429682a5
private theorem box17503_10_gram1718_checked : box17503_10_gram1718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1716_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1718_run (by decide +kernel)

def box17503_10_gram1716 : Tree 11 := .split 24 0x51a492a354a1a251a941215064a993a8519891a4a9419541a31091a850a891a451a487a154a150a140a1a081a941a031 8 10 (-61167687849078) box17503_10_gram1717 box17503_10_gram1718
private theorem box17503_10_gram1716_checked : box17503_10_gram1716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1708_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1716_run box17503_10_gram1716_left_eq box17503_10_gram1716_right_eq box17503_10_gram1717_checked box17503_10_gram1718_checked

def box17503_10_gram1708 : Tree 11 := .split 8 0x519891a451a4938191a8a08184318031 1 10 (161370278254329) box17503_10_gram1709 box17503_10_gram1716
theorem box17503_10_gram1708_checked : box17503_10_gram1708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1690_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1708_run box17503_10_gram1708_left_eq box17503_10_gram1708_right_eq box17503_10_gram1709_checked box17503_10_gram1716_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
