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
private def box17503_12_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1532_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_12_gram1560_run0 : Option (Grid 11) := box17503_12_gram1560_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1560_run0_eq : (box17503_12_gram1532_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_12_gram1560_run0 := by decide +kernel

private theorem box17503_12_gram1560_run : box17503_12_gram1532_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_12_gram1560_run0 :=
  box17503_12_gram1560_run0_eq

private def box17503_12_gram1560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1560_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1560_left : Option (Grid 11) := box17503_12_gram1560_leftRows.map Grid.ofRows
private theorem box17503_12_gram1560_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1560_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1560_left := by decide +kernel

private def box17503_12_gram1560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1560_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1560_right : Option (Grid 11) := box17503_12_gram1560_rightRows.map Grid.ofRows
private theorem box17503_12_gram1560_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1560_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1560_right := by decide +kernel

private def box17503_12_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1560_left.bind (run row17503Orientation.signs 8 0x954354a1938143819031503153a891a851a884a1))).map Grid.toRows)
private def box17503_12_gram1561_run0 : Option (Grid 11) := box17503_12_gram1561_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1561_run0_eq : (box17503_12_gram1560_left.bind (run row17503Orientation.signs 8 0x954354a1938143819031503153a891a851a884a1)) = box17503_12_gram1561_run0 := by decide +kernel

private def box17503_12_gram1561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1561_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_12_gram1561_run8 : Option (Grid 11) := box17503_12_gram1561_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1561_run8_eq : (box17503_12_gram1561_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_12_gram1561_run8 := by decide +kernel

private theorem box17503_12_gram1561_run : box17503_12_gram1560_left.bind (run row17503Orientation.signs 10 0x954354a1938143819031503153a891a851a884a1) = box17503_12_gram1561_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a1938143819031503153a891a851a884a1 box17503_12_gram1561_run0_eq (box17503_12_gram1561_run8_eq)

private def box17503_12_gram1561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1561_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1561_left : Option (Grid 11) := box17503_12_gram1561_leftRows.map Grid.ofRows
private theorem box17503_12_gram1561_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1561_run8 0 0 1 8 (187740317091245) false = box17503_12_gram1561_left := by decide +kernel

private def box17503_12_gram1561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1561_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1561_right : Option (Grid 11) := box17503_12_gram1561_rightRows.map Grid.ofRows
private theorem box17503_12_gram1561_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1561_run8 0 0 1 8 (187740317091245) true = box17503_12_gram1561_right := by decide +kernel

private def box17503_12_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1561_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram1562_run0 : Option (Grid 11) := box17503_12_gram1562_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1562_run0_eq : (box17503_12_gram1561_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1562_run0 := by decide +kernel

private theorem box17503_12_gram1562_run : box17503_12_gram1561_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1562_run0 :=
  box17503_12_gram1562_run0_eq

private def box17503_12_gram1562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1562_run0 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1562_left : Option (Grid 11) := box17503_12_gram1562_leftRows.map Grid.ofRows
private theorem box17503_12_gram1562_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1562_run0 0 0 1 10 (143883837093418) false = box17503_12_gram1562_left := by decide +kernel

private def box17503_12_gram1562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1562_run0 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1562_right : Option (Grid 11) := box17503_12_gram1562_rightRows.map Grid.ofRows
private theorem box17503_12_gram1562_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1562_run0 0 0 1 10 (143883837093418) true = box17503_12_gram1562_right := by decide +kernel

private def box17503_12_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1562_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285a94393a88295a94392a195a893a8a2858295a94354a192a14381a251215095a893a851a850a884a1a381a081a941a031))).map Grid.toRows)
private def box17503_12_gram1563_run0 : Option (Grid 11) := box17503_12_gram1563_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1563_run0_eq : (box17503_12_gram1562_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285a94393a88295a94392a195a893a8a2858295a94354a192a14381a251215095a893a851a850a884a1a381a081a941a031)) = box17503_12_gram1563_run0 := by decide +kernel

private def box17503_12_gram1563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1563_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285a94393a88295a94392a195a893a8a2858295a94354a192a14381a251215095a8))).map Grid.toRows)
private def box17503_12_gram1563_run8 : Option (Grid 11) := box17503_12_gram1563_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1563_run8_eq : (box17503_12_gram1563_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285a94393a88295a94392a195a893a8a2858295a94354a192a14381a251215095a8)) = box17503_12_gram1563_run8 := by decide +kernel

private def box17503_12_gram1563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1563_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285a94393a88295a94392a195a893a8a285))).map Grid.toRows)
private def box17503_12_gram1563_run16 : Option (Grid 11) := box17503_12_gram1563_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1563_run16_eq : (box17503_12_gram1563_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285a94393a88295a94392a195a893a8a285)) = box17503_12_gram1563_run16 := by decide +kernel

private def box17503_12_gram1563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1563_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285))).map Grid.toRows)
private def box17503_12_gram1563_run24 : Option (Grid 11) := box17503_12_gram1563_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1563_run24_eq : (box17503_12_gram1563_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285)) = box17503_12_gram1563_run24 := by decide +kernel

private def box17503_12_gram1563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1563_run24.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a285829592a1))).map Grid.toRows)
private def box17503_12_gram1563_run32 : Option (Grid 11) := box17503_12_gram1563_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1563_run32_eq : (box17503_12_gram1563_run24.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a285829592a1)) = box17503_12_gram1563_run32 := by decide +kernel

private theorem box17503_12_gram1563_run : box17503_12_gram1562_left.bind (run row17503Orientation.signs 39 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285a94393a88295a94392a195a893a8a2858295a94354a192a14381a251215095a893a851a850a884a1a381a081a941a031) = box17503_12_gram1563_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285a94393a88295a94392a195a893a8a2858295a94354a192a14381a251215095a893a851a850a884a1a381a081a941a031 box17503_12_gram1563_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285a94393a88295a94392a195a893a8a2858295a94354a192a14381a251215095a8 box17503_12_gram1563_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285a94393a88295a94392a195a893a8a285 box17503_12_gram1563_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285 box17503_12_gram1563_run24_eq (box17503_12_gram1563_run32_eq))))

private def box17503_12_gram1563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1563_run32 0 0 8 10 (-69320980166925) false).map Grid.toRows)
private def box17503_12_gram1563_left : Option (Grid 11) := box17503_12_gram1563_leftRows.map Grid.ofRows
private theorem box17503_12_gram1563_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1563_run32 0 0 8 10 (-69320980166925) false = box17503_12_gram1563_left := by decide +kernel

private def box17503_12_gram1563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1563_run32 0 0 8 10 (-69320980166925) true).map Grid.toRows)
private def box17503_12_gram1563_right : Option (Grid 11) := box17503_12_gram1563_rightRows.map Grid.ofRows
private theorem box17503_12_gram1563_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1563_run32 0 0 8 10 (-69320980166925) true = box17503_12_gram1563_right := by decide +kernel

private def box17503_12_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1563_left.bind (run row17503Orientation.signs 8 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a190814351a25121a095a893a853a891a851a850a8a285a943a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1564_run0 : Option (Grid 11) := box17503_12_gram1564_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1564_run0_eq : (box17503_12_gram1563_left.bind (run row17503Orientation.signs 8 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a190814351a25121a095a893a853a891a851a850a8a285a943a381a081a25121a0)) = box17503_12_gram1564_run0 := by decide +kernel

private def box17503_12_gram1564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1564_run0.bind (run row17503Orientation.signs 8 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a190814351a25121a095a893a853a891a8))).map Grid.toRows)
private def box17503_12_gram1564_run8 : Option (Grid 11) := box17503_12_gram1564_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1564_run8_eq : (box17503_12_gram1564_run0.bind (run row17503Orientation.signs 8 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a190814351a25121a095a893a853a891a8)) = box17503_12_gram1564_run8 := by decide +kernel

private def box17503_12_gram1564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1564_run8.bind (run row17503Orientation.signs 8 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a1))).map Grid.toRows)
private def box17503_12_gram1564_run16 : Option (Grid 11) := box17503_12_gram1564_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1564_run16_eq : (box17503_12_gram1564_run8.bind (run row17503Orientation.signs 8 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a1)) = box17503_12_gram1564_run16 := by decide +kernel

private def box17503_12_gram1564_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1564_run16.bind (run row17503Orientation.signs 8 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a251502121303210))).map Grid.toRows)
private def box17503_12_gram1564_run24 : Option (Grid 11) := box17503_12_gram1564_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1564_run24_eq : (box17503_12_gram1564_run16.bind (run row17503Orientation.signs 8 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a251502121303210)) = box17503_12_gram1564_run24 := by decide +kernel

private def box17503_12_gram1564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1564_run24.bind (run row17503Orientation.signs 8 0xa941a921a280918092302130321082a932a882a58295a285))).map Grid.toRows)
private def box17503_12_gram1564_run32 : Option (Grid 11) := box17503_12_gram1564_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1564_run32_eq : (box17503_12_gram1564_run24.bind (run row17503Orientation.signs 8 0xa941a921a280918092302130321082a932a882a58295a285)) = box17503_12_gram1564_run32 := by decide +kernel

private def box17503_12_gram1564_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1564_run32.bind (run row17503Orientation.signs 4 0xa941a921a2809180))).map Grid.toRows)
private def box17503_12_gram1564_run40 : Option (Grid 11) := box17503_12_gram1564_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1564_run40_eq : (box17503_12_gram1564_run32.bind (run row17503Orientation.signs 4 0xa941a921a2809180)) = box17503_12_gram1564_run40 := by decide +kernel

private theorem box17503_12_gram1564_run : box17503_12_gram1563_left.bind (run row17503Orientation.signs 44 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a190814351a25121a095a893a853a891a851a850a8a285a943a381a081a25121a0) = box17503_12_gram1564_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a190814351a25121a095a893a853a891a851a850a8a285a943a381a081a25121a0 box17503_12_gram1564_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a190814351a25121a095a893a853a891a8 box17503_12_gram1564_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a1 box17503_12_gram1564_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a251502121303210 box17503_12_gram1564_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa941a921a280918092302130321082a932a882a58295a285 box17503_12_gram1564_run32_eq (box17503_12_gram1564_run40_eq)))))

def box17503_12_gram1564 : Tree 11 := .close 44 0xa941a921a280918092302130321082a932a882a58295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a190814351a25121a095a893a853a891a851a850a8a285a943a381a081a25121a0
private theorem box17503_12_gram1564_checked : box17503_12_gram1564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1563_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1564_run (by decide +kernel)

private def box17503_12_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1563_right.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a993a832a88295a285905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a851a8a94384a190a1a381a081))).map Grid.toRows)
private def box17503_12_gram1565_run0 : Option (Grid 11) := box17503_12_gram1565_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1565_run0_eq : (box17503_12_gram1563_right.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a993a832a88295a285905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a851a8a94384a190a1a381a081)) = box17503_12_gram1565_run0 := by decide +kernel

private def box17503_12_gram1565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1565_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a993a832a88295a285905292a1a25150212130321095a832a882a58295a94392a14381a25121a0))).map Grid.toRows)
private def box17503_12_gram1565_run8 : Option (Grid 11) := box17503_12_gram1565_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1565_run8_eq : (box17503_12_gram1565_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a993a832a88295a285905292a1a25150212130321095a832a882a58295a94392a14381a25121a0)) = box17503_12_gram1565_run8 := by decide +kernel

private def box17503_12_gram1565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1565_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a993a832a88295a285905292a1a25150212130321095a8))).map Grid.toRows)
private def box17503_12_gram1565_run16 : Option (Grid 11) := box17503_12_gram1565_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1565_run16_eq : (box17503_12_gram1565_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a993a832a88295a285905292a1a25150212130321095a8)) = box17503_12_gram1565_run16 := by decide +kernel

private def box17503_12_gram1565_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1565_run16.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a993a832a88295))).map Grid.toRows)
private def box17503_12_gram1565_run24 : Option (Grid 11) := box17503_12_gram1565_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1565_run24_eq : (box17503_12_gram1565_run16.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321082a993a832a88295)) = box17503_12_gram1565_run24 := by decide +kernel

private def box17503_12_gram1565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1565_run24.bind (run row17503Orientation.signs 2 0xa291a921))).map Grid.toRows)
private def box17503_12_gram1565_run32 : Option (Grid 11) := box17503_12_gram1565_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1565_run32_eq : (box17503_12_gram1565_run24.bind (run row17503Orientation.signs 2 0xa291a921)) = box17503_12_gram1565_run32 := by decide +kernel

private theorem box17503_12_gram1565_run : box17503_12_gram1563_right.bind (run row17503Orientation.signs 34 0xa291a921a28091302130321082a993a832a88295a285905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a851a8a94384a190a1a381a081) = box17503_12_gram1565_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa291a921a28091302130321082a993a832a88295a285905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a851a8a94384a190a1a381a081 box17503_12_gram1565_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa291a921a28091302130321082a993a832a88295a285905292a1a25150212130321095a832a882a58295a94392a14381a25121a0 box17503_12_gram1565_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa291a921a28091302130321082a993a832a88295a285905292a1a25150212130321095a8 box17503_12_gram1565_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa291a921a28091302130321082a993a832a88295 box17503_12_gram1565_run24_eq (box17503_12_gram1565_run32_eq))))

def box17503_12_gram1565 : Tree 11 := .close 34 0xa291a921a28091302130321082a993a832a88295a285905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a851a8a94384a190a1a381a081
private theorem box17503_12_gram1565_checked : box17503_12_gram1565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1563_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1565_run (by decide +kernel)

def box17503_12_gram1563 : Tree 11 := .split 39 0xa25121a0a25121a0a285829592a1a25121a0a28593a8829592a195a8a285a94393a88295a94392a195a893a8a2858295a94354a192a14381a251215095a893a851a850a884a1a381a081a941a031 8 10 (-69320980166925) box17503_12_gram1564 box17503_12_gram1565
private theorem box17503_12_gram1563_checked : box17503_12_gram1563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1562_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1563_run box17503_12_gram1563_left_eq box17503_12_gram1563_right_eq box17503_12_gram1564_checked box17503_12_gram1565_checked

private def box17503_12_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1562_right.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a94195a892a882a5829591a451a475a154a192a1a251a941215095a853a891a861a851a850a891a451a4a381a081a941a031))).map Grid.toRows)
private def box17503_12_gram1566_run0 : Option (Grid 11) := box17503_12_gram1566_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1566_run0_eq : (box17503_12_gram1562_right.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a94195a892a882a5829591a451a475a154a192a1a251a941215095a853a891a861a851a850a891a451a4a381a081a941a031)) = box17503_12_gram1566_run0 := by decide +kernel

private def box17503_12_gram1566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1566_run0.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a94195a892a882a5829591a451a475a154a192a1a251a941215095a853a891a861a8))).map Grid.toRows)
private def box17503_12_gram1566_run8 : Option (Grid 11) := box17503_12_gram1566_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1566_run8_eq : (box17503_12_gram1566_run0.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a94195a892a882a5829591a451a475a154a192a1a251a941215095a853a891a861a8)) = box17503_12_gram1566_run8 := by decide +kernel

private def box17503_12_gram1566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1566_run8.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a94195a892a882a5829591a451a475a154a1))).map Grid.toRows)
private def box17503_12_gram1566_run16 : Option (Grid 11) := box17503_12_gram1566_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1566_run16_eq : (box17503_12_gram1566_run8.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a94195a892a882a5829591a451a475a154a1)) = box17503_12_gram1566_run16 := by decide +kernel

private def box17503_12_gram1566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1566_run16.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a941))).map Grid.toRows)
private def box17503_12_gram1566_run24 : Option (Grid 11) := box17503_12_gram1566_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1566_run24_eq : (box17503_12_gram1566_run16.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a941)) = box17503_12_gram1566_run24 := by decide +kernel

private def box17503_12_gram1566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1566_run24.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a251))).map Grid.toRows)
private def box17503_12_gram1566_run32 : Option (Grid 11) := box17503_12_gram1566_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1566_run32_eq : (box17503_12_gram1566_run24.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a251)) = box17503_12_gram1566_run32 := by decide +kernel

private def box17503_12_gram1566_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1566_run32.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a5))).map Grid.toRows)
private def box17503_12_gram1566_run40 : Option (Grid 11) := box17503_12_gram1566_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1566_run40_eq : (box17503_12_gram1566_run32.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a5)) = box17503_12_gram1566_run40 := by decide +kernel

private def box17503_12_gram1566_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1566_run40.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451))).map Grid.toRows)
private def box17503_12_gram1566_run48 : Option (Grid 11) := box17503_12_gram1566_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1566_run48_eq : (box17503_12_gram1566_run40.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a190816451)) = box17503_12_gram1566_run48 := by decide +kernel

private def box17503_12_gram1566_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1566_run48.bind (run row17503Orientation.signs 7 0xa291a251a941a241918021303210))).map Grid.toRows)
private def box17503_12_gram1566_run56 : Option (Grid 11) := box17503_12_gram1566_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1566_run56_eq : (box17503_12_gram1566_run48.bind (run row17503Orientation.signs 7 0xa291a251a941a241918021303210)) = box17503_12_gram1566_run56 := by decide +kernel

private theorem box17503_12_gram1566_run : box17503_12_gram1562_right.bind (run row17503Orientation.signs 63 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a94195a892a882a5829591a451a475a154a192a1a251a941215095a853a891a861a851a850a891a451a4a381a081a941a031) = box17503_12_gram1566_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a94195a892a882a5829591a451a475a154a192a1a251a941215095a853a891a861a851a850a891a451a4a381a081a941a031 box17503_12_gram1566_run0_eq (run_from_eq row17503Orientation.signs 8 47 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a94195a892a882a5829591a451a475a154a192a1a251a941215095a853a891a861a8 box17503_12_gram1566_run8_eq (run_from_eq row17503Orientation.signs 8 39 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a94195a892a882a5829591a451a475a154a1 box17503_12_gram1566_run16_eq (run_from_eq row17503Orientation.signs 8 31 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a941 box17503_12_gram1566_run24_eq (run_from_eq row17503Orientation.signs 8 23 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a251 box17503_12_gram1566_run32_eq (run_from_eq row17503Orientation.signs 8 15 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a5 box17503_12_gram1566_run40_eq (run_from_eq row17503Orientation.signs 8 7 0xa291a251a941a24191802130321032a8429682a58295905292a190816451 box17503_12_gram1566_run48_eq (box17503_12_gram1566_run56_eq)))))))

def box17503_12_gram1566 : Tree 11 := .close 63 0xa291a251a941a24191802130321032a8429682a58295905292a190816451a251652150212130321095a832a882a58295a28591a46194a94365714351a2512130321064a995a893a832a88295a94195a892a882a5829591a451a475a154a192a1a251a941215095a853a891a861a851a850a891a451a4a381a081a941a031
private theorem box17503_12_gram1566_checked : box17503_12_gram1566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1562_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1566_run (by decide +kernel)

def box17503_12_gram1562 : Tree 11 := .split 1 0x8031 1 10 (143883837093418) box17503_12_gram1563 box17503_12_gram1566
private theorem box17503_12_gram1562_checked : box17503_12_gram1562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1561_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1562_run box17503_12_gram1562_left_eq box17503_12_gram1562_right_eq box17503_12_gram1563_checked box17503_12_gram1566_checked

private def box17503_12_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1561_right.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351a251425190314031215064a995a893a875a154a192a1a251a9415031215053a891a861a851a850a8a381a08184318031))).map Grid.toRows)
private def box17503_12_gram1567_run0 : Option (Grid 11) := box17503_12_gram1567_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1567_run0_eq : (box17503_12_gram1561_right.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351a251425190314031215064a995a893a875a154a192a1a251a9415031215053a891a861a851a850a8a381a08184318031)) = box17503_12_gram1567_run0 := by decide +kernel

private def box17503_12_gram1567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1567_run0.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351a251425190314031215064a995a893a875a154a192a1a251a9415031215053a8))).map Grid.toRows)
private def box17503_12_gram1567_run8 : Option (Grid 11) := box17503_12_gram1567_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1567_run8_eq : (box17503_12_gram1567_run0.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351a251425190314031215064a995a893a875a154a192a1a251a9415031215053a8)) = box17503_12_gram1567_run8 := by decide +kernel

private def box17503_12_gram1567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1567_run8.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351a251425190314031215064a995a893a8))).map Grid.toRows)
private def box17503_12_gram1567_run16 : Option (Grid 11) := box17503_12_gram1567_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1567_run16_eq : (box17503_12_gram1567_run8.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351a251425190314031215064a995a893a8)) = box17503_12_gram1567_run16 := by decide +kernel

private def box17503_12_gram1567_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1567_run16.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351))).map Grid.toRows)
private def box17503_12_gram1567_run24 : Option (Grid 11) := box17503_12_gram1567_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1567_run24_eq : (box17503_12_gram1567_run16.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351)) = box17503_12_gram1567_run24 := by decide +kernel

private def box17503_12_gram1567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1567_run24.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a8))).map Grid.toRows)
private def box17503_12_gram1567_run32 : Option (Grid 11) := box17503_12_gram1567_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1567_run32_eq : (box17503_12_gram1567_run24.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a8)) = box17503_12_gram1567_run32 := by decide +kernel

private def box17503_12_gram1567_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1567_run32.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a1))).map Grid.toRows)
private def box17503_12_gram1567_run40 : Option (Grid 11) := box17503_12_gram1567_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1567_run40_eq : (box17503_12_gram1567_run32.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a1)) = box17503_12_gram1567_run40 := by decide +kernel

private def box17503_12_gram1567_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1567_run40.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a8659850984296))).map Grid.toRows)
private def box17503_12_gram1567_run48 : Option (Grid 11) := box17503_12_gram1567_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1567_run48_eq : (box17503_12_gram1567_run40.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a8659850984296)) = box17503_12_gram1567_run48 := by decide +kernel

private def box17503_12_gram1567_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1567_run48.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021))).map Grid.toRows)
private def box17503_12_gram1567_run56 : Option (Grid 11) := box17503_12_gram1567_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1567_run56_eq : (box17503_12_gram1567_run48.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021)) = box17503_12_gram1567_run56 := by decide +kernel

private def box17503_12_gram1567_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1567_run56.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a2519251))).map Grid.toRows)
private def box17503_12_gram1567_run64 : Option (Grid 11) := box17503_12_gram1567_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1567_run64_eq : (box17503_12_gram1567_run56.bind (run row17503Orientation.signs 8 0x605464926092509290626052504292a142a1a291a2519251)) = box17503_12_gram1567_run64 := by decide +kernel

private def box17503_12_gram1567_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1567_run64.bind (run row17503Orientation.signs 4 0x6054649260925092))).map Grid.toRows)
private def box17503_12_gram1567_run72 : Option (Grid 11) := box17503_12_gram1567_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1567_run72_eq : (box17503_12_gram1567_run64.bind (run row17503Orientation.signs 4 0x6054649260925092)) = box17503_12_gram1567_run72 := by decide +kernel

private theorem box17503_12_gram1567_run : box17503_12_gram1561_right.bind (run row17503Orientation.signs 76 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351a251425190314031215064a995a893a875a154a192a1a251a9415031215053a891a861a851a850a8a381a08184318031) = box17503_12_gram1567_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351a251425190314031215064a995a893a875a154a192a1a251a9415031215053a891a861a851a850a8a381a08184318031 box17503_12_gram1567_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351a251425190314031215064a995a893a875a154a192a1a251a9415031215053a8 box17503_12_gram1567_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351a251425190314031215064a995a893a8 box17503_12_gram1567_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351 box17503_12_gram1567_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a8 box17503_12_gram1567_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a1 box17503_12_gram1567_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a8659850984296 box17503_12_gram1567_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021 box17503_12_gram1567_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x605464926092509290626052504292a142a1a291a2519251 box17503_12_gram1567_run64_eq (box17503_12_gram1567_run72_eq)))))))))

def box17503_12_gram1567 : Tree 11 := .close 76 0x605464926092509290626052504292a142a1a291a25192516051a941a24190314031652154215021918021306120321032a865985098429682a58694619460549052605254a192a164514351a251652150212130321032a86598519882a582956194924365714351a251425190314031215064a995a893a875a154a192a1a251a9415031215053a891a861a851a850a8a381a08184318031
private theorem box17503_12_gram1567_checked : box17503_12_gram1567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1561_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1567_run (by decide +kernel)

def box17503_12_gram1561 : Tree 11 := .split 10 0x954354a1938143819031503153a891a851a884a1 1 8 (187740317091245) box17503_12_gram1562 box17503_12_gram1567
private theorem box17503_12_gram1561_checked : box17503_12_gram1561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1560_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1561_run box17503_12_gram1561_left_eq box17503_12_gram1561_right_eq box17503_12_gram1562_checked box17503_12_gram1567_checked

private def box17503_12_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1560_right.bind (run row17503Orientation.signs 7 0x903193a854a1a94153a891a851a8))).map Grid.toRows)
private def box17503_12_gram1568_run0 : Option (Grid 11) := box17503_12_gram1568_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1568_run0_eq : (box17503_12_gram1560_right.bind (run row17503Orientation.signs 7 0x903193a854a1a94153a891a851a8)) = box17503_12_gram1568_run0 := by decide +kernel

private theorem box17503_12_gram1568_run : box17503_12_gram1560_right.bind (run row17503Orientation.signs 7 0x903193a854a1a94153a891a851a8) = box17503_12_gram1568_run0 :=
  box17503_12_gram1568_run0_eq

private def box17503_12_gram1568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1568_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1568_left : Option (Grid 11) := box17503_12_gram1568_leftRows.map Grid.ofRows
private theorem box17503_12_gram1568_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1568_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1568_left := by decide +kernel

private def box17503_12_gram1568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1568_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1568_right : Option (Grid 11) := box17503_12_gram1568_rightRows.map Grid.ofRows
private theorem box17503_12_gram1568_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1568_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1568_right := by decide +kernel

private def box17503_12_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1568_left.bind (run row17503Orientation.signs 6 0x9543438184a150a1a0818031))).map Grid.toRows)
private def box17503_12_gram1569_run0 : Option (Grid 11) := box17503_12_gram1569_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1569_run0_eq : (box17503_12_gram1568_left.bind (run row17503Orientation.signs 6 0x9543438184a150a1a0818031)) = box17503_12_gram1569_run0 := by decide +kernel

private theorem box17503_12_gram1569_run : box17503_12_gram1568_left.bind (run row17503Orientation.signs 6 0x9543438184a150a1a0818031) = box17503_12_gram1569_run0 :=
  box17503_12_gram1569_run0_eq

private def box17503_12_gram1569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1569_run0 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1569_left : Option (Grid 11) := box17503_12_gram1569_leftRows.map Grid.ofRows
private theorem box17503_12_gram1569_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1569_run0 0 0 1 10 (143883837093418) false = box17503_12_gram1569_left := by decide +kernel

private def box17503_12_gram1569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1569_run0 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1569_right : Option (Grid 11) := box17503_12_gram1569_rightRows.map Grid.ofRows
private theorem box17503_12_gram1569_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1569_run0 0 0 1 10 (143883837093418) true = box17503_12_gram1569_right := by decide +kernel

private def box17503_12_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1569_left.bind (run row17503Orientation.signs 8 0x928582a0a2858295928595a893a8a94393a8a9434381a25182a0215093a851a850a884a140a1a381a081a251))).map Grid.toRows)
private def box17503_12_gram1570_run0 : Option (Grid 11) := box17503_12_gram1570_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1570_run0_eq : (box17503_12_gram1569_left.bind (run row17503Orientation.signs 8 0x928582a0a2858295928595a893a8a94393a8a9434381a25182a0215093a851a850a884a140a1a381a081a251)) = box17503_12_gram1570_run0 := by decide +kernel

private def box17503_12_gram1570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1570_run0.bind (run row17503Orientation.signs 8 0x928582a0a2858295928595a893a8a94393a8a9434381a25182a02150))).map Grid.toRows)
private def box17503_12_gram1570_run8 : Option (Grid 11) := box17503_12_gram1570_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1570_run8_eq : (box17503_12_gram1570_run0.bind (run row17503Orientation.signs 8 0x928582a0a2858295928595a893a8a94393a8a9434381a25182a02150)) = box17503_12_gram1570_run8 := by decide +kernel

private def box17503_12_gram1570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1570_run8.bind (run row17503Orientation.signs 6 0x928582a0a2858295928595a8))).map Grid.toRows)
private def box17503_12_gram1570_run16 : Option (Grid 11) := box17503_12_gram1570_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1570_run16_eq : (box17503_12_gram1570_run8.bind (run row17503Orientation.signs 6 0x928582a0a2858295928595a8)) = box17503_12_gram1570_run16 := by decide +kernel

private theorem box17503_12_gram1570_run : box17503_12_gram1569_left.bind (run row17503Orientation.signs 22 0x928582a0a2858295928595a893a8a94393a8a9434381a25182a0215093a851a850a884a140a1a381a081a251) = box17503_12_gram1570_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x928582a0a2858295928595a893a8a94393a8a9434381a25182a0215093a851a850a884a140a1a381a081a251 box17503_12_gram1570_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x928582a0a2858295928595a893a8a94393a8a9434381a25182a02150 box17503_12_gram1570_run8_eq (box17503_12_gram1570_run16_eq))

private def box17503_12_gram1570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1570_run16 0 0 8 10 (-56893837345843) false).map Grid.toRows)
private def box17503_12_gram1570_left : Option (Grid 11) := box17503_12_gram1570_leftRows.map Grid.ofRows
private theorem box17503_12_gram1570_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1570_run16 0 0 8 10 (-56893837345843) false = box17503_12_gram1570_left := by decide +kernel

private def box17503_12_gram1570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1570_run16 0 0 8 10 (-56893837345843) true).map Grid.toRows)
private def box17503_12_gram1570_right : Option (Grid 11) := box17503_12_gram1570_rightRows.map Grid.ofRows
private theorem box17503_12_gram1570_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1570_run16 0 0 8 10 (-56893837345843) true = box17503_12_gram1570_right := by decide +kernel

private def box17503_12_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1570_left.bind (run row17503Orientation.signs 8 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a893a832a850988295a94390435043905254a14381a251503182a021a095a893a853a851a850a8a285a94384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1571_run0 : Option (Grid 11) := box17503_12_gram1571_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1571_run0_eq : (box17503_12_gram1570_left.bind (run row17503Orientation.signs 8 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a893a832a850988295a94390435043905254a14381a251503182a021a095a893a853a851a850a8a285a94384a1a381a081)) = box17503_12_gram1571_run0 := by decide +kernel

private def box17503_12_gram1571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1571_run0.bind (run row17503Orientation.signs 8 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a893a832a850988295a94390435043905254a14381a251503182a021a095a893a8))).map Grid.toRows)
private def box17503_12_gram1571_run8 : Option (Grid 11) := box17503_12_gram1571_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1571_run8_eq : (box17503_12_gram1571_run0.bind (run row17503Orientation.signs 8 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a893a832a850988295a94390435043905254a14381a251503182a021a095a893a8)) = box17503_12_gram1571_run8 := by decide +kernel

private def box17503_12_gram1571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1571_run8.bind (run row17503Orientation.signs 8 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a893a832a850988295a943904350439052))).map Grid.toRows)
private def box17503_12_gram1571_run16 : Option (Grid 11) := box17503_12_gram1571_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1571_run16_eq : (box17503_12_gram1571_run8.bind (run row17503Orientation.signs 8 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a893a832a850988295a943904350439052)) = box17503_12_gram1571_run16 := by decide +kernel

private def box17503_12_gram1571_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1571_run16.bind (run row17503Orientation.signs 8 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a8))).map Grid.toRows)
private def box17503_12_gram1571_run24 : Option (Grid 11) := box17503_12_gram1571_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1571_run24_eq : (box17503_12_gram1571_run16.bind (run row17503Orientation.signs 8 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a8)) = box17503_12_gram1571_run24 := by decide +kernel

private def box17503_12_gram1571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1571_run24.bind (run row17503Orientation.signs 8 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a94390439052))).map Grid.toRows)
private def box17503_12_gram1571_run32 : Option (Grid 11) := box17503_12_gram1571_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1571_run32_eq : (box17503_12_gram1571_run24.bind (run row17503Orientation.signs 8 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a94390439052)) = box17503_12_gram1571_run32 := by decide +kernel

private def box17503_12_gram1571_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1571_run32.bind (run row17503Orientation.signs 8 0xa041a031a321a2903290a2809280824042302130a9204210321082a9))).map Grid.toRows)
private def box17503_12_gram1571_run40 : Option (Grid 11) := box17503_12_gram1571_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1571_run40_eq : (box17503_12_gram1571_run32.bind (run row17503Orientation.signs 8 0xa041a031a321a2903290a2809280824042302130a9204210321082a9)) = box17503_12_gram1571_run40 := by decide +kernel

private def box17503_12_gram1571_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1571_run40.bind (run row17503Orientation.signs 6 0xa041a031a321a2903290a280))).map Grid.toRows)
private def box17503_12_gram1571_run48 : Option (Grid 11) := box17503_12_gram1571_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1571_run48_eq : (box17503_12_gram1571_run40.bind (run row17503Orientation.signs 6 0xa041a031a321a2903290a280)) = box17503_12_gram1571_run48 := by decide +kernel

private theorem box17503_12_gram1571_run : box17503_12_gram1570_left.bind (run row17503Orientation.signs 54 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a893a832a850988295a94390435043905254a14381a251503182a021a095a893a853a851a850a8a285a94384a1a381a081) = box17503_12_gram1571_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a893a832a850988295a94390435043905254a14381a251503182a021a095a893a853a851a850a8a285a94384a1a381a081 box17503_12_gram1571_run0_eq (run_from_eq row17503Orientation.signs 8 38 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a893a832a850988295a94390435043905254a14381a251503182a021a095a893a8 box17503_12_gram1571_run8_eq (run_from_eq row17503Orientation.signs 8 30 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a893a832a850988295a943904350439052 box17503_12_gram1571_run16_eq (run_from_eq row17503Orientation.signs 8 22 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a8 box17503_12_gram1571_run24_eq (run_from_eq row17503Orientation.signs 8 14 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a94390439052 box17503_12_gram1571_run32_eq (run_from_eq row17503Orientation.signs 8 6 0xa041a031a321a2903290a2809280824042302130a9204210321082a9 box17503_12_gram1571_run40_eq (box17503_12_gram1571_run48_eq))))))

def box17503_12_gram1571 : Tree 11 := .close 54 0xa041a031a321a2903290a2809280824042302130a9204210321082a932a993a8a0984098a285a9439043905292a14381a251849091802130321095a893a832a850988295a94390435043905254a14381a251503182a021a095a893a853a851a850a8a285a94384a1a381a081
private theorem box17503_12_gram1571_checked : box17503_12_gram1571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1570_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1571_run (by decide +kernel)

private def box17503_12_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1570_right.bind (run row17503Orientation.signs 8 0x439292a1a25121a032904280425032409130841043104298a09850984098829592859043905254a192a1a2514251503182a0215095a893a853a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1572_run0 : Option (Grid 11) := box17503_12_gram1572_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1572_run0_eq : (box17503_12_gram1570_right.bind (run row17503Orientation.signs 8 0x439292a1a25121a032904280425032409130841043104298a09850984098829592859043905254a192a1a2514251503182a0215095a893a853a851a850a89184a94384a140a1a381a081)) = box17503_12_gram1572_run0 := by decide +kernel

private def box17503_12_gram1572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1572_run0.bind (run row17503Orientation.signs 8 0x439292a1a25121a032904280425032409130841043104298a09850984098829592859043905254a192a1a2514251503182a0215095a893a853a8))).map Grid.toRows)
private def box17503_12_gram1572_run8 : Option (Grid 11) := box17503_12_gram1572_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1572_run8_eq : (box17503_12_gram1572_run0.bind (run row17503Orientation.signs 8 0x439292a1a25121a032904280425032409130841043104298a09850984098829592859043905254a192a1a2514251503182a0215095a893a853a8)) = box17503_12_gram1572_run8 := by decide +kernel

private def box17503_12_gram1572_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1572_run8.bind (run row17503Orientation.signs 8 0x439292a1a25121a032904280425032409130841043104298a09850984098829592859043905254a192a1))).map Grid.toRows)
private def box17503_12_gram1572_run16 : Option (Grid 11) := box17503_12_gram1572_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1572_run16_eq : (box17503_12_gram1572_run8.bind (run row17503Orientation.signs 8 0x439292a1a25121a032904280425032409130841043104298a09850984098829592859043905254a192a1)) = box17503_12_gram1572_run16 := by decide +kernel

private def box17503_12_gram1572_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1572_run16.bind (run row17503Orientation.signs 8 0x439292a1a25121a032904280425032409130841043104298a098))).map Grid.toRows)
private def box17503_12_gram1572_run24 : Option (Grid 11) := box17503_12_gram1572_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1572_run24_eq : (box17503_12_gram1572_run16.bind (run row17503Orientation.signs 8 0x439292a1a25121a032904280425032409130841043104298a098)) = box17503_12_gram1572_run24 := by decide +kernel

private def box17503_12_gram1572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1572_run24.bind (run row17503Orientation.signs 5 0x439292a1a25121a03290))).map Grid.toRows)
private def box17503_12_gram1572_run32 : Option (Grid 11) := box17503_12_gram1572_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1572_run32_eq : (box17503_12_gram1572_run24.bind (run row17503Orientation.signs 5 0x439292a1a25121a03290)) = box17503_12_gram1572_run32 := by decide +kernel

private theorem box17503_12_gram1572_run : box17503_12_gram1570_right.bind (run row17503Orientation.signs 37 0x439292a1a25121a032904280425032409130841043104298a09850984098829592859043905254a192a1a2514251503182a0215095a893a853a851a850a89184a94384a140a1a381a081) = box17503_12_gram1572_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x439292a1a25121a032904280425032409130841043104298a09850984098829592859043905254a192a1a2514251503182a0215095a893a853a851a850a89184a94384a140a1a381a081 box17503_12_gram1572_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x439292a1a25121a032904280425032409130841043104298a09850984098829592859043905254a192a1a2514251503182a0215095a893a853a8 box17503_12_gram1572_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x439292a1a25121a032904280425032409130841043104298a09850984098829592859043905254a192a1 box17503_12_gram1572_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x439292a1a25121a032904280425032409130841043104298a098 box17503_12_gram1572_run24_eq (box17503_12_gram1572_run32_eq))))

def box17503_12_gram1572 : Tree 11 := .close 37 0x439292a1a25121a032904280425032409130841043104298a09850984098829592859043905254a192a1a2514251503182a0215095a893a853a851a850a89184a94384a140a1a381a081
private theorem box17503_12_gram1572_checked : box17503_12_gram1572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1570_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1572_run (by decide +kernel)

def box17503_12_gram1570 : Tree 11 := .split 22 0x928582a0a2858295928595a893a8a94393a8a9434381a25182a0215093a851a850a884a140a1a381a081a251 8 10 (-56893837345843) box17503_12_gram1571 box17503_12_gram1572
private theorem box17503_12_gram1570_checked : box17503_12_gram1570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1569_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1570_run box17503_12_gram1570_left_eq box17503_12_gram1570_right_eq box17503_12_gram1571_checked box17503_12_gram1572_checked

private def box17503_12_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1569_right.bind (run row17503Orientation.signs 8 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a893a8a285a943829595a893a851a4a94354a192a14381a251215093a891a851a850a891a451a4a94384a154a1a381a081))).map Grid.toRows)
private def box17503_12_gram1573_run0 : Option (Grid 11) := box17503_12_gram1573_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1573_run0_eq : (box17503_12_gram1569_right.bind (run row17503Orientation.signs 8 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a893a8a285a943829595a893a851a4a94354a192a14381a251215093a891a851a850a891a451a4a94384a154a1a381a081)) = box17503_12_gram1573_run0 := by decide +kernel

private def box17503_12_gram1573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1573_run0.bind (run row17503Orientation.signs 8 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a893a8a285a943829595a893a851a4a94354a192a14381a251215093a891a851a8))).map Grid.toRows)
private def box17503_12_gram1573_run8 : Option (Grid 11) := box17503_12_gram1573_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1573_run8_eq : (box17503_12_gram1573_run0.bind (run row17503Orientation.signs 8 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a893a8a285a943829595a893a851a4a94354a192a14381a251215093a891a851a8)) = box17503_12_gram1573_run8 := by decide +kernel

private def box17503_12_gram1573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1573_run8.bind (run row17503Orientation.signs 8 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a893a8a285a943829595a893a851a4a943))).map Grid.toRows)
private def box17503_12_gram1573_run16 : Option (Grid 11) := box17503_12_gram1573_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1573_run16_eq : (box17503_12_gram1573_run8.bind (run row17503Orientation.signs 8 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a893a8a285a943829595a893a851a4a943)) = box17503_12_gram1573_run16 := by decide +kernel

private def box17503_12_gram1573_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1573_run16.bind (run row17503Orientation.signs 8 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a8))).map Grid.toRows)
private def box17503_12_gram1573_run24 : Option (Grid 11) := box17503_12_gram1573_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1573_run24_eq : (box17503_12_gram1573_run16.bind (run row17503Orientation.signs 8 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a8)) = box17503_12_gram1573_run24 := by decide +kernel

private def box17503_12_gram1573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1573_run24.bind (run row17503Orientation.signs 8 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a251))).map Grid.toRows)
private def box17503_12_gram1573_run32 : Option (Grid 11) := box17503_12_gram1573_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1573_run32_eq : (box17503_12_gram1573_run24.bind (run row17503Orientation.signs 8 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a251)) = box17503_12_gram1573_run32 := by decide +kernel

private def box17503_12_gram1573_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1573_run32.bind (run row17503Orientation.signs 6 0xa25121a09052a25121a05098))).map Grid.toRows)
private def box17503_12_gram1573_run40 : Option (Grid 11) := box17503_12_gram1573_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1573_run40_eq : (box17503_12_gram1573_run32.bind (run row17503Orientation.signs 6 0xa25121a09052a25121a05098)) = box17503_12_gram1573_run40 := by decide +kernel

private theorem box17503_12_gram1573_run : box17503_12_gram1569_right.bind (run row17503Orientation.signs 46 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a893a8a285a943829595a893a851a4a94354a192a14381a251215093a891a851a850a891a451a4a94384a154a1a381a081) = box17503_12_gram1573_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a893a8a285a943829595a893a851a4a94354a192a14381a251215093a891a851a850a891a451a4a94384a154a1a381a081 box17503_12_gram1573_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a893a8a285a943829595a893a851a4a94354a192a14381a251215093a891a851a8 box17503_12_gram1573_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a893a8a285a943829595a893a851a4a943 box17503_12_gram1573_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a8 box17503_12_gram1573_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a251 box17503_12_gram1573_run32_eq (box17503_12_gram1573_run40_eq)))))

private def box17503_12_gram1573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1573_run40 0 0 8 10 (-56893837345843) false).map Grid.toRows)
private def box17503_12_gram1573_left : Option (Grid 11) := box17503_12_gram1573_leftRows.map Grid.ofRows
private theorem box17503_12_gram1573_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1573_run40 0 0 8 10 (-56893837345843) false = box17503_12_gram1573_left := by decide +kernel

private def box17503_12_gram1573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1573_run40 0 0 8 10 (-56893837345843) true).map Grid.toRows)
private def box17503_12_gram1573_right : Option (Grid 11) := box17503_12_gram1573_rightRows.map Grid.ofRows
private theorem box17503_12_gram1573_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1573_run40 0 0 8 10 (-56893837345843) true = box17503_12_gram1573_right := by decide +kernel

private def box17503_12_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1573_left.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321082a932a882a58295a9439043905292a14381a2512130321095a832a891a8a94384a140a1a381))).map Grid.toRows)
private def box17503_12_gram1574_run0 : Option (Grid 11) := box17503_12_gram1574_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1574_run0_eq : (box17503_12_gram1573_left.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321082a932a882a58295a9439043905292a14381a2512130321095a832a891a8a94384a140a1a381)) = box17503_12_gram1574_run0 := by decide +kernel

private def box17503_12_gram1574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1574_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321082a932a882a58295a9439043905292a14381a2512130))).map Grid.toRows)
private def box17503_12_gram1574_run8 : Option (Grid 11) := box17503_12_gram1574_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1574_run8_eq : (box17503_12_gram1574_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321082a932a882a58295a9439043905292a14381a2512130)) = box17503_12_gram1574_run8 := by decide +kernel

private def box17503_12_gram1574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1574_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321082a932a882a5))).map Grid.toRows)
private def box17503_12_gram1574_run16 : Option (Grid 11) := box17503_12_gram1574_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1574_run16_eq : (box17503_12_gram1574_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321082a932a882a5)) = box17503_12_gram1574_run16 := by decide +kernel

private def box17503_12_gram1574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1574_run16.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_12_gram1574_run24 : Option (Grid 11) := box17503_12_gram1574_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1574_run24_eq : (box17503_12_gram1574_run16.bind (run row17503Orientation.signs 1 0xa291)) = box17503_12_gram1574_run24 := by decide +kernel

private theorem box17503_12_gram1574_run : box17503_12_gram1573_left.bind (run row17503Orientation.signs 25 0xa291a921a28091802130321082a932a882a58295a9439043905292a14381a2512130321095a832a891a8a94384a140a1a381) = box17503_12_gram1574_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa291a921a28091802130321082a932a882a58295a9439043905292a14381a2512130321095a832a891a8a94384a140a1a381 box17503_12_gram1574_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a921a28091802130321082a932a882a58295a9439043905292a14381a2512130 box17503_12_gram1574_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a921a28091802130321082a932a882a5 box17503_12_gram1574_run16_eq (box17503_12_gram1574_run24_eq)))

def box17503_12_gram1574 : Tree 11 := .close 25 0xa291a921a28091802130321082a932a882a58295a9439043905292a14381a2512130321095a832a891a8a94384a140a1a381
private theorem box17503_12_gram1574_checked : box17503_12_gram1574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1573_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1574_run (by decide +kernel)

private def box17503_12_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1573_right.bind (run row17503Orientation.signs 8 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a2514251503182a0849091802130321095a893a853a832a851a850a8a28591a4a943904384a140a1a381a081a25182a021a0))).map Grid.toRows)
private def box17503_12_gram1575_run0 : Option (Grid 11) := box17503_12_gram1575_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1575_run0_eq : (box17503_12_gram1573_right.bind (run row17503Orientation.signs 8 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a2514251503182a0849091802130321095a893a853a832a851a850a8a28591a4a943904384a140a1a381a081a25182a021a0)) = box17503_12_gram1575_run0 := by decide +kernel

private def box17503_12_gram1575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1575_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a2514251503182a0849091802130321095a893a853a832a851a850a8a28591a4a943))).map Grid.toRows)
private def box17503_12_gram1575_run8 : Option (Grid 11) := box17503_12_gram1575_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1575_run8_eq : (box17503_12_gram1575_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a2514251503182a0849091802130321095a893a853a832a851a850a8a28591a4a943)) = box17503_12_gram1575_run8 := by decide +kernel

private def box17503_12_gram1575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1575_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a2514251503182a0849091802130321095a8))).map Grid.toRows)
private def box17503_12_gram1575_run16 : Option (Grid 11) := box17503_12_gram1575_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1575_run16_eq : (box17503_12_gram1575_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a2514251503182a0849091802130321095a8)) = box17503_12_gram1575_run16 := by decide +kernel

private def box17503_12_gram1575_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1575_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a251))).map Grid.toRows)
private def box17503_12_gram1575_run24 : Option (Grid 11) := box17503_12_gram1575_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1575_run24_eq : (box17503_12_gram1575_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a251)) = box17503_12_gram1575_run24 := by decide +kernel

private def box17503_12_gram1575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1575_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a92121a0a2903290a280431082a932a84298a098))).map Grid.toRows)
private def box17503_12_gram1575_run32 : Option (Grid 11) := box17503_12_gram1575_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1575_run32_eq : (box17503_12_gram1575_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a92121a0a2903290a280431082a932a84298a098)) = box17503_12_gram1575_run32 := by decide +kernel

private def box17503_12_gram1575_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1575_run32.bind (run row17503Orientation.signs 5 0x943292a142a1a92121a0))).map Grid.toRows)
private def box17503_12_gram1575_run40 : Option (Grid 11) := box17503_12_gram1575_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1575_run40_eq : (box17503_12_gram1575_run32.bind (run row17503Orientation.signs 5 0x943292a142a1a92121a0)) = box17503_12_gram1575_run40 := by decide +kernel

private theorem box17503_12_gram1575_run : box17503_12_gram1573_right.bind (run row17503Orientation.signs 45 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a2514251503182a0849091802130321095a893a853a832a851a850a8a28591a4a943904384a140a1a381a081a25182a021a0) = box17503_12_gram1575_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a2514251503182a0849091802130321095a893a853a832a851a850a8a28591a4a943904384a140a1a381a081a25182a021a0 box17503_12_gram1575_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a2514251503182a0849091802130321095a893a853a832a851a850a8a28591a4a943 box17503_12_gram1575_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a2514251503182a0849091802130321095a8 box17503_12_gram1575_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a251 box17503_12_gram1575_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x943292a142a1a92121a0a2903290a280431082a932a84298a098 box17503_12_gram1575_run32_eq (box17503_12_gram1575_run40_eq)))))

def box17503_12_gram1575 : Tree 11 := .close 45 0x943292a142a1a92121a0a2903290a280431082a932a84298a09840988295a9439043905292a14381a2514251503182a0849091802130321095a893a853a832a851a850a8a28591a4a943904384a140a1a381a081a25182a021a0
private theorem box17503_12_gram1575_checked : box17503_12_gram1575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1573_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1575_run (by decide +kernel)

def box17503_12_gram1573 : Tree 11 := .split 46 0xa25121a09052a25121a0509892859052a25182a021a0a2859285a25182a021a082959285a25182a021a095a893a8a285a943829595a893a851a4a94354a192a14381a251215093a891a851a850a891a451a4a94384a154a1a381a081 8 10 (-56893837345843) box17503_12_gram1574 box17503_12_gram1575
private theorem box17503_12_gram1573_checked : box17503_12_gram1573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1569_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1573_run box17503_12_gram1573_left_eq box17503_12_gram1573_right_eq box17503_12_gram1574_checked box17503_12_gram1575_checked

def box17503_12_gram1569 : Tree 11 := .split 6 0x9543438184a150a1a0818031 1 10 (143883837093418) box17503_12_gram1570 box17503_12_gram1573
private theorem box17503_12_gram1569_checked : box17503_12_gram1569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1568_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1569_run box17503_12_gram1569_left_eq box17503_12_gram1569_right_eq box17503_12_gram1570_checked box17503_12_gram1573_checked

private def box17503_12_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1568_right.bind (run row17503Orientation.signs 8 0x435193a854a1a941503153a891a851a89543a3814381a08184318031))).map Grid.toRows)
private def box17503_12_gram1576_run0 : Option (Grid 11) := box17503_12_gram1576_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1576_run0_eq : (box17503_12_gram1568_right.bind (run row17503Orientation.signs 8 0x435193a854a1a941503153a891a851a89543a3814381a08184318031)) = box17503_12_gram1576_run0 := by decide +kernel

private def box17503_12_gram1576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1576_run0.bind (run row17503Orientation.signs 6 0x435193a854a1a941503153a8))).map Grid.toRows)
private def box17503_12_gram1576_run8 : Option (Grid 11) := box17503_12_gram1576_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1576_run8_eq : (box17503_12_gram1576_run0.bind (run row17503Orientation.signs 6 0x435193a854a1a941503153a8)) = box17503_12_gram1576_run8 := by decide +kernel

private theorem box17503_12_gram1576_run : box17503_12_gram1568_right.bind (run row17503Orientation.signs 14 0x435193a854a1a941503153a891a851a89543a3814381a08184318031) = box17503_12_gram1576_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x435193a854a1a941503153a891a851a89543a3814381a08184318031 box17503_12_gram1576_run0_eq (box17503_12_gram1576_run8_eq)

private def box17503_12_gram1576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1576_run8 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1576_left : Option (Grid 11) := box17503_12_gram1576_leftRows.map Grid.ofRows
private theorem box17503_12_gram1576_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1576_run8 0 0 1 10 (143883837093418) false = box17503_12_gram1576_left := by decide +kernel

private def box17503_12_gram1576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1576_run8 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1576_right : Option (Grid 11) := box17503_12_gram1576_rightRows.map Grid.ofRows
private theorem box17503_12_gram1576_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1576_run8 0 0 1 10 (143883837093418) true = box17503_12_gram1576_right := by decide +kernel

private def box17503_12_gram1577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1576_left.bind (run row17503Orientation.signs 8 0xa285a25121a08295a285a25121a095a893a88295a285a9434351a251215095a893a882959285a94354a1435195a893a853a851a850a882a554a1a381a251a941a031))).map Grid.toRows)
private def box17503_12_gram1577_run0 : Option (Grid 11) := box17503_12_gram1577_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1577_run0_eq : (box17503_12_gram1576_left.bind (run row17503Orientation.signs 8 0xa285a25121a08295a285a25121a095a893a88295a285a9434351a251215095a893a882959285a94354a1435195a893a853a851a850a882a554a1a381a251a941a031)) = box17503_12_gram1577_run0 := by decide +kernel

private def box17503_12_gram1577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1577_run0.bind (run row17503Orientation.signs 8 0xa285a25121a08295a285a25121a095a893a88295a285a9434351a251215095a893a882959285a94354a1435195a893a853a8))).map Grid.toRows)
private def box17503_12_gram1577_run8 : Option (Grid 11) := box17503_12_gram1577_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1577_run8_eq : (box17503_12_gram1577_run0.bind (run row17503Orientation.signs 8 0xa285a25121a08295a285a25121a095a893a88295a285a9434351a251215095a893a882959285a94354a1435195a893a853a8)) = box17503_12_gram1577_run8 := by decide +kernel

private def box17503_12_gram1577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1577_run8.bind (run row17503Orientation.signs 8 0xa285a25121a08295a285a25121a095a893a88295a285a9434351a251215095a893a8))).map Grid.toRows)
private def box17503_12_gram1577_run16 : Option (Grid 11) := box17503_12_gram1577_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1577_run16_eq : (box17503_12_gram1577_run8.bind (run row17503Orientation.signs 8 0xa285a25121a08295a285a25121a095a893a88295a285a9434351a251215095a893a8)) = box17503_12_gram1577_run16 := by decide +kernel

private def box17503_12_gram1577_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1577_run16.bind (run row17503Orientation.signs 8 0xa285a25121a08295a285a25121a095a893a8))).map Grid.toRows)
private def box17503_12_gram1577_run24 : Option (Grid 11) := box17503_12_gram1577_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1577_run24_eq : (box17503_12_gram1577_run16.bind (run row17503Orientation.signs 8 0xa285a25121a08295a285a25121a095a893a8)) = box17503_12_gram1577_run24 := by decide +kernel

private def box17503_12_gram1577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1577_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram1577_run32 : Option (Grid 11) := box17503_12_gram1577_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1577_run32_eq : (box17503_12_gram1577_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram1577_run32 := by decide +kernel

private theorem box17503_12_gram1577_run : box17503_12_gram1576_left.bind (run row17503Orientation.signs 33 0xa285a25121a08295a285a25121a095a893a88295a285a9434351a251215095a893a882959285a94354a1435195a893a853a851a850a882a554a1a381a251a941a031) = box17503_12_gram1577_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa285a25121a08295a285a25121a095a893a88295a285a9434351a251215095a893a882959285a94354a1435195a893a853a851a850a882a554a1a381a251a941a031 box17503_12_gram1577_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa285a25121a08295a285a25121a095a893a88295a285a9434351a251215095a893a882959285a94354a1435195a893a853a8 box17503_12_gram1577_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa285a25121a08295a285a25121a095a893a88295a285a9434351a251215095a893a8 box17503_12_gram1577_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa285a25121a08295a285a25121a095a893a8 box17503_12_gram1577_run24_eq (box17503_12_gram1577_run32_eq))))

private def box17503_12_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1577_run32 0 0 8 10 (-56893837345843) false).map Grid.toRows)
private def box17503_12_gram1577_left : Option (Grid 11) := box17503_12_gram1577_leftRows.map Grid.ofRows
private theorem box17503_12_gram1577_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1577_run32 0 0 8 10 (-56893837345843) false = box17503_12_gram1577_left := by decide +kernel

private def box17503_12_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1577_run32 0 0 8 10 (-56893837345843) true).map Grid.toRows)
private def box17503_12_gram1577_right : Option (Grid 11) := box17503_12_gram1577_rightRows.map Grid.ofRows
private theorem box17503_12_gram1577_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1577_run32 0 0 8 10 (-56893837345843) true = box17503_12_gram1577_right := by decide +kernel

private def box17503_12_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1577_left.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a8429682959285a943435164a995a853a851a8a943a381))).map Grid.toRows)
private def box17503_12_gram1578_run0 : Option (Grid 11) := box17503_12_gram1578_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1578_run0_eq : (box17503_12_gram1577_left.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a8429682959285a943435164a995a853a851a8a943a381)) = box17503_12_gram1578_run0 := by decide +kernel

private def box17503_12_gram1578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1578_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a8429682959285))).map Grid.toRows)
private def box17503_12_gram1578_run8 : Option (Grid 11) := box17503_12_gram1578_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1578_run8_eq : (box17503_12_gram1578_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a8429682959285)) = box17503_12_gram1578_run8 := by decide +kernel

private def box17503_12_gram1578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1578_run8.bind (run row17503Orientation.signs 5 0x321021a43254429392a1))).map Grid.toRows)
private def box17503_12_gram1578_run16 : Option (Grid 11) := box17503_12_gram1578_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1578_run16_eq : (box17503_12_gram1578_run8.bind (run row17503Orientation.signs 5 0x321021a43254429392a1)) = box17503_12_gram1578_run16 := by decide +kernel

private theorem box17503_12_gram1578_run : box17503_12_gram1577_left.bind (run row17503Orientation.signs 21 0x321021a43254429392a1a2512130321093a832a8429682959285a943435164a995a853a851a8a943a381) = box17503_12_gram1578_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321021a43254429392a1a2512130321093a832a8429682959285a943435164a995a853a851a8a943a381 box17503_12_gram1578_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a43254429392a1a2512130321093a832a8429682959285 box17503_12_gram1578_run8_eq (box17503_12_gram1578_run16_eq))

def box17503_12_gram1578 : Tree 11 := .close 21 0x321021a43254429392a1a2512130321093a832a8429682959285a943435164a995a853a851a8a943a381
private theorem box17503_12_gram1578_checked : box17503_12_gram1578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1577_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1578_run (by decide +kernel)

private def box17503_12_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1577_right.bind (run row17503Orientation.signs 8 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a58295a9439043905254a192a14351a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1579_run0 : Option (Grid 11) := box17503_12_gram1579_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1579_run0_eq : (box17503_12_gram1577_right.bind (run row17503Orientation.signs 8 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a58295a9439043905254a192a14351a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081a25121a0)) = box17503_12_gram1579_run0 := by decide +kernel

private def box17503_12_gram1579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1579_run0.bind (run row17503Orientation.signs 8 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a58295a9439043905254a192a14351a251503121a095a893a853a891a851a850a8))).map Grid.toRows)
private def box17503_12_gram1579_run8 : Option (Grid 11) := box17503_12_gram1579_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1579_run8_eq : (box17503_12_gram1579_run0.bind (run row17503Orientation.signs 8 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a58295a9439043905254a192a14351a251503121a095a893a853a891a851a850a8)) = box17503_12_gram1579_run8 := by decide +kernel

private def box17503_12_gram1579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1579_run8.bind (run row17503Orientation.signs 8 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a58295a9439043905254a192a14351a251))).map Grid.toRows)
private def box17503_12_gram1579_run16 : Option (Grid 11) := box17503_12_gram1579_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1579_run16_eq : (box17503_12_gram1579_run8.bind (run row17503Orientation.signs 8 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a58295a9439043905254a192a14351a251)) = box17503_12_gram1579_run16 := by decide +kernel

private def box17503_12_gram1579_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1579_run16.bind (run row17503Orientation.signs 8 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a5))).map Grid.toRows)
private def box17503_12_gram1579_run24 : Option (Grid 11) := box17503_12_gram1579_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1579_run24_eq : (box17503_12_gram1579_run16.bind (run row17503Orientation.signs 8 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a5)) = box17503_12_gram1579_run24 := by decide +kernel

private def box17503_12_gram1579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1579_run24.bind (run row17503Orientation.signs 8 0x5420421021a992a8a2985098409882a59043905292a1a251a9415021))).map Grid.toRows)
private def box17503_12_gram1579_run32 : Option (Grid 11) := box17503_12_gram1579_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1579_run32_eq : (box17503_12_gram1579_run24.bind (run row17503Orientation.signs 8 0x5420421021a992a8a2985098409882a59043905292a1a251a9415021)) = box17503_12_gram1579_run32 := by decide +kernel

private def box17503_12_gram1579_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1579_run32.bind (run row17503Orientation.signs 6 0x5420421021a992a8a2985098))).map Grid.toRows)
private def box17503_12_gram1579_run40 : Option (Grid 11) := box17503_12_gram1579_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1579_run40_eq : (box17503_12_gram1579_run32.bind (run row17503Orientation.signs 6 0x5420421021a992a8a2985098)) = box17503_12_gram1579_run40 := by decide +kernel

private theorem box17503_12_gram1579_run : box17503_12_gram1577_right.bind (run row17503Orientation.signs 46 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a58295a9439043905254a192a14351a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081a25121a0) = box17503_12_gram1579_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a58295a9439043905254a192a14351a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081a25121a0 box17503_12_gram1579_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a58295a9439043905254a192a14351a251503121a095a893a853a891a851a850a8 box17503_12_gram1579_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a58295a9439043905254a192a14351a251 box17503_12_gram1579_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a5 box17503_12_gram1579_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x5420421021a992a8a2985098409882a59043905292a1a251a9415021 box17503_12_gram1579_run32_eq (box17503_12_gram1579_run40_eq)))))

def box17503_12_gram1579 : Tree 11 := .close 46 0x5420421021a992a8a2985098409882a59043905292a1a251a941502191802130321095a893a832a8509882a58295a9439043905254a192a14351a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081a25121a0
private theorem box17503_12_gram1579_checked : box17503_12_gram1579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1577_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1579_run (by decide +kernel)

def box17503_12_gram1577 : Tree 11 := .split 33 0xa285a25121a08295a285a25121a095a893a88295a285a9434351a251215095a893a882959285a94354a1435195a893a853a851a850a882a554a1a381a251a941a031 8 10 (-56893837345843) box17503_12_gram1578 box17503_12_gram1579
private theorem box17503_12_gram1577_checked : box17503_12_gram1577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1576_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1577_run box17503_12_gram1577_left_eq box17503_12_gram1577_right_eq box17503_12_gram1578_checked box17503_12_gram1579_checked

private def box17503_12_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1576_right.bind (run row17503Orientation.signs 8 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130321095a893a892a832a882a5829591a4a94354a192a14351a251215095a853a851a850a851a4a94354a1a381a081a031))).map Grid.toRows)
private def box17503_12_gram1580_run0 : Option (Grid 11) := box17503_12_gram1580_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1580_run0_eq : (box17503_12_gram1576_right.bind (run row17503Orientation.signs 8 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130321095a893a892a832a882a5829591a4a94354a192a14351a251215095a853a851a850a851a4a94354a1a381a081a031)) = box17503_12_gram1580_run0 := by decide +kernel

private def box17503_12_gram1580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1580_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130321095a893a892a832a882a5829591a4a94354a192a14351a251215095a853a8))).map Grid.toRows)
private def box17503_12_gram1580_run8 : Option (Grid 11) := box17503_12_gram1580_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1580_run8_eq : (box17503_12_gram1580_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130321095a893a892a832a882a5829591a4a94354a192a14351a251215095a853a8)) = box17503_12_gram1580_run8 := by decide +kernel

private def box17503_12_gram1580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1580_run8.bind (run row17503Orientation.signs 8 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130321095a893a892a832a882a5829591a4))).map Grid.toRows)
private def box17503_12_gram1580_run16 : Option (Grid 11) := box17503_12_gram1580_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1580_run16_eq : (box17503_12_gram1580_run8.bind (run row17503Orientation.signs 8 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130321095a893a892a832a882a5829591a4)) = box17503_12_gram1580_run16 := by decide +kernel

private def box17503_12_gram1580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1580_run16.bind (run row17503Orientation.signs 8 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130))).map Grid.toRows)
private def box17503_12_gram1580_run24 : Option (Grid 11) := box17503_12_gram1580_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1580_run24_eq : (box17503_12_gram1580_run16.bind (run row17503Orientation.signs 8 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130)) = box17503_12_gram1580_run24 := by decide +kernel

private def box17503_12_gram1580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1580_run24.bind (run row17503Orientation.signs 8 0x905292a1a2519031502191802130321032a993a85098a285))).map Grid.toRows)
private def box17503_12_gram1580_run32 : Option (Grid 11) := box17503_12_gram1580_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1580_run32_eq : (box17503_12_gram1580_run24.bind (run row17503Orientation.signs 8 0x905292a1a2519031502191802130321032a993a85098a285)) = box17503_12_gram1580_run32 := by decide +kernel

private def box17503_12_gram1580_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1580_run32.bind (run row17503Orientation.signs 4 0x905292a1a2519031))).map Grid.toRows)
private def box17503_12_gram1580_run40 : Option (Grid 11) := box17503_12_gram1580_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1580_run40_eq : (box17503_12_gram1580_run32.bind (run row17503Orientation.signs 4 0x905292a1a2519031)) = box17503_12_gram1580_run40 := by decide +kernel

private theorem box17503_12_gram1580_run : box17503_12_gram1576_right.bind (run row17503Orientation.signs 44 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130321095a893a892a832a882a5829591a4a94354a192a14351a251215095a853a851a850a851a4a94354a1a381a081a031) = box17503_12_gram1580_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130321095a893a892a832a882a5829591a4a94354a192a14351a251215095a853a851a850a851a4a94354a1a381a081a031 box17503_12_gram1580_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130321095a893a892a832a882a5829591a4a94354a192a14351a251215095a853a8 box17503_12_gram1580_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130321095a893a892a832a882a5829591a4 box17503_12_gram1580_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130 box17503_12_gram1580_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a1a2519031502191802130321032a993a85098a285 box17503_12_gram1580_run32_eq (box17503_12_gram1580_run40_eq)))))

def box17503_12_gram1580 : Tree 11 := .close 44 0x905292a1a2519031502191802130321032a993a85098a285a94390524351a2519251903150212130321095a893a892a832a882a5829591a4a94354a192a14351a251215095a853a851a850a851a4a94354a1a381a081a031
private theorem box17503_12_gram1580_checked : box17503_12_gram1580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1576_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1580_run (by decide +kernel)

def box17503_12_gram1576 : Tree 11 := .split 14 0x435193a854a1a941503153a891a851a89543a3814381a08184318031 1 10 (143883837093418) box17503_12_gram1577 box17503_12_gram1580
private theorem box17503_12_gram1576_checked : box17503_12_gram1576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1568_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1576_run box17503_12_gram1576_left_eq box17503_12_gram1576_right_eq box17503_12_gram1577_checked box17503_12_gram1580_checked

def box17503_12_gram1568 : Tree 11 := .split 7 0x903193a854a1a94153a891a851a8 1 8 (187740317091245) box17503_12_gram1569 box17503_12_gram1576
private theorem box17503_12_gram1568_checked : box17503_12_gram1568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1560_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1568_run box17503_12_gram1568_left_eq box17503_12_gram1568_right_eq box17503_12_gram1569_checked box17503_12_gram1576_checked

def box17503_12_gram1560 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-63107408756384) box17503_12_gram1561 box17503_12_gram1568
theorem box17503_12_gram1560_checked : box17503_12_gram1560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1532_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1560_run box17503_12_gram1560_left_eq box17503_12_gram1560_right_eq box17503_12_gram1561_checked box17503_12_gram1568_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
