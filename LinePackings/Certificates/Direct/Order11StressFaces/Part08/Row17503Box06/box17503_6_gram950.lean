module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram934_right.bind (run row17503Orientation.signs 4 0x9183938191838431))).map Grid.toRows)
private def box17503_6_gram950_run0 : Option (Grid 11) := box17503_6_gram950_run0Rows.map Grid.ofRows
private theorem box17503_6_gram950_run0_eq : (box17503_6_gram934_right.bind (run row17503Orientation.signs 4 0x9183938191838431)) = box17503_6_gram950_run0 := by decide +kernel

private theorem box17503_6_gram950_run : box17503_6_gram934_right.bind (run row17503Orientation.signs 4 0x9183938191838431) = box17503_6_gram950_run0 :=
  box17503_6_gram950_run0_eq

private def box17503_6_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram950_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram950_left : Option (Grid 11) := box17503_6_gram950_leftRows.map Grid.ofRows
private theorem box17503_6_gram950_left_eq : splitChild? row17503Orientation.signs box17503_6_gram950_run0 0 0 1 10 (133628207861626) false = box17503_6_gram950_left := by decide +kernel

private def box17503_6_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram950_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram950_right : Option (Grid 11) := box17503_6_gram950_rightRows.map Grid.ofRows
private theorem box17503_6_gram950_right_eq : splitChild? row17503Orientation.signs box17503_6_gram950_run0 0 0 1 10 (133628207861626) true = box17503_6_gram950_right := by decide +kernel

private def box17503_6_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram950_left.bind (run row17503Orientation.signs 4 0x9031a94191839381))).map Grid.toRows)
private def box17503_6_gram951_run0 : Option (Grid 11) := box17503_6_gram951_run0Rows.map Grid.ofRows
private theorem box17503_6_gram951_run0_eq : (box17503_6_gram950_left.bind (run row17503Orientation.signs 4 0x9031a94191839381)) = box17503_6_gram951_run0 := by decide +kernel

private theorem box17503_6_gram951_run : box17503_6_gram950_left.bind (run row17503Orientation.signs 4 0x9031a94191839381) = box17503_6_gram951_run0 :=
  box17503_6_gram951_run0_eq

private def box17503_6_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram951_run0 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram951_left : Option (Grid 11) := box17503_6_gram951_leftRows.map Grid.ofRows
private theorem box17503_6_gram951_left_eq : splitChild? row17503Orientation.signs box17503_6_gram951_run0 0 0 8 10 (-57309910024797) false = box17503_6_gram951_left := by decide +kernel

private def box17503_6_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram951_run0 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram951_right : Option (Grid 11) := box17503_6_gram951_rightRows.map Grid.ofRows
private theorem box17503_6_gram951_right_eq : splitChild? row17503Orientation.signs box17503_6_gram951_run0 0 0 8 10 (-57309910024797) true = box17503_6_gram951_right := by decide +kernel

private def box17503_6_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram951_left.bind (run row17503Orientation.signs 3 0xa94191a884a1))).map Grid.toRows)
private def box17503_6_gram952_run0 : Option (Grid 11) := box17503_6_gram952_run0Rows.map Grid.ofRows
private theorem box17503_6_gram952_run0_eq : (box17503_6_gram951_left.bind (run row17503Orientation.signs 3 0xa94191a884a1)) = box17503_6_gram952_run0 := by decide +kernel

private theorem box17503_6_gram952_run : box17503_6_gram951_left.bind (run row17503Orientation.signs 3 0xa94191a884a1) = box17503_6_gram952_run0 :=
  box17503_6_gram952_run0_eq

private def box17503_6_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram952_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram952_left : Option (Grid 11) := box17503_6_gram952_leftRows.map Grid.ofRows
private theorem box17503_6_gram952_left_eq : splitChild? row17503Orientation.signs box17503_6_gram952_run0 0 0 1 8 (184904952186484) false = box17503_6_gram952_left := by decide +kernel

private def box17503_6_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram952_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram952_right : Option (Grid 11) := box17503_6_gram952_rightRows.map Grid.ofRows
private theorem box17503_6_gram952_right_eq : splitChild? row17503Orientation.signs box17503_6_gram952_run0 0 0 1 8 (184904952186484) true = box17503_6_gram952_right := by decide +kernel

private def box17503_6_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram952_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a28591a49183a94382a093a8a985a943954375a154a14381a251215093a853a851a850a8a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram953_run0 : Option (Grid 11) := box17503_6_gram953_run0Rows.map Grid.ofRows
private theorem box17503_6_gram953_run0_eq : (box17503_6_gram952_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a28591a49183a94382a093a8a985a943954375a154a14381a251215093a853a851a850a8a94384a1a38193814381a0818031)) = box17503_6_gram953_run0 := by decide +kernel

private def box17503_6_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram953_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a28591a49183a94382a093a8a985a943954375a154a14381a251215093a853a851a8))).map Grid.toRows)
private def box17503_6_gram953_run8 : Option (Grid 11) := box17503_6_gram953_run8Rows.map Grid.ofRows
private theorem box17503_6_gram953_run8_eq : (box17503_6_gram953_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a28591a49183a94382a093a8a985a943954375a154a14381a251215093a853a851a8)) = box17503_6_gram953_run8 := by decide +kernel

private def box17503_6_gram953_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram953_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a28591a49183a94382a093a8a985a9439543))).map Grid.toRows)
private def box17503_6_gram953_run16 : Option (Grid 11) := box17503_6_gram953_run16Rows.map Grid.ofRows
private theorem box17503_6_gram953_run16_eq : (box17503_6_gram953_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a28591a49183a94382a093a8a985a9439543)) = box17503_6_gram953_run16 := by decide +kernel

private def box17503_6_gram953_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram953_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a285))).map Grid.toRows)
private def box17503_6_gram953_run24 : Option (Grid 11) := box17503_6_gram953_run24Rows.map Grid.ofRows
private theorem box17503_6_gram953_run24_eq : (box17503_6_gram953_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a285)) = box17503_6_gram953_run24 := by decide +kernel

private def box17503_6_gram953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram953_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321032a921a993a89276))).map Grid.toRows)
private def box17503_6_gram953_run32 : Option (Grid 11) := box17503_6_gram953_run32Rows.map Grid.ofRows
private theorem box17503_6_gram953_run32_eq : (box17503_6_gram953_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321032a921a993a89276)) = box17503_6_gram953_run32 := by decide +kernel

private def box17503_6_gram953_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram953_run32.bind (run row17503Orientation.signs 3 0x92a1a291a251))).map Grid.toRows)
private def box17503_6_gram953_run40 : Option (Grid 11) := box17503_6_gram953_run40Rows.map Grid.ofRows
private theorem box17503_6_gram953_run40_eq : (box17503_6_gram953_run32.bind (run row17503Orientation.signs 3 0x92a1a291a251)) = box17503_6_gram953_run40 := by decide +kernel

private theorem box17503_6_gram953_run : box17503_6_gram952_left.bind (run row17503Orientation.signs 43 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a28591a49183a94382a093a8a985a943954375a154a14381a251215093a853a851a850a8a94384a1a38193814381a0818031) = box17503_6_gram953_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a28591a49183a94382a093a8a985a943954375a154a14381a251215093a853a851a850a8a94384a1a38193814381a0818031 box17503_6_gram953_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a28591a49183a94382a093a8a985a943954375a154a14381a251215093a853a851a8 box17503_6_gram953_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a28591a49183a94382a093a8a985a9439543 box17503_6_gram953_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a285 box17503_6_gram953_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x92a1a291a251a92121305120321032a921a993a89276 box17503_6_gram953_run32_eq (box17503_6_gram953_run40_eq)))))

def box17503_6_gram953 : Tree 11 := .close 43 0x92a1a291a251a92121305120321032a921a993a89276a285a94397a1725182a021a093a8a28591a49183a94382a093a8a985a943954375a154a14381a251215093a853a851a850a8a94384a1a38193814381a0818031
private theorem box17503_6_gram953_checked : box17503_6_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram952_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram953_run (by decide +kernel)

private def box17503_6_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram952_right.bind (run row17503Orientation.signs 8 0xa285829592a195a893a8a94191a4a251215091a850a8a985954354a14381a08153a851a8a08384a150a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram954_run0 : Option (Grid 11) := box17503_6_gram954_run0Rows.map Grid.ofRows
private theorem box17503_6_gram954_run0_eq : (box17503_6_gram952_right.bind (run row17503Orientation.signs 8 0xa285829592a195a893a8a94191a4a251215091a850a8a985954354a14381a08153a851a8a08384a150a1a3819381a0818031)) = box17503_6_gram954_run0 := by decide +kernel

private def box17503_6_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram954_run0.bind (run row17503Orientation.signs 8 0xa285829592a195a893a8a94191a4a251215091a850a8a985954354a14381a08153a8))).map Grid.toRows)
private def box17503_6_gram954_run8 : Option (Grid 11) := box17503_6_gram954_run8Rows.map Grid.ofRows
private theorem box17503_6_gram954_run8_eq : (box17503_6_gram954_run0.bind (run row17503Orientation.signs 8 0xa285829592a195a893a8a94191a4a251215091a850a8a985954354a14381a08153a8)) = box17503_6_gram954_run8 := by decide +kernel

private def box17503_6_gram954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram954_run8.bind (run row17503Orientation.signs 8 0xa285829592a195a893a8a94191a4a2512150))).map Grid.toRows)
private def box17503_6_gram954_run16 : Option (Grid 11) := box17503_6_gram954_run16Rows.map Grid.ofRows
private theorem box17503_6_gram954_run16_eq : (box17503_6_gram954_run8.bind (run row17503Orientation.signs 8 0xa285829592a195a893a8a94191a4a2512150)) = box17503_6_gram954_run16 := by decide +kernel

private def box17503_6_gram954_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram954_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_6_gram954_run24 : Option (Grid 11) := box17503_6_gram954_run24Rows.map Grid.ofRows
private theorem box17503_6_gram954_run24_eq : (box17503_6_gram954_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_6_gram954_run24 := by decide +kernel

private theorem box17503_6_gram954_run : box17503_6_gram952_right.bind (run row17503Orientation.signs 25 0xa285829592a195a893a8a94191a4a251215091a850a8a985954354a14381a08153a851a8a08384a150a1a3819381a0818031) = box17503_6_gram954_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa285829592a195a893a8a94191a4a251215091a850a8a985954354a14381a08153a851a8a08384a150a1a3819381a0818031 box17503_6_gram954_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa285829592a195a893a8a94191a4a251215091a850a8a985954354a14381a08153a8 box17503_6_gram954_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa285829592a195a893a8a94191a4a2512150 box17503_6_gram954_run16_eq (box17503_6_gram954_run24_eq)))

private def box17503_6_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram954_run24 0 0 1 10 (127268349708557) false).map Grid.toRows)
private def box17503_6_gram954_left : Option (Grid 11) := box17503_6_gram954_leftRows.map Grid.ofRows
private theorem box17503_6_gram954_left_eq : splitChild? row17503Orientation.signs box17503_6_gram954_run24 0 0 1 10 (127268349708557) false = box17503_6_gram954_left := by decide +kernel

private def box17503_6_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram954_run24 0 0 1 10 (127268349708557) true).map Grid.toRows)
private def box17503_6_gram954_right : Option (Grid 11) := box17503_6_gram954_rightRows.map Grid.ofRows
private theorem box17503_6_gram954_right_eq : splitChild? row17503Orientation.signs box17503_6_gram954_run24 0 0 1 10 (127268349708557) true = box17503_6_gram954_right := by decide +kernel

private def box17503_6_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram954_left.bind (run row17503Orientation.signs 8 0x905250424298927654a192a1a2517251425182a021a051a897a175a184a190a140a1a081a251a941))).map Grid.toRows)
private def box17503_6_gram955_run0 : Option (Grid 11) := box17503_6_gram955_run0Rows.map Grid.ofRows
private theorem box17503_6_gram955_run0_eq : (box17503_6_gram954_left.bind (run row17503Orientation.signs 8 0x905250424298927654a192a1a2517251425182a021a051a897a175a184a190a140a1a081a251a941)) = box17503_6_gram955_run0 := by decide +kernel

private def box17503_6_gram955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram955_run0.bind (run row17503Orientation.signs 8 0x905250424298927654a192a1a2517251425182a021a051a8))).map Grid.toRows)
private def box17503_6_gram955_run8 : Option (Grid 11) := box17503_6_gram955_run8Rows.map Grid.ofRows
private theorem box17503_6_gram955_run8_eq : (box17503_6_gram955_run0.bind (run row17503Orientation.signs 8 0x905250424298927654a192a1a2517251425182a021a051a8)) = box17503_6_gram955_run8 := by decide +kernel

private def box17503_6_gram955_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram955_run8.bind (run row17503Orientation.signs 4 0x9052504242989276))).map Grid.toRows)
private def box17503_6_gram955_run16 : Option (Grid 11) := box17503_6_gram955_run16Rows.map Grid.ofRows
private theorem box17503_6_gram955_run16_eq : (box17503_6_gram955_run8.bind (run row17503Orientation.signs 4 0x9052504242989276)) = box17503_6_gram955_run16 := by decide +kernel

private theorem box17503_6_gram955_run : box17503_6_gram954_left.bind (run row17503Orientation.signs 20 0x905250424298927654a192a1a2517251425182a021a051a897a175a184a190a140a1a081a251a941) = box17503_6_gram955_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x905250424298927654a192a1a2517251425182a021a051a897a175a184a190a140a1a081a251a941 box17503_6_gram955_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x905250424298927654a192a1a2517251425182a021a051a8 box17503_6_gram955_run8_eq (box17503_6_gram955_run16_eq))

def box17503_6_gram955 : Tree 11 := .close 20 0x905250424298927654a192a1a2517251425182a021a051a897a175a184a190a140a1a081a251a941
private theorem box17503_6_gram955_checked : box17503_6_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram954_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram955_run (by decide +kernel)

private def box17503_6_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram954_right.bind (run row17503Orientation.signs 8 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052605292a1a25121a064a995a893a850988295905275a192a1a251a941903121a095a891a851a891a4a94384a1a381a081))).map Grid.toRows)
private def box17503_6_gram956_run0 : Option (Grid 11) := box17503_6_gram956_run0Rows.map Grid.ofRows
private theorem box17503_6_gram956_run0_eq : (box17503_6_gram954_right.bind (run row17503Orientation.signs 8 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052605292a1a25121a064a995a893a850988295905275a192a1a251a941903121a095a891a851a891a4a94384a1a381a081)) = box17503_6_gram956_run0 := by decide +kernel

private def box17503_6_gram956_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram956_run0.bind (run row17503Orientation.signs 8 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052605292a1a25121a064a995a893a850988295905275a192a1a251a941903121a0))).map Grid.toRows)
private def box17503_6_gram956_run8 : Option (Grid 11) := box17503_6_gram956_run8Rows.map Grid.ofRows
private theorem box17503_6_gram956_run8_eq : (box17503_6_gram956_run0.bind (run row17503Orientation.signs 8 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052605292a1a25121a064a995a893a850988295905275a192a1a251a941903121a0)) = box17503_6_gram956_run8 := by decide +kernel

private def box17503_6_gram956_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram956_run8.bind (run row17503Orientation.signs 8 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052605292a1a25121a064a995a893a85098))).map Grid.toRows)
private def box17503_6_gram956_run16 : Option (Grid 11) := box17503_6_gram956_run16Rows.map Grid.ofRows
private theorem box17503_6_gram956_run16_eq : (box17503_6_gram956_run8.bind (run row17503Orientation.signs 8 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052605292a1a25121a064a995a893a85098)) = box17503_6_gram956_run16 := by decide +kernel

private def box17503_6_gram956_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram956_run16.bind (run row17503Orientation.signs 8 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052))).map Grid.toRows)
private def box17503_6_gram956_run24 : Option (Grid 11) := box17503_6_gram956_run24Rows.map Grid.ofRows
private theorem box17503_6_gram956_run24_eq : (box17503_6_gram956_run16.bind (run row17503Orientation.signs 8 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052)) = box17503_6_gram956_run24 := by decide +kernel

private def box17503_6_gram956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram956_run24.bind (run row17503Orientation.signs 8 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a04191809130213061203210))).map Grid.toRows)
private def box17503_6_gram956_run32 : Option (Grid 11) := box17503_6_gram956_run32Rows.map Grid.ofRows
private theorem box17503_6_gram956_run32_eq : (box17503_6_gram956_run24.bind (run row17503Orientation.signs 8 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a04191809130213061203210)) = box17503_6_gram956_run32 := by decide +kernel

private def box17503_6_gram956_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram956_run32.bind (run row17503Orientation.signs 8 0xa21021a9a09892769076a2856092605297a192a190a170a16571a251))).map Grid.toRows)
private def box17503_6_gram956_run40 : Option (Grid 11) := box17503_6_gram956_run40Rows.map Grid.ofRows
private theorem box17503_6_gram956_run40_eq : (box17503_6_gram956_run32.bind (run row17503Orientation.signs 8 0xa21021a9a09892769076a2856092605297a192a190a170a16571a251)) = box17503_6_gram956_run40 := by decide +kernel

private def box17503_6_gram956_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram956_run40.bind (run row17503Orientation.signs 6 0xa21021a9a09892769076a285))).map Grid.toRows)
private def box17503_6_gram956_run48 : Option (Grid 11) := box17503_6_gram956_run48Rows.map Grid.ofRows
private theorem box17503_6_gram956_run48_eq : (box17503_6_gram956_run40.bind (run row17503Orientation.signs 6 0xa21021a9a09892769076a285)) = box17503_6_gram956_run48 := by decide +kernel

private theorem box17503_6_gram956_run : box17503_6_gram954_right.bind (run row17503Orientation.signs 54 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052605292a1a25121a064a995a893a850988295905275a192a1a251a941903121a095a891a851a891a4a94384a1a381a081) = box17503_6_gram956_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052605292a1a25121a064a995a893a850988295905275a192a1a251a941903121a095a891a851a891a4a94384a1a381a081 box17503_6_gram956_run0_eq (run_from_eq row17503Orientation.signs 8 38 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052605292a1a25121a064a995a893a850988295905275a192a1a251a941903121a0 box17503_6_gram956_run8_eq (run_from_eq row17503Orientation.signs 8 30 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052605292a1a25121a064a995a893a85098 box17503_6_gram956_run16_eq (run_from_eq row17503Orientation.signs 8 22 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052 box17503_6_gram956_run24_eq (run_from_eq row17503Orientation.signs 8 14 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a04191809130213061203210 box17503_6_gram956_run32_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a9a09892769076a2856092605297a192a190a170a16571a251 box17503_6_gram956_run40_eq (box17503_6_gram956_run48_eq))))))

def box17503_6_gram956 : Tree 11 := .close 54 0xa21021a9a09892769076a2856092605297a192a190a170a16571a2517251a941a0419180913021306120321032a85098409882a58295a28561949052605292a1a25121a064a995a893a850988295905275a192a1a251a941903121a095a891a851a891a4a94384a1a381a081
private theorem box17503_6_gram956_checked : box17503_6_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram954_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram956_run (by decide +kernel)

def box17503_6_gram954 : Tree 11 := .split 25 0xa285829592a195a893a8a94191a4a251215091a850a8a985954354a14381a08153a851a8a08384a150a1a3819381a0818031 1 10 (127268349708557) box17503_6_gram955 box17503_6_gram956
private theorem box17503_6_gram954_checked : box17503_6_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram952_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram954_run box17503_6_gram954_left_eq box17503_6_gram954_right_eq box17503_6_gram955_checked box17503_6_gram956_checked

def box17503_6_gram952 : Tree 11 := .split 3 0xa94191a884a1 1 8 (184904952186484) box17503_6_gram953 box17503_6_gram954
private theorem box17503_6_gram952_checked : box17503_6_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram951_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram952_run box17503_6_gram952_left_eq box17503_6_gram952_right_eq box17503_6_gram953_checked box17503_6_gram954_checked

private theorem box17503_6_gram957_run : box17503_6_gram951_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram951_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram951_right

private def box17503_6_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram951_right 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram957_left : Option (Grid 11) := box17503_6_gram957_leftRows.map Grid.ofRows
private theorem box17503_6_gram957_left_eq : splitChild? row17503Orientation.signs box17503_6_gram951_right 0 0 1 8 (184904952186484) false = box17503_6_gram957_left := by decide +kernel

private def box17503_6_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram951_right 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram957_right : Option (Grid 11) := box17503_6_gram957_rightRows.map Grid.ofRows
private theorem box17503_6_gram957_right_eq : splitChild? row17503Orientation.signs box17503_6_gram951_right 0 0 1 8 (184904952186484) true = box17503_6_gram957_right := by decide +kernel

private def box17503_6_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram957_left.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0a28592859183954382a093a8a94354a14381a251a941215093a853a851a850a89184918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram958_run0 : Option (Grid 11) := box17503_6_gram958_run0Rows.map Grid.ofRows
private theorem box17503_6_gram958_run0_eq : (box17503_6_gram957_left.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0a28592859183954382a093a8a94354a14381a251a941215093a853a851a850a89184918384a140a1a3819381a0818031)) = box17503_6_gram958_run0 := by decide +kernel

private def box17503_6_gram958_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram958_run0.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0a28592859183954382a093a8a94354a14381a251a941215093a853a851a850a8))).map Grid.toRows)
private def box17503_6_gram958_run8 : Option (Grid 11) := box17503_6_gram958_run8Rows.map Grid.ofRows
private theorem box17503_6_gram958_run8_eq : (box17503_6_gram958_run0.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0a28592859183954382a093a8a94354a14381a251a941215093a853a851a850a8)) = box17503_6_gram958_run8 := by decide +kernel

private def box17503_6_gram958_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram958_run8.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0a28592859183954382a093a8a94354a1))).map Grid.toRows)
private def box17503_6_gram958_run16 : Option (Grid 11) := box17503_6_gram958_run16Rows.map Grid.ofRows
private theorem box17503_6_gram958_run16_eq : (box17503_6_gram958_run8.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0a28592859183954382a093a8a94354a1)) = box17503_6_gram958_run16 := by decide +kernel

private def box17503_6_gram958_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram958_run16.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0))).map Grid.toRows)
private def box17503_6_gram958_run24 : Option (Grid 11) := box17503_6_gram958_run24Rows.map Grid.ofRows
private theorem box17503_6_gram958_run24_eq : (box17503_6_gram958_run16.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0)) = box17503_6_gram958_run24 := by decide +kernel

private def box17503_6_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram958_run24.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a0418490a980a940))).map Grid.toRows)
private def box17503_6_gram958_run32 : Option (Grid 11) := box17503_6_gram958_run32Rows.map Grid.ofRows
private theorem box17503_6_gram958_run32_eq : (box17503_6_gram958_run24.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a0418490a980a940)) = box17503_6_gram958_run32 := by decide +kernel

private def box17503_6_gram958_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram958_run32.bind (run row17503Orientation.signs 2 0x90844093))).map Grid.toRows)
private def box17503_6_gram958_run40 : Option (Grid 11) := box17503_6_gram958_run40Rows.map Grid.ofRows
private theorem box17503_6_gram958_run40_eq : (box17503_6_gram958_run32.bind (run row17503Orientation.signs 2 0x90844093)) = box17503_6_gram958_run40 := by decide +kernel

private theorem box17503_6_gram958_run : box17503_6_gram957_left.bind (run row17503Orientation.signs 42 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0a28592859183954382a093a8a94354a14381a251a941215093a853a851a850a89184918384a140a1a3819381a0818031) = box17503_6_gram958_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0a28592859183954382a093a8a94354a14381a251a941215093a853a851a850a89184918384a140a1a3819381a0818031 box17503_6_gram958_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0a28592859183954382a093a8a94354a14381a251a941215093a853a851a850a8 box17503_6_gram958_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0a28592859183954382a093a8a94354a1 box17503_6_gram958_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0 box17503_6_gram958_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9084409390a2905240a14381a0418490a980a940 box17503_6_gram958_run32_eq (box17503_6_gram958_run40_eq)))))

def box17503_6_gram958 : Tree 11 := .close 42 0x9084409390a2905240a14381a0418490a980a94093a84098a285928590439052a94182a0a28592859183954382a093a8a94354a14381a251a941215093a853a851a850a89184918384a140a1a3819381a0818031
private theorem box17503_6_gram958_checked : box17503_6_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram957_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram958_run (by decide +kernel)

private def box17503_6_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram957_right.bind (run row17503Orientation.signs 8 0x905295a89285a94395a893a882a0a285a94382a093a8a28582a0a28582a0a28582a0954354a193814381a251a941215053a891a851a850a884a140a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram959_run0 : Option (Grid 11) := box17503_6_gram959_run0Rows.map Grid.ofRows
private theorem box17503_6_gram959_run0_eq : (box17503_6_gram957_right.bind (run row17503Orientation.signs 8 0x905295a89285a94395a893a882a0a285a94382a093a8a28582a0a28582a0a28582a0954354a193814381a251a941215053a891a851a850a884a140a1a381a0818031)) = box17503_6_gram959_run0 := by decide +kernel

private def box17503_6_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram959_run0.bind (run row17503Orientation.signs 8 0x905295a89285a94395a893a882a0a285a94382a093a8a28582a0a28582a0a28582a0954354a193814381a251a941215053a8))).map Grid.toRows)
private def box17503_6_gram959_run8 : Option (Grid 11) := box17503_6_gram959_run8Rows.map Grid.ofRows
private theorem box17503_6_gram959_run8_eq : (box17503_6_gram959_run0.bind (run row17503Orientation.signs 8 0x905295a89285a94395a893a882a0a285a94382a093a8a28582a0a28582a0a28582a0954354a193814381a251a941215053a8)) = box17503_6_gram959_run8 := by decide +kernel

private def box17503_6_gram959_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram959_run8.bind (run row17503Orientation.signs 8 0x905295a89285a94395a893a882a0a285a94382a093a8a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_6_gram959_run16 : Option (Grid 11) := box17503_6_gram959_run16Rows.map Grid.ofRows
private theorem box17503_6_gram959_run16_eq : (box17503_6_gram959_run8.bind (run row17503Orientation.signs 8 0x905295a89285a94395a893a882a0a285a94382a093a8a28582a0a28582a0a28582a0)) = box17503_6_gram959_run16 := by decide +kernel

private def box17503_6_gram959_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram959_run16.bind (run row17503Orientation.signs 8 0x905295a89285a94395a893a882a0a285a943))).map Grid.toRows)
private def box17503_6_gram959_run24 : Option (Grid 11) := box17503_6_gram959_run24Rows.map Grid.ofRows
private theorem box17503_6_gram959_run24_eq : (box17503_6_gram959_run16.bind (run row17503Orientation.signs 8 0x905295a89285a94395a893a882a0a285a943)) = box17503_6_gram959_run24 := by decide +kernel

private def box17503_6_gram959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram959_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_6_gram959_run32 : Option (Grid 11) := box17503_6_gram959_run32Rows.map Grid.ofRows
private theorem box17503_6_gram959_run32_eq : (box17503_6_gram959_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_6_gram959_run32 := by decide +kernel

private theorem box17503_6_gram959_run : box17503_6_gram957_right.bind (run row17503Orientation.signs 33 0x905295a89285a94395a893a882a0a285a94382a093a8a28582a0a28582a0a28582a0954354a193814381a251a941215053a891a851a850a884a140a1a381a0818031) = box17503_6_gram959_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905295a89285a94395a893a882a0a285a94382a093a8a28582a0a28582a0a28582a0954354a193814381a251a941215053a891a851a850a884a140a1a381a0818031 box17503_6_gram959_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905295a89285a94395a893a882a0a285a94382a093a8a28582a0a28582a0a28582a0954354a193814381a251a941215053a8 box17503_6_gram959_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905295a89285a94395a893a882a0a285a94382a093a8a28582a0a28582a0a28582a0 box17503_6_gram959_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905295a89285a94395a893a882a0a285a943 box17503_6_gram959_run24_eq (box17503_6_gram959_run32_eq))))

private def box17503_6_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram959_run32 0 0 8 10 (-50950051871728) false).map Grid.toRows)
private def box17503_6_gram959_left : Option (Grid 11) := box17503_6_gram959_leftRows.map Grid.ofRows
private theorem box17503_6_gram959_left_eq : splitChild? row17503Orientation.signs box17503_6_gram959_run32 0 0 8 10 (-50950051871728) false = box17503_6_gram959_left := by decide +kernel

private def box17503_6_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram959_run32 0 0 8 10 (-50950051871728) true).map Grid.toRows)
private def box17503_6_gram959_right : Option (Grid 11) := box17503_6_gram959_rightRows.map Grid.ofRows
private theorem box17503_6_gram959_right_eq : splitChild? row17503Orientation.signs box17503_6_gram959_run32 0 0 8 10 (-50950051871728) true = box17503_6_gram959_right := by decide +kernel

private def box17503_6_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram959_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29892768295a94343817251849097a891a4a9439043905287a175a121a095a893a851a8a985a28587a3a943a381a081))).map Grid.toRows)
private def box17503_6_gram960_run0 : Option (Grid 11) := box17503_6_gram960_run0Rows.map Grid.ofRows
private theorem box17503_6_gram960_run0_eq : (box17503_6_gram959_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29892768295a94343817251849097a891a4a9439043905287a175a121a095a893a851a8a985a28587a3a943a381a081)) = box17503_6_gram960_run0 := by decide +kernel

private def box17503_6_gram960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram960_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29892768295a94343817251849097a891a4a9439043905287a175a121a095a8))).map Grid.toRows)
private def box17503_6_gram960_run8 : Option (Grid 11) := box17503_6_gram960_run8Rows.map Grid.ofRows
private theorem box17503_6_gram960_run8_eq : (box17503_6_gram960_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29892768295a94343817251849097a891a4a9439043905287a175a121a095a8)) = box17503_6_gram960_run8 := by decide +kernel

private def box17503_6_gram960_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram960_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29892768295a94343817251849097a8))).map Grid.toRows)
private def box17503_6_gram960_run16 : Option (Grid 11) := box17503_6_gram960_run16Rows.map Grid.ofRows
private theorem box17503_6_gram960_run16_eq : (box17503_6_gram960_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29892768295a94343817251849097a8)) = box17503_6_gram960_run16 := by decide +kernel

private def box17503_6_gram960_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram960_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_6_gram960_run24 : Option (Grid 11) := box17503_6_gram960_run24Rows.map Grid.ofRows
private theorem box17503_6_gram960_run24_eq : (box17503_6_gram960_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_6_gram960_run24 := by decide +kernel

private theorem box17503_6_gram960_run : box17503_6_gram959_left.bind (run row17503Orientation.signs 28 0x321032a921a993a8a29892768295a94343817251849097a891a4a9439043905287a175a121a095a893a851a8a985a28587a3a943a381a081) = box17503_6_gram960_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a993a8a29892768295a94343817251849097a891a4a9439043905287a175a121a095a893a851a8a985a28587a3a943a381a081 box17503_6_gram960_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a8a29892768295a94343817251849097a891a4a9439043905287a175a121a095a8 box17503_6_gram960_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a8a29892768295a94343817251849097a8 box17503_6_gram960_run16_eq (box17503_6_gram960_run24_eq)))

def box17503_6_gram960 : Tree 11 := .close 28 0x321032a921a993a8a29892768295a94343817251849097a891a4a9439043905287a175a121a095a893a851a8a985a28587a3a943a381a081
private theorem box17503_6_gram960_checked : box17503_6_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram959_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram960_run (by decide +kernel)

private def box17503_6_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram959_right.bind (run row17503Orientation.signs 8 0x9052504292a150a1a251a941a0419041a980914021409130a298429840988295928591a4905254a140a14251a04182a021a0849095a893a851a850a84098a985a2859285a943904384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_6_gram961_run0 : Option (Grid 11) := box17503_6_gram961_run0Rows.map Grid.ofRows
private theorem box17503_6_gram961_run0_eq : (box17503_6_gram959_right.bind (run row17503Orientation.signs 8 0x9052504292a150a1a251a941a0419041a980914021409130a298429840988295928591a4905254a140a14251a04182a021a0849095a893a851a850a84098a985a2859285a943904384a140a1a381a08182a0)) = box17503_6_gram961_run0 := by decide +kernel

private def box17503_6_gram961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram961_run0.bind (run row17503Orientation.signs 8 0x9052504292a150a1a251a941a0419041a980914021409130a298429840988295928591a4905254a140a14251a04182a021a0849095a893a851a850a84098a985a285))).map Grid.toRows)
private def box17503_6_gram961_run8 : Option (Grid 11) := box17503_6_gram961_run8Rows.map Grid.ofRows
private theorem box17503_6_gram961_run8_eq : (box17503_6_gram961_run0.bind (run row17503Orientation.signs 8 0x9052504292a150a1a251a941a0419041a980914021409130a298429840988295928591a4905254a140a14251a04182a021a0849095a893a851a850a84098a985a285)) = box17503_6_gram961_run8 := by decide +kernel

private def box17503_6_gram961_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram961_run8.bind (run row17503Orientation.signs 8 0x9052504292a150a1a251a941a0419041a980914021409130a298429840988295928591a4905254a140a14251a04182a021a0))).map Grid.toRows)
private def box17503_6_gram961_run16 : Option (Grid 11) := box17503_6_gram961_run16Rows.map Grid.ofRows
private theorem box17503_6_gram961_run16_eq : (box17503_6_gram961_run8.bind (run row17503Orientation.signs 8 0x9052504292a150a1a251a941a0419041a980914021409130a298429840988295928591a4905254a140a14251a04182a021a0)) = box17503_6_gram961_run16 := by decide +kernel

private def box17503_6_gram961_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram961_run16.bind (run row17503Orientation.signs 8 0x9052504292a150a1a251a941a0419041a980914021409130a2984298409882959285))).map Grid.toRows)
private def box17503_6_gram961_run24 : Option (Grid 11) := box17503_6_gram961_run24Rows.map Grid.ofRows
private theorem box17503_6_gram961_run24_eq : (box17503_6_gram961_run16.bind (run row17503Orientation.signs 8 0x9052504292a150a1a251a941a0419041a980914021409130a2984298409882959285)) = box17503_6_gram961_run24 := by decide +kernel

private def box17503_6_gram961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram961_run24.bind (run row17503Orientation.signs 8 0x9052504292a150a1a251a941a0419041a980))).map Grid.toRows)
private def box17503_6_gram961_run32 : Option (Grid 11) := box17503_6_gram961_run32Rows.map Grid.ofRows
private theorem box17503_6_gram961_run32_eq : (box17503_6_gram961_run24.bind (run row17503Orientation.signs 8 0x9052504292a150a1a251a941a0419041a980)) = box17503_6_gram961_run32 := by decide +kernel

private def box17503_6_gram961_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram961_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_6_gram961_run40 : Option (Grid 11) := box17503_6_gram961_run40Rows.map Grid.ofRows
private theorem box17503_6_gram961_run40_eq : (box17503_6_gram961_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_6_gram961_run40 := by decide +kernel

private theorem box17503_6_gram961_run : box17503_6_gram959_right.bind (run row17503Orientation.signs 41 0x9052504292a150a1a251a941a0419041a980914021409130a298429840988295928591a4905254a140a14251a04182a021a0849095a893a851a850a84098a985a2859285a943904384a140a1a381a08182a0) = box17503_6_gram961_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x9052504292a150a1a251a941a0419041a980914021409130a298429840988295928591a4905254a140a14251a04182a021a0849095a893a851a850a84098a985a2859285a943904384a140a1a381a08182a0 box17503_6_gram961_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x9052504292a150a1a251a941a0419041a980914021409130a298429840988295928591a4905254a140a14251a04182a021a0849095a893a851a850a84098a985a285 box17503_6_gram961_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x9052504292a150a1a251a941a0419041a980914021409130a298429840988295928591a4905254a140a14251a04182a021a0 box17503_6_gram961_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x9052504292a150a1a251a941a0419041a980914021409130a2984298409882959285 box17503_6_gram961_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x9052504292a150a1a251a941a0419041a980 box17503_6_gram961_run32_eq (box17503_6_gram961_run40_eq)))))

def box17503_6_gram961 : Tree 11 := .close 41 0x9052504292a150a1a251a941a0419041a980914021409130a298429840988295928591a4905254a140a14251a04182a021a0849095a893a851a850a84098a985a2859285a943904384a140a1a381a08182a0
private theorem box17503_6_gram961_checked : box17503_6_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram959_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram961_run (by decide +kernel)

def box17503_6_gram959 : Tree 11 := .split 33 0x905295a89285a94395a893a882a0a285a94382a093a8a28582a0a28582a0a28582a0954354a193814381a251a941215053a891a851a850a884a140a1a381a0818031 8 10 (-50950051871728) box17503_6_gram960 box17503_6_gram961
private theorem box17503_6_gram959_checked : box17503_6_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram957_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram959_run box17503_6_gram959_left_eq box17503_6_gram959_right_eq box17503_6_gram960_checked box17503_6_gram961_checked

def box17503_6_gram957 : Tree 11 := .split 0 0x0 1 8 (184904952186484) box17503_6_gram958 box17503_6_gram959
private theorem box17503_6_gram957_checked : box17503_6_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram951_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram957_run box17503_6_gram957_left_eq box17503_6_gram957_right_eq box17503_6_gram958_checked box17503_6_gram959_checked

def box17503_6_gram951 : Tree 11 := .split 4 0x9031a94191839381 8 10 (-57309910024797) box17503_6_gram952 box17503_6_gram957
private theorem box17503_6_gram951_checked : box17503_6_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram950_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram951_run box17503_6_gram951_left_eq box17503_6_gram951_right_eq box17503_6_gram952_checked box17503_6_gram957_checked

private def box17503_6_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram950_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_6_gram962_run0 : Option (Grid 11) := box17503_6_gram962_run0Rows.map Grid.ofRows
private theorem box17503_6_gram962_run0_eq : (box17503_6_gram950_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_6_gram962_run0 := by decide +kernel

private theorem box17503_6_gram962_run : box17503_6_gram950_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_6_gram962_run0 :=
  box17503_6_gram962_run0_eq

private def box17503_6_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram962_run0 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram962_left : Option (Grid 11) := box17503_6_gram962_leftRows.map Grid.ofRows
private theorem box17503_6_gram962_left_eq : splitChild? row17503Orientation.signs box17503_6_gram962_run0 0 0 8 10 (-57309910024797) false = box17503_6_gram962_left := by decide +kernel

private def box17503_6_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram962_run0 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram962_right : Option (Grid 11) := box17503_6_gram962_rightRows.map Grid.ofRows
private theorem box17503_6_gram962_right_eq : splitChild? row17503Orientation.signs box17503_6_gram962_run0 0 0 8 10 (-57309910024797) true = box17503_6_gram962_right := by decide +kernel

private def box17503_6_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram962_left.bind (run row17503Orientation.signs 7 0x93a854a1a94153a891a851a884a1))).map Grid.toRows)
private def box17503_6_gram963_run0 : Option (Grid 11) := box17503_6_gram963_run0Rows.map Grid.ofRows
private theorem box17503_6_gram963_run0_eq : (box17503_6_gram962_left.bind (run row17503Orientation.signs 7 0x93a854a1a94153a891a851a884a1)) = box17503_6_gram963_run0 := by decide +kernel

private theorem box17503_6_gram963_run : box17503_6_gram962_left.bind (run row17503Orientation.signs 7 0x93a854a1a94153a891a851a884a1) = box17503_6_gram963_run0 :=
  box17503_6_gram963_run0_eq

private def box17503_6_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram963_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram963_left : Option (Grid 11) := box17503_6_gram963_leftRows.map Grid.ofRows
private theorem box17503_6_gram963_left_eq : splitChild? row17503Orientation.signs box17503_6_gram963_run0 0 0 1 8 (184904952186484) false = box17503_6_gram963_left := by decide +kernel

private def box17503_6_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram963_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram963_right : Option (Grid 11) := box17503_6_gram963_rightRows.map Grid.ofRows
private theorem box17503_6_gram963_right_eq : splitChild? row17503Orientation.signs box17503_6_gram963_run0 0 0 1 8 (184904952186484) true = box17503_6_gram963_right := by decide +kernel

private def box17503_6_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram963_left.bind (run row17503Orientation.signs 8 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a2858295928595a893a891a4a94382a093a891a8a985a9434381a25195a893a851a850a8954384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_6_gram964_run0 : Option (Grid 11) := box17503_6_gram964_run0Rows.map Grid.ofRows
private theorem box17503_6_gram964_run0_eq : (box17503_6_gram963_left.bind (run row17503Orientation.signs 8 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a2858295928595a893a891a4a94382a093a891a8a985a9434381a25195a893a851a850a8954384a150a1a3814381a0818031)) = box17503_6_gram964_run0 := by decide +kernel

private def box17503_6_gram964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram964_run0.bind (run row17503Orientation.signs 8 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a2858295928595a893a891a4a94382a093a891a8a985a9434381a25195a893a851a8))).map Grid.toRows)
private def box17503_6_gram964_run8 : Option (Grid 11) := box17503_6_gram964_run8Rows.map Grid.ofRows
private theorem box17503_6_gram964_run8_eq : (box17503_6_gram964_run0.bind (run row17503Orientation.signs 8 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a2858295928595a893a891a4a94382a093a891a8a985a9434381a25195a893a851a8)) = box17503_6_gram964_run8 := by decide +kernel

private def box17503_6_gram964_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram964_run8.bind (run row17503Orientation.signs 8 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a2858295928595a893a891a4a94382a093a8))).map Grid.toRows)
private def box17503_6_gram964_run16 : Option (Grid 11) := box17503_6_gram964_run16Rows.map Grid.ofRows
private theorem box17503_6_gram964_run16_eq : (box17503_6_gram964_run8.bind (run row17503Orientation.signs 8 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a2858295928595a893a891a4a94382a093a8)) = box17503_6_gram964_run16 := by decide +kernel

private def box17503_6_gram964_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram964_run16.bind (run row17503Orientation.signs 8 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a285))).map Grid.toRows)
private def box17503_6_gram964_run24 : Option (Grid 11) := box17503_6_gram964_run24Rows.map Grid.ofRows
private theorem box17503_6_gram964_run24_eq : (box17503_6_gram964_run16.bind (run row17503Orientation.signs 8 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a285)) = box17503_6_gram964_run24 := by decide +kernel

private def box17503_6_gram964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram964_run24.bind (run row17503Orientation.signs 8 0x9310905292a1a251903121a095a893a85198a098))).map Grid.toRows)
private def box17503_6_gram964_run32 : Option (Grid 11) := box17503_6_gram964_run32Rows.map Grid.ofRows
private theorem box17503_6_gram964_run32_eq : (box17503_6_gram964_run24.bind (run row17503Orientation.signs 8 0x9310905292a1a251903121a095a893a85198a098)) = box17503_6_gram964_run32 := by decide +kernel

private def box17503_6_gram964_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram964_run32.bind (run row17503Orientation.signs 2 0x93109052))).map Grid.toRows)
private def box17503_6_gram964_run40 : Option (Grid 11) := box17503_6_gram964_run40Rows.map Grid.ofRows
private theorem box17503_6_gram964_run40_eq : (box17503_6_gram964_run32.bind (run row17503Orientation.signs 2 0x93109052)) = box17503_6_gram964_run40 := by decide +kernel

private theorem box17503_6_gram964_run : box17503_6_gram963_left.bind (run row17503Orientation.signs 42 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a2858295928595a893a891a4a94382a093a891a8a985a9434381a25195a893a851a850a8954384a150a1a3814381a0818031) = box17503_6_gram964_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a2858295928595a893a891a4a94382a093a891a8a985a9434381a25195a893a851a850a8954384a150a1a3814381a0818031 box17503_6_gram964_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a2858295928595a893a891a4a94382a093a891a8a985a9434381a25195a893a851a8 box17503_6_gram964_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a2858295928595a893a891a4a94382a093a8 box17503_6_gram964_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a285 box17503_6_gram964_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9310905292a1a251903121a095a893a85198a098 box17503_6_gram964_run32_eq (box17503_6_gram964_run40_eq)))))

def box17503_6_gram964 : Tree 11 := .close 42 0x9310905292a1a251903121a095a893a85198a098a9419180913090529285903182a0a2858295928595a893a891a4a94382a093a891a8a985a9434381a25195a893a851a850a8954384a150a1a3814381a0818031
private theorem box17503_6_gram964_checked : box17503_6_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram963_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram964_run (by decide +kernel)

private def box17503_6_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram963_right.bind (run row17503Orientation.signs 8 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a88295905292a1a9419031321095a893a882a591a4a251a941215091a851a850a8a985954350a1a3814381a08184318031))).map Grid.toRows)
private def box17503_6_gram965_run0 : Option (Grid 11) := box17503_6_gram965_run0Rows.map Grid.ofRows
private theorem box17503_6_gram965_run0_eq : (box17503_6_gram963_right.bind (run row17503Orientation.signs 8 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a88295905292a1a9419031321095a893a882a591a4a251a941215091a851a850a8a985954350a1a3814381a08184318031)) = box17503_6_gram965_run0 := by decide +kernel

private def box17503_6_gram965_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram965_run0.bind (run row17503Orientation.signs 8 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a88295905292a1a9419031321095a893a882a591a4a251a941215091a851a850a8))).map Grid.toRows)
private def box17503_6_gram965_run8 : Option (Grid 11) := box17503_6_gram965_run8Rows.map Grid.ofRows
private theorem box17503_6_gram965_run8_eq : (box17503_6_gram965_run0.bind (run row17503Orientation.signs 8 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a88295905292a1a9419031321095a893a882a591a4a251a941215091a851a850a8)) = box17503_6_gram965_run8 := by decide +kernel

private def box17503_6_gram965_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram965_run8.bind (run row17503Orientation.signs 8 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a88295905292a1a9419031321095a893a8))).map Grid.toRows)
private def box17503_6_gram965_run16 : Option (Grid 11) := box17503_6_gram965_run16Rows.map Grid.ofRows
private theorem box17503_6_gram965_run16_eq : (box17503_6_gram965_run8.bind (run row17503Orientation.signs 8 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a88295905292a1a9419031321095a893a8)) = box17503_6_gram965_run16 := by decide +kernel

private def box17503_6_gram965_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram965_run16.bind (run row17503Orientation.signs 8 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a8))).map Grid.toRows)
private def box17503_6_gram965_run24 : Option (Grid 11) := box17503_6_gram965_run24Rows.map Grid.ofRows
private theorem box17503_6_gram965_run24_eq : (box17503_6_gram965_run16.bind (run row17503Orientation.signs 8 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a8)) = box17503_6_gram965_run24 := by decide +kernel

private def box17503_6_gram965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram965_run24.bind (run row17503Orientation.signs 8 0x9321329092302130321021a993a832a882a58295a285905292a1))).map Grid.toRows)
private def box17503_6_gram965_run32 : Option (Grid 11) := box17503_6_gram965_run32Rows.map Grid.ofRows
private theorem box17503_6_gram965_run32_eq : (box17503_6_gram965_run24.bind (run row17503Orientation.signs 8 0x9321329092302130321021a993a832a882a58295a285905292a1)) = box17503_6_gram965_run32 := by decide +kernel

private def box17503_6_gram965_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram965_run32.bind (run row17503Orientation.signs 5 0x93213290923021303210))).map Grid.toRows)
private def box17503_6_gram965_run40 : Option (Grid 11) := box17503_6_gram965_run40Rows.map Grid.ofRows
private theorem box17503_6_gram965_run40_eq : (box17503_6_gram965_run32.bind (run row17503Orientation.signs 5 0x93213290923021303210)) = box17503_6_gram965_run40 := by decide +kernel

private theorem box17503_6_gram965_run : box17503_6_gram963_right.bind (run row17503Orientation.signs 45 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a88295905292a1a9419031321095a893a882a591a4a251a941215091a851a850a8a985954350a1a3814381a08184318031) = box17503_6_gram965_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a88295905292a1a9419031321095a893a882a591a4a251a941215091a851a850a8a985954350a1a3814381a08184318031 box17503_6_gram965_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a88295905292a1a9419031321095a893a882a591a4a251a941215091a851a850a8 box17503_6_gram965_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a88295905292a1a9419031321095a893a8 box17503_6_gram965_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a8 box17503_6_gram965_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x9321329092302130321021a993a832a882a58295a285905292a1 box17503_6_gram965_run32_eq (box17503_6_gram965_run40_eq)))))

def box17503_6_gram965 : Tree 11 := .close 45 0x9321329092302130321021a993a832a882a58295a285905292a1a251a94190319180213095a893a832a88295905292a1a9419031321095a893a882a591a4a251a941215091a851a850a8a985954350a1a3814381a08184318031
private theorem box17503_6_gram965_checked : box17503_6_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram963_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram965_run (by decide +kernel)

def box17503_6_gram963 : Tree 11 := .split 7 0x93a854a1a94153a891a851a884a1 1 8 (184904952186484) box17503_6_gram964 box17503_6_gram965
private theorem box17503_6_gram963_checked : box17503_6_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram962_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram963_run box17503_6_gram963_left_eq box17503_6_gram963_right_eq box17503_6_gram964_checked box17503_6_gram965_checked

private def box17503_6_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram962_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_6_gram966_run0 : Option (Grid 11) := box17503_6_gram966_run0Rows.map Grid.ofRows
private theorem box17503_6_gram966_run0_eq : (box17503_6_gram962_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_6_gram966_run0 := by decide +kernel

private theorem box17503_6_gram966_run : box17503_6_gram962_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_6_gram966_run0 :=
  box17503_6_gram966_run0_eq

private def box17503_6_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram966_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram966_left : Option (Grid 11) := box17503_6_gram966_leftRows.map Grid.ofRows
private theorem box17503_6_gram966_left_eq : splitChild? row17503Orientation.signs box17503_6_gram966_run0 0 0 1 8 (184904952186484) false = box17503_6_gram966_left := by decide +kernel

private def box17503_6_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram966_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram966_right : Option (Grid 11) := box17503_6_gram966_rightRows.map Grid.ofRows
private theorem box17503_6_gram966_right_eq : splitChild? row17503Orientation.signs box17503_6_gram966_run0 0 0 1 8 (184904952186484) true = box17503_6_gram966_right := by decide +kernel

private def box17503_6_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram966_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a095a8a2859285a94382a095a893a8a943954354a14381a251215093a853a851a850a884a140a1a381a081a94190318031))).map Grid.toRows)
private def box17503_6_gram967_run0 : Option (Grid 11) := box17503_6_gram967_run0Rows.map Grid.ofRows
private theorem box17503_6_gram967_run0_eq : (box17503_6_gram966_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a095a8a2859285a94382a095a893a8a943954354a14381a251215093a853a851a850a884a140a1a381a081a94190318031)) = box17503_6_gram967_run0 := by decide +kernel

private def box17503_6_gram967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram967_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a095a8a2859285a94382a095a893a8a943954354a14381a251215093a853a851a8))).map Grid.toRows)
private def box17503_6_gram967_run8 : Option (Grid 11) := box17503_6_gram967_run8Rows.map Grid.ofRows
private theorem box17503_6_gram967_run8_eq : (box17503_6_gram967_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a095a8a2859285a94382a095a893a8a943954354a14381a251215093a853a851a8)) = box17503_6_gram967_run8 := by decide +kernel

private def box17503_6_gram967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram967_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a095a8a2859285a94382a095a893a8a943))).map Grid.toRows)
private def box17503_6_gram967_run16 : Option (Grid 11) := box17503_6_gram967_run16Rows.map Grid.ofRows
private theorem box17503_6_gram967_run16_eq : (box17503_6_gram967_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a095a8a2859285a94382a095a893a8a943)) = box17503_6_gram967_run16 := by decide +kernel

private def box17503_6_gram967_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram967_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a0))).map Grid.toRows)
private def box17503_6_gram967_run24 : Option (Grid 11) := box17503_6_gram967_run24Rows.map Grid.ofRows
private theorem box17503_6_gram967_run24_eq : (box17503_6_gram967_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a0)) = box17503_6_gram967_run24 := by decide +kernel

private def box17503_6_gram967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram967_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a2859285))).map Grid.toRows)
private def box17503_6_gram967_run32 : Option (Grid 11) := box17503_6_gram967_run32Rows.map Grid.ofRows
private theorem box17503_6_gram967_run32_eq : (box17503_6_gram967_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a2859285)) = box17503_6_gram967_run32 := by decide +kernel

private theorem box17503_6_gram967_run : box17503_6_gram966_left.bind (run row17503Orientation.signs 40 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a095a8a2859285a94382a095a893a8a943954354a14381a251215093a853a851a850a884a140a1a381a081a94190318031) = box17503_6_gram967_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a095a8a2859285a94382a095a893a8a943954354a14381a251215093a853a851a850a884a140a1a381a081a94190318031 box17503_6_gram967_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a095a8a2859285a94382a095a893a8a943954354a14381a251215093a853a851a8 box17503_6_gram967_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a095a8a2859285a94382a095a893a8a943 box17503_6_gram967_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a0 box17503_6_gram967_run24_eq (box17503_6_gram967_run32_eq))))

def box17503_6_gram967 : Tree 11 := .close 40 0x312032a921a993a8a2988295a2859285a9849184a943438184909043905282a095a8a2859285a94382a095a893a8a943954354a14381a251215093a853a851a850a884a140a1a381a081a94190318031
private theorem box17503_6_gram967_checked : box17503_6_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram966_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram967_run (by decide +kernel)

private def box17503_6_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram966_right.bind (run row17503Orientation.signs 8 0x92a8a285a251215095a850988295a9439052903195a893a892a882959285a94395a893a882a5a943954354a14381a25193a853a851a850a884a150a1a381a081a9418031))).map Grid.toRows)
private def box17503_6_gram968_run0 : Option (Grid 11) := box17503_6_gram968_run0Rows.map Grid.ofRows
private theorem box17503_6_gram968_run0_eq : (box17503_6_gram966_right.bind (run row17503Orientation.signs 8 0x92a8a285a251215095a850988295a9439052903195a893a892a882959285a94395a893a882a5a943954354a14381a25193a853a851a850a884a150a1a381a081a9418031)) = box17503_6_gram968_run0 := by decide +kernel

private def box17503_6_gram968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram968_run0.bind (run row17503Orientation.signs 8 0x92a8a285a251215095a850988295a9439052903195a893a892a882959285a94395a893a882a5a943954354a14381a25193a853a8))).map Grid.toRows)
private def box17503_6_gram968_run8 : Option (Grid 11) := box17503_6_gram968_run8Rows.map Grid.ofRows
private theorem box17503_6_gram968_run8_eq : (box17503_6_gram968_run0.bind (run row17503Orientation.signs 8 0x92a8a285a251215095a850988295a9439052903195a893a892a882959285a94395a893a882a5a943954354a14381a25193a853a8)) = box17503_6_gram968_run8 := by decide +kernel

private def box17503_6_gram968_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram968_run8.bind (run row17503Orientation.signs 8 0x92a8a285a251215095a850988295a9439052903195a893a892a882959285a94395a893a8))).map Grid.toRows)
private def box17503_6_gram968_run16 : Option (Grid 11) := box17503_6_gram968_run16Rows.map Grid.ofRows
private theorem box17503_6_gram968_run16_eq : (box17503_6_gram968_run8.bind (run row17503Orientation.signs 8 0x92a8a285a251215095a850988295a9439052903195a893a892a882959285a94395a893a8)) = box17503_6_gram968_run16 := by decide +kernel

private def box17503_6_gram968_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram968_run16.bind (run row17503Orientation.signs 8 0x92a8a285a251215095a850988295a94390529031))).map Grid.toRows)
private def box17503_6_gram968_run24 : Option (Grid 11) := box17503_6_gram968_run24Rows.map Grid.ofRows
private theorem box17503_6_gram968_run24_eq : (box17503_6_gram968_run16.bind (run row17503Orientation.signs 8 0x92a8a285a251215095a850988295a94390529031)) = box17503_6_gram968_run24 := by decide +kernel

private def box17503_6_gram968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram968_run24.bind (run row17503Orientation.signs 2 0x92a8a285))).map Grid.toRows)
private def box17503_6_gram968_run32 : Option (Grid 11) := box17503_6_gram968_run32Rows.map Grid.ofRows
private theorem box17503_6_gram968_run32_eq : (box17503_6_gram968_run24.bind (run row17503Orientation.signs 2 0x92a8a285)) = box17503_6_gram968_run32 := by decide +kernel

private theorem box17503_6_gram968_run : box17503_6_gram966_right.bind (run row17503Orientation.signs 34 0x92a8a285a251215095a850988295a9439052903195a893a892a882959285a94395a893a882a5a943954354a14381a25193a853a851a850a884a150a1a381a081a9418031) = box17503_6_gram968_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x92a8a285a251215095a850988295a9439052903195a893a892a882959285a94395a893a882a5a943954354a14381a25193a853a851a850a884a150a1a381a081a9418031 box17503_6_gram968_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x92a8a285a251215095a850988295a9439052903195a893a892a882959285a94395a893a882a5a943954354a14381a25193a853a8 box17503_6_gram968_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x92a8a285a251215095a850988295a9439052903195a893a892a882959285a94395a893a8 box17503_6_gram968_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x92a8a285a251215095a850988295a94390529031 box17503_6_gram968_run24_eq (box17503_6_gram968_run32_eq))))

private def box17503_6_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram968_run32 0 0 1 10 (139988066014695) false).map Grid.toRows)
private def box17503_6_gram968_left : Option (Grid 11) := box17503_6_gram968_leftRows.map Grid.ofRows
private theorem box17503_6_gram968_left_eq : splitChild? row17503Orientation.signs box17503_6_gram968_run32 0 0 1 10 (139988066014695) false = box17503_6_gram968_left := by decide +kernel

private def box17503_6_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram968_run32 0 0 1 10 (139988066014695) true).map Grid.toRows)
private def box17503_6_gram968_right : Option (Grid 11) := box17503_6_gram968_rightRows.map Grid.ofRows
private theorem box17503_6_gram968_right_eq : splitChild? row17503Orientation.signs box17503_6_gram968_run32 0 0 1 10 (139988066014695) true = box17503_6_gram968_right := by decide +kernel

private def box17503_6_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram968_left.bind (run row17503Orientation.signs 8 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a842988295a9439043905254a192a14381a251a04182a021a08490913095a893a851a84098a943905284a140a1a381a081a251))).map Grid.toRows)
private def box17503_6_gram969_run0 : Option (Grid 11) := box17503_6_gram969_run0Rows.map Grid.ofRows
private theorem box17503_6_gram969_run0_eq : (box17503_6_gram968_left.bind (run row17503Orientation.signs 8 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a842988295a9439043905254a192a14381a251a04182a021a08490913095a893a851a84098a943905284a140a1a381a081a251)) = box17503_6_gram969_run0 := by decide +kernel

private def box17503_6_gram969_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram969_run0.bind (run row17503Orientation.signs 8 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a842988295a9439043905254a192a14381a251a04182a021a08490913095a893a851a8))).map Grid.toRows)
private def box17503_6_gram969_run8 : Option (Grid 11) := box17503_6_gram969_run8Rows.map Grid.ofRows
private theorem box17503_6_gram969_run8_eq : (box17503_6_gram969_run0.bind (run row17503Orientation.signs 8 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a842988295a9439043905254a192a14381a251a04182a021a08490913095a893a851a8)) = box17503_6_gram969_run8 := by decide +kernel

private def box17503_6_gram969_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram969_run8.bind (run row17503Orientation.signs 8 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a842988295a9439043905254a192a14381a251))).map Grid.toRows)
private def box17503_6_gram969_run16 : Option (Grid 11) := box17503_6_gram969_run16Rows.map Grid.ofRows
private theorem box17503_6_gram969_run16_eq : (box17503_6_gram969_run8.bind (run row17503Orientation.signs 8 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a842988295a9439043905254a192a14381a251)) = box17503_6_gram969_run16 := by decide +kernel

private def box17503_6_gram969_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram969_run16.bind (run row17503Orientation.signs 8 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a84298))).map Grid.toRows)
private def box17503_6_gram969_run24 : Option (Grid 11) := box17503_6_gram969_run24Rows.map Grid.ofRows
private theorem box17503_6_gram969_run24_eq : (box17503_6_gram969_run16.bind (run row17503Orientation.signs 8 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a84298)) = box17503_6_gram969_run24 := by decide +kernel

private def box17503_6_gram969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram969_run24.bind (run row17503Orientation.signs 8 0x20544293509292a142a14381502142a021a0))).map Grid.toRows)
private def box17503_6_gram969_run32 : Option (Grid 11) := box17503_6_gram969_run32Rows.map Grid.ofRows
private theorem box17503_6_gram969_run32_eq : (box17503_6_gram969_run24.bind (run row17503Orientation.signs 8 0x20544293509292a142a14381502142a021a0)) = box17503_6_gram969_run32 := by decide +kernel

private def box17503_6_gram969_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram969_run32.bind (run row17503Orientation.signs 1 0x2054))).map Grid.toRows)
private def box17503_6_gram969_run40 : Option (Grid 11) := box17503_6_gram969_run40Rows.map Grid.ofRows
private theorem box17503_6_gram969_run40_eq : (box17503_6_gram969_run32.bind (run row17503Orientation.signs 1 0x2054)) = box17503_6_gram969_run40 := by decide +kernel

private theorem box17503_6_gram969_run : box17503_6_gram968_left.bind (run row17503Orientation.signs 41 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a842988295a9439043905254a192a14381a251a04182a021a08490913095a893a851a84098a943905284a140a1a381a081a251) = box17503_6_gram969_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a842988295a9439043905254a192a14381a251a04182a021a08490913095a893a851a84098a943905284a140a1a381a081a251 box17503_6_gram969_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a842988295a9439043905254a192a14381a251a04182a021a08490913095a893a851a8 box17503_6_gram969_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a842988295a9439043905254a192a14381a251 box17503_6_gram969_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a84298 box17503_6_gram969_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x20544293509292a142a14381502142a021a0 box17503_6_gram969_run32_eq (box17503_6_gram969_run40_eq)))))

def box17503_6_gram969 : Tree 11 := .close 41 0x20544293509292a142a14381502142a021a08490a28091809130321093a850a842988295a9439043905254a192a14381a251a04182a021a08490913095a893a851a84098a943905284a140a1a381a081a251
private theorem box17503_6_gram969_checked : box17503_6_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram968_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram969_run (by decide +kernel)

private def box17503_6_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram968_right.bind (run row17503Orientation.signs 8 0x20544293509254a192a14381a2519031502184909180913021304210321032a840988295905292a1a25142519031215095a893a891a851a8509891a451a4a943905284a140a1a381))).map Grid.toRows)
private def box17503_6_gram970_run0 : Option (Grid 11) := box17503_6_gram970_run0Rows.map Grid.ofRows
private theorem box17503_6_gram970_run0_eq : (box17503_6_gram968_right.bind (run row17503Orientation.signs 8 0x20544293509254a192a14381a2519031502184909180913021304210321032a840988295905292a1a25142519031215095a893a891a851a8509891a451a4a943905284a140a1a381)) = box17503_6_gram970_run0 := by decide +kernel

private def box17503_6_gram970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram970_run0.bind (run row17503Orientation.signs 8 0x20544293509254a192a14381a2519031502184909180913021304210321032a840988295905292a1a25142519031215095a893a891a851a8))).map Grid.toRows)
private def box17503_6_gram970_run8 : Option (Grid 11) := box17503_6_gram970_run8Rows.map Grid.ofRows
private theorem box17503_6_gram970_run8_eq : (box17503_6_gram970_run0.bind (run row17503Orientation.signs 8 0x20544293509254a192a14381a2519031502184909180913021304210321032a840988295905292a1a25142519031215095a893a891a851a8)) = box17503_6_gram970_run8 := by decide +kernel

private def box17503_6_gram970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram970_run8.bind (run row17503Orientation.signs 8 0x20544293509254a192a14381a2519031502184909180913021304210321032a840988295905292a1))).map Grid.toRows)
private def box17503_6_gram970_run16 : Option (Grid 11) := box17503_6_gram970_run16Rows.map Grid.ofRows
private theorem box17503_6_gram970_run16_eq : (box17503_6_gram970_run8.bind (run row17503Orientation.signs 8 0x20544293509254a192a14381a2519031502184909180913021304210321032a840988295905292a1)) = box17503_6_gram970_run16 := by decide +kernel

private def box17503_6_gram970_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram970_run16.bind (run row17503Orientation.signs 8 0x20544293509254a192a14381a25190315021849091809130))).map Grid.toRows)
private def box17503_6_gram970_run24 : Option (Grid 11) := box17503_6_gram970_run24Rows.map Grid.ofRows
private theorem box17503_6_gram970_run24_eq : (box17503_6_gram970_run16.bind (run row17503Orientation.signs 8 0x20544293509254a192a14381a25190315021849091809130)) = box17503_6_gram970_run24 := by decide +kernel

private def box17503_6_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram970_run24.bind (run row17503Orientation.signs 4 0x20544293509254a1))).map Grid.toRows)
private def box17503_6_gram970_run32 : Option (Grid 11) := box17503_6_gram970_run32Rows.map Grid.ofRows
private theorem box17503_6_gram970_run32_eq : (box17503_6_gram970_run24.bind (run row17503Orientation.signs 4 0x20544293509254a1)) = box17503_6_gram970_run32 := by decide +kernel

private theorem box17503_6_gram970_run : box17503_6_gram968_right.bind (run row17503Orientation.signs 36 0x20544293509254a192a14381a2519031502184909180913021304210321032a840988295905292a1a25142519031215095a893a891a851a8509891a451a4a943905284a140a1a381) = box17503_6_gram970_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x20544293509254a192a14381a2519031502184909180913021304210321032a840988295905292a1a25142519031215095a893a891a851a8509891a451a4a943905284a140a1a381 box17503_6_gram970_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x20544293509254a192a14381a2519031502184909180913021304210321032a840988295905292a1a25142519031215095a893a891a851a8 box17503_6_gram970_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x20544293509254a192a14381a2519031502184909180913021304210321032a840988295905292a1 box17503_6_gram970_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x20544293509254a192a14381a25190315021849091809130 box17503_6_gram970_run24_eq (box17503_6_gram970_run32_eq))))

def box17503_6_gram970 : Tree 11 := .close 36 0x20544293509254a192a14381a2519031502184909180913021304210321032a840988295905292a1a25142519031215095a893a891a851a8509891a451a4a943905284a140a1a381
private theorem box17503_6_gram970_checked : box17503_6_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram968_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram970_run (by decide +kernel)

def box17503_6_gram968 : Tree 11 := .split 34 0x92a8a285a251215095a850988295a9439052903195a893a892a882959285a94395a893a882a5a943954354a14381a25193a853a851a850a884a150a1a381a081a9418031 1 10 (139988066014695) box17503_6_gram969 box17503_6_gram970
private theorem box17503_6_gram968_checked : box17503_6_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram966_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram968_run box17503_6_gram968_left_eq box17503_6_gram968_right_eq box17503_6_gram969_checked box17503_6_gram970_checked

def box17503_6_gram966 : Tree 11 := .split 1 0x91a8 1 8 (184904952186484) box17503_6_gram967 box17503_6_gram968
private theorem box17503_6_gram966_checked : box17503_6_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram962_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram966_run box17503_6_gram966_left_eq box17503_6_gram966_right_eq box17503_6_gram967_checked box17503_6_gram968_checked

def box17503_6_gram962 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-57309910024797) box17503_6_gram963 box17503_6_gram966
private theorem box17503_6_gram962_checked : box17503_6_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram950_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram962_run box17503_6_gram962_left_eq box17503_6_gram962_right_eq box17503_6_gram963_checked box17503_6_gram966_checked

def box17503_6_gram950 : Tree 11 := .split 4 0x9183938191838431 1 10 (133628207861626) box17503_6_gram951 box17503_6_gram962
theorem box17503_6_gram950_checked : box17503_6_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram934_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram950_run box17503_6_gram950_left_eq box17503_6_gram950_right_eq box17503_6_gram951_checked box17503_6_gram962_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
