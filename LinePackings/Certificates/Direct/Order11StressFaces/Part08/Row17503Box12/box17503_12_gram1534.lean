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
private def box17503_12_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1533_left.bind (run row17503Orientation.signs 2 0xa94187a1))).map Grid.toRows)
private def box17503_12_gram1534_run0 : Option (Grid 11) := box17503_12_gram1534_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1534_run0_eq : (box17503_12_gram1533_left.bind (run row17503Orientation.signs 2 0xa94187a1)) = box17503_12_gram1534_run0 := by decide +kernel

private theorem box17503_12_gram1534_run : box17503_12_gram1533_left.bind (run row17503Orientation.signs 2 0xa94187a1) = box17503_12_gram1534_run0 :=
  box17503_12_gram1534_run0_eq

private def box17503_12_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1534_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1534_left : Option (Grid 11) := box17503_12_gram1534_leftRows.map Grid.ofRows
private theorem box17503_12_gram1534_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1534_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1534_left := by decide +kernel

private def box17503_12_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1534_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1534_right : Option (Grid 11) := box17503_12_gram1534_rightRows.map Grid.ofRows
private theorem box17503_12_gram1534_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1534_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1534_right := by decide +kernel

private def box17503_12_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1534_left.bind (run row17503Orientation.signs 8 0x954354a1903153a851a8a381938143818031))).map Grid.toRows)
private def box17503_12_gram1535_run0 : Option (Grid 11) := box17503_12_gram1535_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1535_run0_eq : (box17503_12_gram1534_left.bind (run row17503Orientation.signs 8 0x954354a1903153a851a8a381938143818031)) = box17503_12_gram1535_run0 := by decide +kernel

private def box17503_12_gram1535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1535_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_12_gram1535_run8 : Option (Grid 11) := box17503_12_gram1535_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1535_run8_eq : (box17503_12_gram1535_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_12_gram1535_run8 := by decide +kernel

private theorem box17503_12_gram1535_run : box17503_12_gram1534_left.bind (run row17503Orientation.signs 9 0x954354a1903153a851a8a381938143818031) = box17503_12_gram1535_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a1903153a851a8a381938143818031 box17503_12_gram1535_run0_eq (box17503_12_gram1535_run8_eq)

private def box17503_12_gram1535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1535_run8 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1535_left : Option (Grid 11) := box17503_12_gram1535_leftRows.map Grid.ofRows
private theorem box17503_12_gram1535_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1535_run8 0 0 1 10 (131456694272336) false = box17503_12_gram1535_left := by decide +kernel

private def box17503_12_gram1535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1535_run8 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1535_right : Option (Grid 11) := box17503_12_gram1535_rightRows.map Grid.ofRows
private theorem box17503_12_gram1535_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1535_run8 0 0 1 10 (131456694272336) true = box17503_12_gram1535_right := by decide +kernel

private def box17503_12_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1535_left.bind (run row17503Orientation.signs 8 0xa25182a021a093a8a943a25121a0a25121a093a8a94354a14381a25151a884a1a381a081))).map Grid.toRows)
private def box17503_12_gram1536_run0 : Option (Grid 11) := box17503_12_gram1536_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1536_run0_eq : (box17503_12_gram1535_left.bind (run row17503Orientation.signs 8 0xa25182a021a093a8a943a25121a0a25121a093a8a94354a14381a25151a884a1a381a081)) = box17503_12_gram1536_run0 := by decide +kernel

private def box17503_12_gram1536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1536_run0.bind (run row17503Orientation.signs 8 0xa25182a021a093a8a943a25121a0a25121a093a8))).map Grid.toRows)
private def box17503_12_gram1536_run8 : Option (Grid 11) := box17503_12_gram1536_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1536_run8_eq : (box17503_12_gram1536_run0.bind (run row17503Orientation.signs 8 0xa25182a021a093a8a943a25121a0a25121a093a8)) = box17503_12_gram1536_run8 := by decide +kernel

private def box17503_12_gram1536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1536_run8.bind (run row17503Orientation.signs 2 0xa25182a0))).map Grid.toRows)
private def box17503_12_gram1536_run16 : Option (Grid 11) := box17503_12_gram1536_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1536_run16_eq : (box17503_12_gram1536_run8.bind (run row17503Orientation.signs 2 0xa25182a0)) = box17503_12_gram1536_run16 := by decide +kernel

private theorem box17503_12_gram1536_run : box17503_12_gram1535_left.bind (run row17503Orientation.signs 18 0xa25182a021a093a8a943a25121a0a25121a093a8a94354a14381a25151a884a1a381a081) = box17503_12_gram1536_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa25182a021a093a8a943a25121a0a25121a093a8a94354a14381a25151a884a1a381a081 box17503_12_gram1536_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa25182a021a093a8a943a25121a0a25121a093a8 box17503_12_gram1536_run8_eq (box17503_12_gram1536_run16_eq))

private def box17503_12_gram1536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1536_run16 0 0 8 10 (-69320980166925) false).map Grid.toRows)
private def box17503_12_gram1536_left : Option (Grid 11) := box17503_12_gram1536_leftRows.map Grid.ofRows
private theorem box17503_12_gram1536_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1536_run16 0 0 8 10 (-69320980166925) false = box17503_12_gram1536_left := by decide +kernel

private def box17503_12_gram1536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1536_run16 0 0 8 10 (-69320980166925) true).map Grid.toRows)
private def box17503_12_gram1536_right : Option (Grid 11) := box17503_12_gram1536_rightRows.map Grid.ofRows
private theorem box17503_12_gram1536_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1536_run16 0 0 8 10 (-69320980166925) true = box17503_12_gram1536_right := by decide +kernel

private def box17503_12_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1536_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a9415021849091802130321095a832a882a58295a9439043905292a14381a251502121a095a893a891a851a850a8a2859184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1537_run0 : Option (Grid 11) := box17503_12_gram1537_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1537_run0_eq : (box17503_12_gram1536_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a9415021849091802130321095a832a882a58295a9439043905292a14381a251502121a095a893a891a851a850a8a2859184a94384a140a1a381a081)) = box17503_12_gram1537_run0 := by decide +kernel

private def box17503_12_gram1537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1537_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a9415021849091802130321095a832a882a58295a9439043905292a14381a251502121a095a893a891a851a8))).map Grid.toRows)
private def box17503_12_gram1537_run8 : Option (Grid 11) := box17503_12_gram1537_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1537_run8_eq : (box17503_12_gram1537_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a9415021849091802130321095a832a882a58295a9439043905292a14381a251502121a095a893a891a851a8)) = box17503_12_gram1537_run8 := by decide +kernel

private def box17503_12_gram1537_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1537_run8.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a9415021849091802130321095a832a882a58295a9439043905292a1))).map Grid.toRows)
private def box17503_12_gram1537_run16 : Option (Grid 11) := box17503_12_gram1537_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1537_run16_eq : (box17503_12_gram1537_run8.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a9415021849091802130321095a832a882a58295a9439043905292a1)) = box17503_12_gram1537_run16 := by decide +kernel

private def box17503_12_gram1537_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1537_run16.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a94150218490918021303210))).map Grid.toRows)
private def box17503_12_gram1537_run24 : Option (Grid 11) := box17503_12_gram1537_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1537_run24_eq : (box17503_12_gram1537_run16.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a94150218490918021303210)) = box17503_12_gram1537_run24 := by decide +kernel

private def box17503_12_gram1537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1537_run24.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a28591849052))).map Grid.toRows)
private def box17503_12_gram1537_run32 : Option (Grid 11) := box17503_12_gram1537_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1537_run32_eq : (box17503_12_gram1537_run24.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a28591849052)) = box17503_12_gram1537_run32 := by decide +kernel

private def box17503_12_gram1537_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1537_run32.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150218490918021303210))).map Grid.toRows)
private def box17503_12_gram1537_run40 : Option (Grid 11) := box17503_12_gram1537_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1537_run40_eq : (box17503_12_gram1537_run32.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150218490918021303210)) = box17503_12_gram1537_run40 := by decide +kernel

private def box17503_12_gram1537_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1537_run40.bind (run row17503Orientation.signs 4 0x80944093905292a1))).map Grid.toRows)
private def box17503_12_gram1537_run48 : Option (Grid 11) := box17503_12_gram1537_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1537_run48_eq : (box17503_12_gram1537_run40.bind (run row17503Orientation.signs 4 0x80944093905292a1)) = box17503_12_gram1537_run48 := by decide +kernel

private theorem box17503_12_gram1537_run : box17503_12_gram1536_left.bind (run row17503Orientation.signs 52 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a9415021849091802130321095a832a882a58295a9439043905292a14381a251502121a095a893a891a851a850a8a2859184a94384a140a1a381a081) = box17503_12_gram1537_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a9415021849091802130321095a832a882a58295a9439043905292a14381a251502121a095a893a891a851a850a8a2859184a94384a140a1a381a081 box17503_12_gram1537_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a9415021849091802130321095a832a882a58295a9439043905292a14381a251502121a095a893a891a851a8 box17503_12_gram1537_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a9415021849091802130321095a832a882a58295a9439043905292a1 box17503_12_gram1537_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a94150218490918021303210 box17503_12_gram1537_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a28591849052 box17503_12_gram1537_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x80944093905292a14381a251a94150218490918021303210 box17503_12_gram1537_run40_eq (box17503_12_gram1537_run48_eq))))))

def box17503_12_gram1537 : Tree 11 := .close 52 0x80944093905292a14381a251a9415021849091802130321093a832a8509882a58295a2859184905292a1a251a9415021849091802130321095a832a882a58295a9439043905292a14381a251502121a095a893a891a851a850a8a2859184a94384a140a1a381a081
private theorem box17503_12_gram1537_checked : box17503_12_gram1537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1536_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1537_run (by decide +kernel)

private def box17503_12_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1536_right.bind (run row17503Orientation.signs 8 0x8490842082a9a2984298409892768295a285a943905292a14381a25172514251503182a021a097a895a875a893a853a891a851a850a8918487a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1538_run0 : Option (Grid 11) := box17503_12_gram1538_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1538_run0_eq : (box17503_12_gram1536_right.bind (run row17503Orientation.signs 8 0x8490842082a9a2984298409892768295a285a943905292a14381a25172514251503182a021a097a895a875a893a853a891a851a850a8918487a3a94384a140a1a381a081a25121a0)) = box17503_12_gram1538_run0 := by decide +kernel

private def box17503_12_gram1538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1538_run0.bind (run row17503Orientation.signs 8 0x8490842082a9a2984298409892768295a285a943905292a14381a25172514251503182a021a097a895a875a893a853a891a851a850a89184))).map Grid.toRows)
private def box17503_12_gram1538_run8 : Option (Grid 11) := box17503_12_gram1538_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1538_run8_eq : (box17503_12_gram1538_run0.bind (run row17503Orientation.signs 8 0x8490842082a9a2984298409892768295a285a943905292a14381a25172514251503182a021a097a895a875a893a853a891a851a850a89184)) = box17503_12_gram1538_run8 := by decide +kernel

private def box17503_12_gram1538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1538_run8.bind (run row17503Orientation.signs 8 0x8490842082a9a2984298409892768295a285a943905292a14381a25172514251503182a021a097a8))).map Grid.toRows)
private def box17503_12_gram1538_run16 : Option (Grid 11) := box17503_12_gram1538_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1538_run16_eq : (box17503_12_gram1538_run8.bind (run row17503Orientation.signs 8 0x8490842082a9a2984298409892768295a285a943905292a14381a25172514251503182a021a097a8)) = box17503_12_gram1538_run16 := by decide +kernel

private def box17503_12_gram1538_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1538_run16.bind (run row17503Orientation.signs 8 0x8490842082a9a2984298409892768295a285a943905292a1))).map Grid.toRows)
private def box17503_12_gram1538_run24 : Option (Grid 11) := box17503_12_gram1538_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1538_run24_eq : (box17503_12_gram1538_run16.bind (run row17503Orientation.signs 8 0x8490842082a9a2984298409892768295a285a943905292a1)) = box17503_12_gram1538_run24 := by decide +kernel

private def box17503_12_gram1538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1538_run24.bind (run row17503Orientation.signs 4 0x8490842082a9a298))).map Grid.toRows)
private def box17503_12_gram1538_run32 : Option (Grid 11) := box17503_12_gram1538_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1538_run32_eq : (box17503_12_gram1538_run24.bind (run row17503Orientation.signs 4 0x8490842082a9a298)) = box17503_12_gram1538_run32 := by decide +kernel

private theorem box17503_12_gram1538_run : box17503_12_gram1536_right.bind (run row17503Orientation.signs 36 0x8490842082a9a2984298409892768295a285a943905292a14381a25172514251503182a021a097a895a875a893a853a891a851a850a8918487a3a94384a140a1a381a081a25121a0) = box17503_12_gram1538_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8490842082a9a2984298409892768295a285a943905292a14381a25172514251503182a021a097a895a875a893a853a891a851a850a8918487a3a94384a140a1a381a081a25121a0 box17503_12_gram1538_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8490842082a9a2984298409892768295a285a943905292a14381a25172514251503182a021a097a895a875a893a853a891a851a850a89184 box17503_12_gram1538_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8490842082a9a2984298409892768295a285a943905292a14381a25172514251503182a021a097a8 box17503_12_gram1538_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8490842082a9a2984298409892768295a285a943905292a1 box17503_12_gram1538_run24_eq (box17503_12_gram1538_run32_eq))))

def box17503_12_gram1538 : Tree 11 := .close 36 0x8490842082a9a2984298409892768295a285a943905292a14381a25172514251503182a021a097a895a875a893a853a891a851a850a8918487a3a94384a140a1a381a081a25121a0
private theorem box17503_12_gram1538_checked : box17503_12_gram1538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1536_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1538_run (by decide +kernel)

def box17503_12_gram1536 : Tree 11 := .split 18 0xa25182a021a093a8a943a25121a0a25121a093a8a94354a14381a25151a884a1a381a081 8 10 (-69320980166925) box17503_12_gram1537 box17503_12_gram1538
private theorem box17503_12_gram1536_checked : box17503_12_gram1536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1535_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1536_run box17503_12_gram1536_left_eq box17503_12_gram1536_right_eq box17503_12_gram1537_checked box17503_12_gram1538_checked

private def box17503_12_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1535_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285a25121a095a893a88295a94392a1a25121a095a893a8a94393a8a9434381a251215091a851a850a891a484a1a381a081))).map Grid.toRows)
private def box17503_12_gram1539_run0 : Option (Grid 11) := box17503_12_gram1539_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1539_run0_eq : (box17503_12_gram1535_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285a25121a095a893a88295a94392a1a25121a095a893a8a94393a8a9434381a251215091a851a850a891a484a1a381a081)) = box17503_12_gram1539_run0 := by decide +kernel

private def box17503_12_gram1539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1539_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285a25121a095a893a88295a94392a1a25121a095a893a8a94393a8a9434381a251))).map Grid.toRows)
private def box17503_12_gram1539_run8 : Option (Grid 11) := box17503_12_gram1539_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1539_run8_eq : (box17503_12_gram1539_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285a25121a095a893a88295a94392a1a25121a095a893a8a94393a8a9434381a251)) = box17503_12_gram1539_run8 := by decide +kernel

private def box17503_12_gram1539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1539_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285a25121a095a893a88295a94392a1a251))).map Grid.toRows)
private def box17503_12_gram1539_run16 : Option (Grid 11) := box17503_12_gram1539_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1539_run16_eq : (box17503_12_gram1539_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285a25121a095a893a88295a94392a1a251)) = box17503_12_gram1539_run16 := by decide +kernel

private def box17503_12_gram1539_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1539_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285))).map Grid.toRows)
private def box17503_12_gram1539_run24 : Option (Grid 11) := box17503_12_gram1539_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1539_run24_eq : (box17503_12_gram1539_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285)) = box17503_12_gram1539_run24 := by decide +kernel

private def box17503_12_gram1539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1539_run24.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_12_gram1539_run32 : Option (Grid 11) := box17503_12_gram1539_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1539_run32_eq : (box17503_12_gram1539_run24.bind (run row17503Orientation.signs 1 0xa251)) = box17503_12_gram1539_run32 := by decide +kernel

private theorem box17503_12_gram1539_run : box17503_12_gram1535_right.bind (run row17503Orientation.signs 33 0xa25121a0a25121a0a285a25121a08295a285a25121a095a893a88295a94392a1a25121a095a893a8a94393a8a9434381a251215091a851a850a891a484a1a381a081) = box17503_12_gram1539_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa25121a0a25121a0a285a25121a08295a285a25121a095a893a88295a94392a1a25121a095a893a8a94393a8a9434381a251215091a851a850a891a484a1a381a081 box17503_12_gram1539_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa25121a0a25121a0a285a25121a08295a285a25121a095a893a88295a94392a1a25121a095a893a8a94393a8a9434381a251 box17503_12_gram1539_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa25121a0a25121a0a285a25121a08295a285a25121a095a893a88295a94392a1a251 box17503_12_gram1539_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a285a25121a08295a285 box17503_12_gram1539_run24_eq (box17503_12_gram1539_run32_eq))))

private def box17503_12_gram1539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1539_run32 0 0 8 10 (-69320980166925) false).map Grid.toRows)
private def box17503_12_gram1539_left : Option (Grid 11) := box17503_12_gram1539_leftRows.map Grid.ofRows
private theorem box17503_12_gram1539_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1539_run32 0 0 8 10 (-69320980166925) false = box17503_12_gram1539_left := by decide +kernel

private def box17503_12_gram1539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1539_run32 0 0 8 10 (-69320980166925) true).map Grid.toRows)
private def box17503_12_gram1539_right : Option (Grid 11) := box17503_12_gram1539_rightRows.map Grid.ofRows
private theorem box17503_12_gram1539_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1539_run32 0 0 8 10 (-69320980166925) true = box17503_12_gram1539_right := by decide +kernel

private def box17503_12_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1539_left.bind (run row17503Orientation.signs 8 0x4293924342a1a25142512130321032a882a58295a2512130321095a893a832a882a58295a94392a14381a25121a095a851a8a94384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1540_run0 : Option (Grid 11) := box17503_12_gram1540_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1540_run0_eq : (box17503_12_gram1539_left.bind (run row17503Orientation.signs 8 0x4293924342a1a25142512130321032a882a58295a2512130321095a893a832a882a58295a94392a14381a25121a095a851a8a94384a1a381a081)) = box17503_12_gram1540_run0 := by decide +kernel

private def box17503_12_gram1540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1540_run0.bind (run row17503Orientation.signs 8 0x4293924342a1a25142512130321032a882a58295a2512130321095a893a832a882a58295a94392a14381))).map Grid.toRows)
private def box17503_12_gram1540_run8 : Option (Grid 11) := box17503_12_gram1540_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1540_run8_eq : (box17503_12_gram1540_run0.bind (run row17503Orientation.signs 8 0x4293924342a1a25142512130321032a882a58295a2512130321095a893a832a882a58295a94392a14381)) = box17503_12_gram1540_run8 := by decide +kernel

private def box17503_12_gram1540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1540_run8.bind (run row17503Orientation.signs 8 0x4293924342a1a25142512130321032a882a58295a25121303210))).map Grid.toRows)
private def box17503_12_gram1540_run16 : Option (Grid 11) := box17503_12_gram1540_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1540_run16_eq : (box17503_12_gram1540_run8.bind (run row17503Orientation.signs 8 0x4293924342a1a25142512130321032a882a58295a25121303210)) = box17503_12_gram1540_run16 := by decide +kernel

private def box17503_12_gram1540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1540_run16.bind (run row17503Orientation.signs 5 0x4293924342a1a2514251))).map Grid.toRows)
private def box17503_12_gram1540_run24 : Option (Grid 11) := box17503_12_gram1540_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1540_run24_eq : (box17503_12_gram1540_run16.bind (run row17503Orientation.signs 5 0x4293924342a1a2514251)) = box17503_12_gram1540_run24 := by decide +kernel

private theorem box17503_12_gram1540_run : box17503_12_gram1539_left.bind (run row17503Orientation.signs 29 0x4293924342a1a25142512130321032a882a58295a2512130321095a893a832a882a58295a94392a14381a25121a095a851a8a94384a1a381a081) = box17503_12_gram1540_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x4293924342a1a25142512130321032a882a58295a2512130321095a893a832a882a58295a94392a14381a25121a095a851a8a94384a1a381a081 box17503_12_gram1540_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x4293924342a1a25142512130321032a882a58295a2512130321095a893a832a882a58295a94392a14381 box17503_12_gram1540_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x4293924342a1a25142512130321032a882a58295a25121303210 box17503_12_gram1540_run16_eq (box17503_12_gram1540_run24_eq)))

def box17503_12_gram1540 : Tree 11 := .close 29 0x4293924342a1a25142512130321032a882a58295a2512130321095a893a832a882a58295a94392a14381a25121a095a851a8a94384a1a381a081
private theorem box17503_12_gram1540_checked : box17503_12_gram1540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1539_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1540_run (by decide +kernel)

private def box17503_12_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1539_right.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a88295a9439043905254a192a14381a251503182a021a095a893a853a851a850a8a285a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1541_run0 : Option (Grid 11) := box17503_12_gram1541_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1541_run0_eq : (box17503_12_gram1539_right.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a88295a9439043905254a192a14381a251503182a021a095a893a853a851a850a8a285a94384a140a1a381a081a25121a0)) = box17503_12_gram1541_run0 := by decide +kernel

private def box17503_12_gram1541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1541_run0.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a88295a9439043905254a192a14381a251503182a021a095a893a853a851a850a8))).map Grid.toRows)
private def box17503_12_gram1541_run8 : Option (Grid 11) := box17503_12_gram1541_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1541_run8_eq : (box17503_12_gram1541_run0.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a88295a9439043905254a192a14381a251503182a021a095a893a853a851a850a8)) = box17503_12_gram1541_run8 := by decide +kernel

private def box17503_12_gram1541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1541_run8.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a88295a9439043905254a192a14381a251))).map Grid.toRows)
private def box17503_12_gram1541_run16 : Option (Grid 11) := box17503_12_gram1541_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1541_run16_eq : (box17503_12_gram1541_run8.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a88295a9439043905254a192a14381a251)) = box17503_12_gram1541_run16 := by decide +kernel

private def box17503_12_gram1541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1541_run16.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a8))).map Grid.toRows)
private def box17503_12_gram1541_run24 : Option (Grid 11) := box17503_12_gram1541_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1541_run24_eq : (box17503_12_gram1541_run16.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a8)) = box17503_12_gram1541_run24 := by decide +kernel

private def box17503_12_gram1541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1541_run24.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a2514251))).map Grid.toRows)
private def box17503_12_gram1541_run32 : Option (Grid 11) := box17503_12_gram1541_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1541_run32_eq : (box17503_12_gram1541_run24.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a2514251)) = box17503_12_gram1541_run32 := by decide +kernel

private def box17503_12_gram1541_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1541_run32.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a0984098))).map Grid.toRows)
private def box17503_12_gram1541_run40 : Option (Grid 11) := box17503_12_gram1541_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1541_run40_eq : (box17503_12_gram1541_run32.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a0984098)) = box17503_12_gram1541_run40 := by decide +kernel

private def box17503_12_gram1541_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1541_run40.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a94082404230))).map Grid.toRows)
private def box17503_12_gram1541_run48 : Option (Grid 11) := box17503_12_gram1541_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1541_run48_eq : (box17503_12_gram1541_run40.bind (run row17503Orientation.signs 8 0x843242a18490a29082903290a2809280a94082404230)) = box17503_12_gram1541_run48 := by decide +kernel

private def box17503_12_gram1541_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1541_run48.bind (run row17503Orientation.signs 3 0x843242a18490))).map Grid.toRows)
private def box17503_12_gram1541_run56 : Option (Grid 11) := box17503_12_gram1541_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1541_run56_eq : (box17503_12_gram1541_run48.bind (run row17503Orientation.signs 3 0x843242a18490)) = box17503_12_gram1541_run56 := by decide +kernel

private theorem box17503_12_gram1541_run : box17503_12_gram1539_right.bind (run row17503Orientation.signs 59 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a88295a9439043905254a192a14381a251503182a021a095a893a853a851a850a8a285a94384a140a1a381a081a25121a0) = box17503_12_gram1541_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a88295a9439043905254a192a14381a251503182a021a095a893a853a851a850a8a285a94384a140a1a381a081a25121a0 box17503_12_gram1541_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a88295a9439043905254a192a14381a251503182a021a095a893a853a851a850a8 box17503_12_gram1541_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a88295a9439043905254a192a14381a251 box17503_12_gram1541_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a8 box17503_12_gram1541_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a2514251 box17503_12_gram1541_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a0984098 box17503_12_gram1541_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x843242a18490a29082903290a2809280a94082404230 box17503_12_gram1541_run48_eq (box17503_12_gram1541_run56_eq)))))))

def box17503_12_gram1541 : Tree 11 := .close 59 0x843242a18490a29082903290a2809280a940824042302130841043104210321082a9a09840983294a9439043905292a14381a25142515021849091802130321095a893a832a88295a9439043905254a192a14381a251503182a021a095a893a853a851a850a8a285a94384a140a1a381a081a25121a0
private theorem box17503_12_gram1541_checked : box17503_12_gram1541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1539_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1541_run (by decide +kernel)

def box17503_12_gram1539 : Tree 11 := .split 33 0xa25121a0a25121a0a285a25121a08295a285a25121a095a893a88295a94392a1a25121a095a893a8a94393a8a9434381a251215091a851a850a891a484a1a381a081 8 10 (-69320980166925) box17503_12_gram1540 box17503_12_gram1541
private theorem box17503_12_gram1539_checked : box17503_12_gram1539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1535_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1539_run box17503_12_gram1539_left_eq box17503_12_gram1539_right_eq box17503_12_gram1540_checked box17503_12_gram1541_checked

def box17503_12_gram1535 : Tree 11 := .split 9 0x954354a1903153a851a8a381938143818031 1 10 (131456694272336) box17503_12_gram1536 box17503_12_gram1539
private theorem box17503_12_gram1535_checked : box17503_12_gram1535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1534_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1535_run box17503_12_gram1535_left_eq box17503_12_gram1535_right_eq box17503_12_gram1536_checked box17503_12_gram1539_checked

private def box17503_12_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1534_right.bind (run row17503Orientation.signs 8 0x954354a19031503153a891a851a8a381938143818031))).map Grid.toRows)
private def box17503_12_gram1542_run0 : Option (Grid 11) := box17503_12_gram1542_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1542_run0_eq : (box17503_12_gram1534_right.bind (run row17503Orientation.signs 8 0x954354a19031503153a891a851a8a381938143818031)) = box17503_12_gram1542_run0 := by decide +kernel

private def box17503_12_gram1542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1542_run0.bind (run row17503Orientation.signs 3 0x954354a19031))).map Grid.toRows)
private def box17503_12_gram1542_run8 : Option (Grid 11) := box17503_12_gram1542_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1542_run8_eq : (box17503_12_gram1542_run0.bind (run row17503Orientation.signs 3 0x954354a19031)) = box17503_12_gram1542_run8 := by decide +kernel

private theorem box17503_12_gram1542_run : box17503_12_gram1534_right.bind (run row17503Orientation.signs 11 0x954354a19031503153a891a851a8a381938143818031) = box17503_12_gram1542_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a19031503153a891a851a8a381938143818031 box17503_12_gram1542_run0_eq (box17503_12_gram1542_run8_eq)

private def box17503_12_gram1542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1542_run8 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1542_left : Option (Grid 11) := box17503_12_gram1542_leftRows.map Grid.ofRows
private theorem box17503_12_gram1542_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1542_run8 0 0 1 10 (131456694272336) false = box17503_12_gram1542_left := by decide +kernel

private def box17503_12_gram1542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1542_run8 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1542_right : Option (Grid 11) := box17503_12_gram1542_rightRows.map Grid.ofRows
private theorem box17503_12_gram1542_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1542_run8 0 0 1 10 (131456694272336) true = box17503_12_gram1542_right := by decide +kernel

private def box17503_12_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1542_left.bind (run row17503Orientation.signs 6 0x54a1438193a851a884a1a941))).map Grid.toRows)
private def box17503_12_gram1543_run0 : Option (Grid 11) := box17503_12_gram1543_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1543_run0_eq : (box17503_12_gram1542_left.bind (run row17503Orientation.signs 6 0x54a1438193a851a884a1a941)) = box17503_12_gram1543_run0 := by decide +kernel

private theorem box17503_12_gram1543_run : box17503_12_gram1542_left.bind (run row17503Orientation.signs 6 0x54a1438193a851a884a1a941) = box17503_12_gram1543_run0 :=
  box17503_12_gram1543_run0_eq

private def box17503_12_gram1543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1543_run0 0 0 8 10 (-69320980166925) false).map Grid.toRows)
private def box17503_12_gram1543_left : Option (Grid 11) := box17503_12_gram1543_leftRows.map Grid.ofRows
private theorem box17503_12_gram1543_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1543_run0 0 0 8 10 (-69320980166925) false = box17503_12_gram1543_left := by decide +kernel

private def box17503_12_gram1543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1543_run0 0 0 8 10 (-69320980166925) true).map Grid.toRows)
private def box17503_12_gram1543_right : Option (Grid 11) := box17503_12_gram1543_rightRows.map Grid.ofRows
private theorem box17503_12_gram1543_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1543_run0 0 0 8 10 (-69320980166925) true = box17503_12_gram1543_right := by decide +kernel

private def box17503_12_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1543_left.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351a25142512150321095a893a882a58295a94354a192a14351a2515031215095a893a853a891a851a850a8a943a381a081))).map Grid.toRows)
private def box17503_12_gram1544_run0 : Option (Grid 11) := box17503_12_gram1544_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1544_run0_eq : (box17503_12_gram1543_left.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351a25142512150321095a893a882a58295a94354a192a14351a2515031215095a893a853a891a851a850a8a943a381a081)) = box17503_12_gram1544_run0 := by decide +kernel

private def box17503_12_gram1544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1544_run0.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351a25142512150321095a893a882a58295a94354a192a14351a2515031215095a8))).map Grid.toRows)
private def box17503_12_gram1544_run8 : Option (Grid 11) := box17503_12_gram1544_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1544_run8_eq : (box17503_12_gram1544_run0.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351a25142512150321095a893a882a58295a94354a192a14351a2515031215095a8)) = box17503_12_gram1544_run8 := by decide +kernel

private def box17503_12_gram1544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1544_run8.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351a25142512150321095a893a882a58295))).map Grid.toRows)
private def box17503_12_gram1544_run16 : Option (Grid 11) := box17503_12_gram1544_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1544_run16_eq : (box17503_12_gram1544_run8.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351a25142512150321095a893a882a58295)) = box17503_12_gram1544_run16 := by decide +kernel

private def box17503_12_gram1544_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1544_run16.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351))).map Grid.toRows)
private def box17503_12_gram1544_run24 : Option (Grid 11) := box17503_12_gram1544_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1544_run24_eq : (box17503_12_gram1544_run16.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351)) = box17503_12_gram1544_run24 := by decide +kernel

private def box17503_12_gram1544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1544_run24.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a2512130))).map Grid.toRows)
private def box17503_12_gram1544_run32 : Option (Grid 11) := box17503_12_gram1544_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1544_run32_eq : (box17503_12_gram1544_run24.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a2512130)) = box17503_12_gram1544_run32 := by decide +kernel

private def box17503_12_gram1544_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1544_run32.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a882a5))).map Grid.toRows)
private def box17503_12_gram1544_run40 : Option (Grid 11) := box17503_12_gram1544_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1544_run40_eq : (box17503_12_gram1544_run32.bind (run row17503Orientation.signs 8 0x21a4429392a1a2512130321093a832a882a5)) = box17503_12_gram1544_run40 := by decide +kernel

private def box17503_12_gram1544_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1544_run40.bind (run row17503Orientation.signs 1 0x21a4))).map Grid.toRows)
private def box17503_12_gram1544_run48 : Option (Grid 11) := box17503_12_gram1544_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1544_run48_eq : (box17503_12_gram1544_run40.bind (run row17503Orientation.signs 1 0x21a4)) = box17503_12_gram1544_run48 := by decide +kernel

private theorem box17503_12_gram1544_run : box17503_12_gram1543_left.bind (run row17503Orientation.signs 49 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351a25142512150321095a893a882a58295a94354a192a14351a2515031215095a893a853a891a851a850a8a943a381a081) = box17503_12_gram1544_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351a25142512150321095a893a882a58295a94354a192a14351a2515031215095a893a853a891a851a850a8a943a381a081 box17503_12_gram1544_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351a25142512150321095a893a882a58295a94354a192a14351a2515031215095a8 box17503_12_gram1544_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351a25142512150321095a893a882a58295 box17503_12_gram1544_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351 box17503_12_gram1544_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a2512130 box17503_12_gram1544_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x21a4429392a1a2512130321093a832a882a5 box17503_12_gram1544_run40_eq (box17503_12_gram1544_run48_eq))))))

def box17503_12_gram1544 : Tree 11 := .close 49 0x21a4429392a1a2512130321093a832a882a5a2512130321032a88295a285a251213095a892a832a88295a285a94392434351a25142512150321095a893a882a58295a94354a192a14351a2515031215095a893a853a891a851a850a8a943a381a081
private theorem box17503_12_gram1544_checked : box17503_12_gram1544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1543_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1544_run (by decide +kernel)

private def box17503_12_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1543_right.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a892a8a285a9434351a25121a093a88295a94354a192a14351a251a941215095a893a853a891a851a850a840a1a381a081))).map Grid.toRows)
private def box17503_12_gram1545_run0 : Option (Grid 11) := box17503_12_gram1545_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1545_run0_eq : (box17503_12_gram1543_right.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a892a8a285a9434351a25121a093a88295a94354a192a14351a251a941215095a893a853a891a851a850a840a1a381a081)) = box17503_12_gram1545_run0 := by decide +kernel

private def box17503_12_gram1545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1545_run0.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a892a8a285a9434351a25121a093a88295a94354a192a14351a251a941215095a8))).map Grid.toRows)
private def box17503_12_gram1545_run8 : Option (Grid 11) := box17503_12_gram1545_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1545_run8_eq : (box17503_12_gram1545_run0.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a892a8a285a9434351a25121a093a88295a94354a192a14351a251a941215095a8)) = box17503_12_gram1545_run8 := by decide +kernel

private def box17503_12_gram1545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1545_run8.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a892a8a285a9434351a25121a093a88295))).map Grid.toRows)
private def box17503_12_gram1545_run16 : Option (Grid 11) := box17503_12_gram1545_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1545_run16_eq : (box17503_12_gram1545_run8.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a892a8a285a9434351a25121a093a88295)) = box17503_12_gram1545_run16 := by decide +kernel

private def box17503_12_gram1545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1545_run16.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a8))).map Grid.toRows)
private def box17503_12_gram1545_run24 : Option (Grid 11) := box17503_12_gram1545_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1545_run24_eq : (box17503_12_gram1545_run16.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a8)) = box17503_12_gram1545_run24 := by decide +kernel

private def box17503_12_gram1545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1545_run24.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a8))).map Grid.toRows)
private def box17503_12_gram1545_run32 : Option (Grid 11) := box17503_12_gram1545_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1545_run32_eq : (box17503_12_gram1545_run24.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a8)) = box17503_12_gram1545_run32 := by decide +kernel

private def box17503_12_gram1545_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1545_run32.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043))).map Grid.toRows)
private def box17503_12_gram1545_run40 : Option (Grid 11) := box17503_12_gram1545_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1545_run40_eq : (box17503_12_gram1545_run32.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043)) = box17503_12_gram1545_run40 := by decide +kernel

private def box17503_12_gram1545_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1545_run40.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a94191809130))).map Grid.toRows)
private def box17503_12_gram1545_run48 : Option (Grid 11) := box17503_12_gram1545_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1545_run48_eq : (box17503_12_gram1545_run40.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a251a94191809130)) = box17503_12_gram1545_run48 := by decide +kernel

private def box17503_12_gram1545_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1545_run48.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_12_gram1545_run56 : Option (Grid 11) := box17503_12_gram1545_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1545_run56_eq : (box17503_12_gram1545_run48.bind (run row17503Orientation.signs 1 0x3120)) = box17503_12_gram1545_run56 := by decide +kernel

private theorem box17503_12_gram1545_run : box17503_12_gram1543_right.bind (run row17503Orientation.signs 57 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a892a8a285a9434351a25121a093a88295a94354a192a14351a251a941215095a893a853a891a851a850a840a1a381a081) = box17503_12_gram1545_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a892a8a285a9434351a25121a093a88295a94354a192a14351a251a941215095a893a853a891a851a850a840a1a381a081 box17503_12_gram1545_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a892a8a285a9434351a25121a093a88295a94354a192a14351a251a941215095a8 box17503_12_gram1545_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a892a8a285a9434351a25121a093a88295 box17503_12_gram1545_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a8 box17503_12_gram1545_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a8 box17503_12_gram1545_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043 box17503_12_gram1545_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a43254429392a1a251a94191809130 box17503_12_gram1545_run48_eq (box17503_12_gram1545_run56_eq)))))))

def box17503_12_gram1545 : Tree 11 := .close 57 0x312021a43254429392a1a251a941918091302130321032a8429682a58295a2859043905292a1a25150212130321064a995a832a882a58295a943a25121a095a893a892a8a285a9434351a25121a093a88295a94354a192a14351a251a941215095a893a853a891a851a850a840a1a381a081
private theorem box17503_12_gram1545_checked : box17503_12_gram1545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1543_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1545_run (by decide +kernel)

def box17503_12_gram1543 : Tree 11 := .split 6 0x54a1438193a851a884a1a941 8 10 (-69320980166925) box17503_12_gram1544 box17503_12_gram1545
private theorem box17503_12_gram1543_checked : box17503_12_gram1543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1542_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1543_run box17503_12_gram1543_left_eq box17503_12_gram1543_right_eq box17503_12_gram1544_checked box17503_12_gram1545_checked

private def box17503_12_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1542_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592434351425195a893a854a192a1a251a941215053a891a851a850a891a451a4a381a081a031))).map Grid.toRows)
private def box17503_12_gram1546_run0 : Option (Grid 11) := box17503_12_gram1546_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1546_run0_eq : (box17503_12_gram1542_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592434351425195a893a854a192a1a251a941215053a891a851a850a891a451a4a381a081a031)) = box17503_12_gram1546_run0 := by decide +kernel

private def box17503_12_gram1546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1546_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592434351425195a893a854a192a1a251a941215053a8))).map Grid.toRows)
private def box17503_12_gram1546_run8 : Option (Grid 11) := box17503_12_gram1546_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1546_run8_eq : (box17503_12_gram1546_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592434351425195a893a854a192a1a251a941215053a8)) = box17503_12_gram1546_run8 := by decide +kernel

private def box17503_12_gram1546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1546_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a2858295924343514251))).map Grid.toRows)
private def box17503_12_gram1546_run16 : Option (Grid 11) := box17503_12_gram1546_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1546_run16_eq : (box17503_12_gram1546_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a2858295924343514251)) = box17503_12_gram1546_run16 := by decide +kernel

private def box17503_12_gram1546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1546_run16.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_12_gram1546_run24 : Option (Grid 11) := box17503_12_gram1546_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1546_run24_eq : (box17503_12_gram1546_run16.bind (run row17503Orientation.signs 1 0xa251)) = box17503_12_gram1546_run24 := by decide +kernel

private theorem box17503_12_gram1546_run : box17503_12_gram1542_right.bind (run row17503Orientation.signs 25 0xa25121a0a25121a0a285829592434351425195a893a854a192a1a251a941215053a891a851a850a891a451a4a381a081a031) = box17503_12_gram1546_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa25121a0a25121a0a285829592434351425195a893a854a192a1a251a941215053a891a851a850a891a451a4a381a081a031 box17503_12_gram1546_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa25121a0a25121a0a285829592434351425195a893a854a192a1a251a941215053a8 box17503_12_gram1546_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a2858295924343514251 box17503_12_gram1546_run16_eq (box17503_12_gram1546_run24_eq)))

private def box17503_12_gram1546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1546_run24 0 0 8 10 (-69320980166925) false).map Grid.toRows)
private def box17503_12_gram1546_left : Option (Grid 11) := box17503_12_gram1546_leftRows.map Grid.ofRows
private theorem box17503_12_gram1546_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1546_run24 0 0 8 10 (-69320980166925) false = box17503_12_gram1546_left := by decide +kernel

private def box17503_12_gram1546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1546_run24 0 0 8 10 (-69320980166925) true).map Grid.toRows)
private def box17503_12_gram1546_right : Option (Grid 11) := box17503_12_gram1546_rightRows.map Grid.ofRows
private theorem box17503_12_gram1546_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1546_run24 0 0 8 10 (-69320980166925) true = box17503_12_gram1546_right := by decide +kernel

private def box17503_12_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1546_left.bind (run row17503Orientation.signs 8 0x21a442934351a25192512130321093a832a882a58295a94354a192a14351a251213095a893a853a832a851a882a5a943a381a25121a03210))).map Grid.toRows)
private def box17503_12_gram1547_run0 : Option (Grid 11) := box17503_12_gram1547_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1547_run0_eq : (box17503_12_gram1546_left.bind (run row17503Orientation.signs 8 0x21a442934351a25192512130321093a832a882a58295a94354a192a14351a251213095a893a853a832a851a882a5a943a381a25121a03210)) = box17503_12_gram1547_run0 := by decide +kernel

private def box17503_12_gram1547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1547_run0.bind (run row17503Orientation.signs 8 0x21a442934351a25192512130321093a832a882a58295a94354a192a14351a251213095a893a853a8))).map Grid.toRows)
private def box17503_12_gram1547_run8 : Option (Grid 11) := box17503_12_gram1547_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1547_run8_eq : (box17503_12_gram1547_run0.bind (run row17503Orientation.signs 8 0x21a442934351a25192512130321093a832a882a58295a94354a192a14351a251213095a893a853a8)) = box17503_12_gram1547_run8 := by decide +kernel

private def box17503_12_gram1547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1547_run8.bind (run row17503Orientation.signs 8 0x21a442934351a25192512130321093a832a882a58295a943))).map Grid.toRows)
private def box17503_12_gram1547_run16 : Option (Grid 11) := box17503_12_gram1547_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1547_run16_eq : (box17503_12_gram1547_run8.bind (run row17503Orientation.signs 8 0x21a442934351a25192512130321093a832a882a58295a943)) = box17503_12_gram1547_run16 := by decide +kernel

private def box17503_12_gram1547_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1547_run16.bind (run row17503Orientation.signs 4 0x21a442934351a251))).map Grid.toRows)
private def box17503_12_gram1547_run24 : Option (Grid 11) := box17503_12_gram1547_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1547_run24_eq : (box17503_12_gram1547_run16.bind (run row17503Orientation.signs 4 0x21a442934351a251)) = box17503_12_gram1547_run24 := by decide +kernel

private theorem box17503_12_gram1547_run : box17503_12_gram1546_left.bind (run row17503Orientation.signs 28 0x21a442934351a25192512130321093a832a882a58295a94354a192a14351a251213095a893a853a832a851a882a5a943a381a25121a03210) = box17503_12_gram1547_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a442934351a25192512130321093a832a882a58295a94354a192a14351a251213095a893a853a832a851a882a5a943a381a25121a03210 box17503_12_gram1547_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a442934351a25192512130321093a832a882a58295a94354a192a14351a251213095a893a853a8 box17503_12_gram1547_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a442934351a25192512130321093a832a882a58295a943 box17503_12_gram1547_run16_eq (box17503_12_gram1547_run24_eq)))

def box17503_12_gram1547 : Tree 11 := .close 28 0x21a442934351a25192512130321093a832a882a58295a94354a192a14351a251213095a893a853a832a851a882a5a943a381a25121a03210
private theorem box17503_12_gram1547_checked : box17503_12_gram1547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1546_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1547_run (by decide +kernel)

private def box17503_12_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1546_right.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a882a58295a94392434351a251503121a095a893a853a851a8a285a943a381))).map Grid.toRows)
private def box17503_12_gram1548_run0 : Option (Grid 11) := box17503_12_gram1548_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1548_run0_eq : (box17503_12_gram1546_right.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a882a58295a94392434351a251503121a095a893a853a851a8a285a943a381)) = box17503_12_gram1548_run0 := by decide +kernel

private def box17503_12_gram1548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1548_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a882a58295a94392434351a2515031))).map Grid.toRows)
private def box17503_12_gram1548_run8 : Option (Grid 11) := box17503_12_gram1548_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1548_run8_eq : (box17503_12_gram1548_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a882a58295a94392434351a2515031)) = box17503_12_gram1548_run8 := by decide +kernel

private def box17503_12_gram1548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1548_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a8))).map Grid.toRows)
private def box17503_12_gram1548_run16 : Option (Grid 11) := box17503_12_gram1548_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1548_run16_eq : (box17503_12_gram1548_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a8)) = box17503_12_gram1548_run16 := by decide +kernel

private def box17503_12_gram1548_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1548_run16.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285))).map Grid.toRows)
private def box17503_12_gram1548_run24 : Option (Grid 11) := box17503_12_gram1548_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1548_run24_eq : (box17503_12_gram1548_run16.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285)) = box17503_12_gram1548_run24 := by decide +kernel

private def box17503_12_gram1548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1548_run24.bind (run row17503Orientation.signs 3 0xa291a2519251))).map Grid.toRows)
private def box17503_12_gram1548_run32 : Option (Grid 11) := box17503_12_gram1548_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1548_run32_eq : (box17503_12_gram1548_run24.bind (run row17503Orientation.signs 3 0xa291a2519251)) = box17503_12_gram1548_run32 := by decide +kernel

private theorem box17503_12_gram1548_run : box17503_12_gram1546_right.bind (run row17503Orientation.signs 35 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a882a58295a94392434351a251503121a095a893a853a851a8a285a943a381) = box17503_12_gram1548_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a882a58295a94392434351a251503121a095a893a853a851a8a285a943a381 box17503_12_gram1548_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a882a58295a94392434351a2515031 box17503_12_gram1548_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a8 box17503_12_gram1548_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a2519251a94191802130321032a882a58295a285 box17503_12_gram1548_run24_eq (box17503_12_gram1548_run32_eq))))

def box17503_12_gram1548 : Tree 11 := .close 35 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a882a58295a94392434351a251503121a095a893a853a851a8a285a943a381
private theorem box17503_12_gram1548_checked : box17503_12_gram1548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1546_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1548_run (by decide +kernel)

def box17503_12_gram1546 : Tree 11 := .split 25 0xa25121a0a25121a0a285829592434351425195a893a854a192a1a251a941215053a891a851a850a891a451a4a381a081a031 8 10 (-69320980166925) box17503_12_gram1547 box17503_12_gram1548
private theorem box17503_12_gram1546_checked : box17503_12_gram1546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1542_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1546_run box17503_12_gram1546_left_eq box17503_12_gram1546_right_eq box17503_12_gram1547_checked box17503_12_gram1548_checked

def box17503_12_gram1542 : Tree 11 := .split 11 0x954354a19031503153a891a851a8a381938143818031 1 10 (131456694272336) box17503_12_gram1543 box17503_12_gram1546
private theorem box17503_12_gram1542_checked : box17503_12_gram1542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1534_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1542_run box17503_12_gram1542_left_eq box17503_12_gram1542_right_eq box17503_12_gram1543_checked box17503_12_gram1546_checked

def box17503_12_gram1534 : Tree 11 := .split 2 0xa94187a1 1 8 (187740317091245) box17503_12_gram1535 box17503_12_gram1542
theorem box17503_12_gram1534_checked : box17503_12_gram1534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1533_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1534_run box17503_12_gram1534_left_eq box17503_12_gram1534_right_eq box17503_12_gram1535_checked box17503_12_gram1542_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
