module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram2123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2122_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031))).map Grid.toRows)
private def box17503_15_gram2123_run0 : Option (Grid 11) := box17503_15_gram2123_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2123_run0_eq : (box17503_15_gram2122_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031)) = box17503_15_gram2123_run0 := by decide +kernel

private theorem box17503_15_gram2123_run : box17503_15_gram2122_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031) = box17503_15_gram2123_run0 :=
  box17503_15_gram2123_run0_eq

private def box17503_15_gram2123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2123_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram2123_left : Option (Grid 11) := box17503_15_gram2123_leftRows.map Grid.ofRows
private theorem box17503_15_gram2123_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2123_run0 0 0 1 10 (115145091884018) false = box17503_15_gram2123_left := by decide +kernel

private def box17503_15_gram2123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2123_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram2123_right : Option (Grid 11) := box17503_15_gram2123_rightRows.map Grid.ofRows
private theorem box17503_15_gram2123_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2123_run0 0 0 1 10 (115145091884018) true = box17503_15_gram2123_right := by decide +kernel

private def box17503_15_gram2124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2123_left.bind (run row17503Orientation.signs 7 0x91839381918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram2124_run0 : Option (Grid 11) := box17503_15_gram2124_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2124_run0_eq : (box17503_15_gram2123_left.bind (run row17503Orientation.signs 7 0x91839381918487a384a1a381a081)) = box17503_15_gram2124_run0 := by decide +kernel

private theorem box17503_15_gram2124_run : box17503_15_gram2123_left.bind (run row17503Orientation.signs 7 0x91839381918487a384a1a381a081) = box17503_15_gram2124_run0 :=
  box17503_15_gram2124_run0_eq

private def box17503_15_gram2124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2124_run0 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2124_left : Option (Grid 11) := box17503_15_gram2124_leftRows.map Grid.ofRows
private theorem box17503_15_gram2124_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2124_run0 0 0 8 10 (-16915968338578) false = box17503_15_gram2124_left := by decide +kernel

private def box17503_15_gram2124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2124_run0 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2124_right : Option (Grid 11) := box17503_15_gram2124_rightRows.map Grid.ofRows
private theorem box17503_15_gram2124_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2124_run0 0 0 8 10 (-16915968338578) true = box17503_15_gram2124_right := by decide +kernel

private def box17503_15_gram2125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2124_left.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a59184a25184a0723053a851a8518740a1a371703175a871a8a087a285708387a1))).map Grid.toRows)
private def box17503_15_gram2125_run0 : Option (Grid 11) := box17503_15_gram2125_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2125_run0_eq : (box17503_15_gram2124_left.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a59184a25184a0723053a851a8518740a1a371703175a871a8a087a285708387a1)) = box17503_15_gram2125_run0 := by decide +kernel

private def box17503_15_gram2125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2125_run0.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a59184a25184a0723053a851a8518740a1))).map Grid.toRows)
private def box17503_15_gram2125_run8 : Option (Grid 11) := box17503_15_gram2125_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2125_run8_eq : (box17503_15_gram2125_run0.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a59184a25184a0723053a851a8518740a1)) = box17503_15_gram2125_run8 := by decide +kernel

private def box17503_15_gram2125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2125_run8.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a5))).map Grid.toRows)
private def box17503_15_gram2125_run16 : Option (Grid 11) := box17503_15_gram2125_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2125_run16_eq : (box17503_15_gram2125_run8.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a5)) = box17503_15_gram2125_run16 := by decide +kernel

private theorem box17503_15_gram2125_run : box17503_15_gram2124_left.bind (run row17503Orientation.signs 24 0xa2512130328582a0a2512130328582a59184a25184a0723053a851a8518740a1a371703175a871a8a087a285708387a1) = box17503_15_gram2125_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa2512130328582a0a2512130328582a59184a25184a0723053a851a8518740a1a371703175a871a8a087a285708387a1 box17503_15_gram2125_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa2512130328582a0a2512130328582a59184a25184a0723053a851a8518740a1 box17503_15_gram2125_run8_eq (box17503_15_gram2125_run16_eq))

private def box17503_15_gram2125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2125_run16 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2125_left : Option (Grid 11) := box17503_15_gram2125_leftRows.map Grid.ofRows
private theorem box17503_15_gram2125_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2125_run16 0 0 1 8 (165292165390749) false = box17503_15_gram2125_left := by decide +kernel

private def box17503_15_gram2125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2125_run16 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2125_right : Option (Grid 11) := box17503_15_gram2125_rightRows.map Grid.ofRows
private theorem box17503_15_gram2125_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2125_run16 0 0 1 8 (165292165390749) true = box17503_15_gram2125_right := by decide +kernel

private def box17503_15_gram2126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2125_left.bind (run row17503Orientation.signs 8 0x9276976297818731923121a0327072302130a087927672853285918491837183708387a184a197819381a081803182a0))).map Grid.toRows)
private def box17503_15_gram2126_run0 : Option (Grid 11) := box17503_15_gram2126_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2126_run0_eq : (box17503_15_gram2125_left.bind (run row17503Orientation.signs 8 0x9276976297818731923121a0327072302130a087927672853285918491837183708387a184a197819381a081803182a0)) = box17503_15_gram2126_run0 := by decide +kernel

private def box17503_15_gram2126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2126_run0.bind (run row17503Orientation.signs 8 0x9276976297818731923121a0327072302130a087927672853285918491837183))).map Grid.toRows)
private def box17503_15_gram2126_run8 : Option (Grid 11) := box17503_15_gram2126_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2126_run8_eq : (box17503_15_gram2126_run0.bind (run row17503Orientation.signs 8 0x9276976297818731923121a0327072302130a087927672853285918491837183)) = box17503_15_gram2126_run8 := by decide +kernel

private def box17503_15_gram2126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2126_run8.bind (run row17503Orientation.signs 8 0x9276976297818731923121a032707230))).map Grid.toRows)
private def box17503_15_gram2126_run16 : Option (Grid 11) := box17503_15_gram2126_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2126_run16_eq : (box17503_15_gram2126_run8.bind (run row17503Orientation.signs 8 0x9276976297818731923121a032707230)) = box17503_15_gram2126_run16 := by decide +kernel

private theorem box17503_15_gram2126_run : box17503_15_gram2125_left.bind (run row17503Orientation.signs 24 0x9276976297818731923121a0327072302130a087927672853285918491837183708387a184a197819381a081803182a0) = box17503_15_gram2126_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9276976297818731923121a0327072302130a087927672853285918491837183708387a184a197819381a081803182a0 box17503_15_gram2126_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9276976297818731923121a0327072302130a087927672853285918491837183 box17503_15_gram2126_run8_eq (box17503_15_gram2126_run16_eq))

def box17503_15_gram2126 : Tree 11 := .close 24 0x9276976297818731923121a0327072302130a087927672853285918491837183708387a184a197819381a081803182a0
private theorem box17503_15_gram2126_checked : box17503_15_gram2126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2125_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2126_run (by decide +kernel)

private def box17503_15_gram2127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2125_right.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240213095a8429692769184908432549183a981978193814381425184a054a0723070a850a8a0879184918384a140a19381a0818031))).map Grid.toRows)
private def box17503_15_gram2127_run0 : Option (Grid 11) := box17503_15_gram2127_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2127_run0_eq : (box17503_15_gram2125_right.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240213095a8429692769184908432549183a981978193814381425184a054a0723070a850a8a0879184918384a140a19381a0818031)) = box17503_15_gram2127_run0 := by decide +kernel

private def box17503_15_gram2127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2127_run0.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240213095a8429692769184908432549183a981978193814381425184a054a0723070a850a8))).map Grid.toRows)
private def box17503_15_gram2127_run8 : Option (Grid 11) := box17503_15_gram2127_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2127_run8_eq : (box17503_15_gram2127_run0.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240213095a8429692769184908432549183a981978193814381425184a054a0723070a850a8)) = box17503_15_gram2127_run8 := by decide +kernel

private def box17503_15_gram2127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2127_run8.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240213095a8429692769184908432549183a9819781))).map Grid.toRows)
private def box17503_15_gram2127_run16 : Option (Grid 11) := box17503_15_gram2127_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2127_run16_eq : (box17503_15_gram2127_run8.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240213095a8429692769184908432549183a9819781)) = box17503_15_gram2127_run16 := by decide +kernel

private def box17503_15_gram2127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2127_run16.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240213095a8))).map Grid.toRows)
private def box17503_15_gram2127_run24 : Option (Grid 11) := box17503_15_gram2127_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2127_run24_eq : (box17503_15_gram2127_run16.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240213095a8)) = box17503_15_gram2127_run24 := by decide +kernel

private def box17503_15_gram2127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2127_run24.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_15_gram2127_run32 : Option (Grid 11) := box17503_15_gram2127_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2127_run32_eq : (box17503_15_gram2127_run24.bind (run row17503Orientation.signs 1 0x8410)) = box17503_15_gram2127_run32 := by decide +kernel

private theorem box17503_15_gram2127_run : box17503_15_gram2125_right.bind (run row17503Orientation.signs 33 0x841040989052923121a095803240213095a8429692769184908432549183a981978193814381425184a054a0723070a850a8a0879184918384a140a19381a0818031) = box17503_15_gram2127_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x841040989052923121a095803240213095a8429692769184908432549183a981978193814381425184a054a0723070a850a8a0879184918384a140a19381a0818031 box17503_15_gram2127_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x841040989052923121a095803240213095a8429692769184908432549183a981978193814381425184a054a0723070a850a8 box17503_15_gram2127_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x841040989052923121a095803240213095a8429692769184908432549183a9819781 box17503_15_gram2127_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x841040989052923121a095803240213095a8 box17503_15_gram2127_run24_eq (box17503_15_gram2127_run32_eq))))

def box17503_15_gram2127 : Tree 11 := .close 33 0x841040989052923121a095803240213095a8429692769184908432549183a981978193814381425184a054a0723070a850a8a0879184918384a140a19381a0818031
private theorem box17503_15_gram2127_checked : box17503_15_gram2127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2125_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2127_run (by decide +kernel)

def box17503_15_gram2125 : Tree 11 := .split 24 0xa2512130328582a0a2512130328582a59184a25184a0723053a851a8518740a1a371703175a871a8a087a285708387a1 1 8 (165292165390749) box17503_15_gram2126 box17503_15_gram2127
private theorem box17503_15_gram2125_checked : box17503_15_gram2125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2124_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2125_run box17503_15_gram2125_left_eq box17503_15_gram2125_right_eq box17503_15_gram2126_checked box17503_15_gram2127_checked

private def box17503_15_gram2128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2124_right.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a881a7a387a08772859183718351837083817387a175a19381745121a075a854a853a851a8a285918487a384a140a1a081))).map Grid.toRows)
private def box17503_15_gram2128_run0 : Option (Grid 11) := box17503_15_gram2128_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2128_run0_eq : (box17503_15_gram2124_right.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a881a7a387a08772859183718351837083817387a175a19381745121a075a854a853a851a8a285918487a384a140a1a081)) = box17503_15_gram2128_run0 := by decide +kernel

private def box17503_15_gram2128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2128_run0.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a881a7a387a08772859183718351837083817387a175a19381745121a075a854a8))).map Grid.toRows)
private def box17503_15_gram2128_run8 : Option (Grid 11) := box17503_15_gram2128_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2128_run8_eq : (box17503_15_gram2128_run0.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a881a7a387a08772859183718351837083817387a175a19381745121a075a854a8)) = box17503_15_gram2128_run8 := by decide +kernel

private def box17503_15_gram2128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2128_run8.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a881a7a387a08772859183718351837083))).map Grid.toRows)
private def box17503_15_gram2128_run16 : Option (Grid 11) := box17503_15_gram2128_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2128_run16_eq : (box17503_15_gram2128_run8.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a881a7a387a08772859183718351837083)) = box17503_15_gram2128_run16 := by decide +kernel

private def box17503_15_gram2128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2128_run16.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a8))).map Grid.toRows)
private def box17503_15_gram2128_run24 : Option (Grid 11) := box17503_15_gram2128_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2128_run24_eq : (box17503_15_gram2128_run16.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a8)) = box17503_15_gram2128_run24 := by decide +kernel

private def box17503_15_gram2128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2128_run24.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0))).map Grid.toRows)
private def box17503_15_gram2128_run32 : Option (Grid 11) := box17503_15_gram2128_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2128_run32_eq : (box17503_15_gram2128_run24.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0)) = box17503_15_gram2128_run32 := by decide +kernel

private def box17503_15_gram2128_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2128_run32.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781))).map Grid.toRows)
private def box17503_15_gram2128_run40 : Option (Grid 11) := box17503_15_gram2128_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2128_run40_eq : (box17503_15_gram2128_run32.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781)) = box17503_15_gram2128_run40 := by decide +kernel

private def box17503_15_gram2128_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2128_run40.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a08772969276))).map Grid.toRows)
private def box17503_15_gram2128_run48 : Option (Grid 11) := box17503_15_gram2128_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2128_run48_eq : (box17503_15_gram2128_run40.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a850a8439884a743a72197a08772969276)) = box17503_15_gram2128_run48 := by decide +kernel

private def box17503_15_gram2128_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2128_run48.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a8))).map Grid.toRows)
private def box17503_15_gram2128_run56 : Option (Grid 11) := box17503_15_gram2128_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2128_run56_eq : (box17503_15_gram2128_run48.bind (run row17503Orientation.signs 8 0x934232914251923154a0327072302130321093a8)) = box17503_15_gram2128_run56 := by decide +kernel

private def box17503_15_gram2128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2128_run56.bind (run row17503Orientation.signs 2 0x93423291))).map Grid.toRows)
private def box17503_15_gram2128_run64 : Option (Grid 11) := box17503_15_gram2128_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2128_run64_eq : (box17503_15_gram2128_run56.bind (run row17503Orientation.signs 2 0x93423291)) = box17503_15_gram2128_run64 := by decide +kernel

private theorem box17503_15_gram2128_run : box17503_15_gram2124_right.bind (run row17503Orientation.signs 66 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a881a7a387a08772859183718351837083817387a175a19381745121a075a854a853a851a8a285918487a384a140a1a081) = box17503_15_gram2128_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a881a7a387a08772859183718351837083817387a175a19381745121a075a854a853a851a8a285918487a384a140a1a081 box17503_15_gram2128_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a881a7a387a08772859183718351837083817387a175a19381745121a075a854a8 box17503_15_gram2128_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a881a7a387a08772859183718351837083 box17503_15_gram2128_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a8 box17503_15_gram2128_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0 box17503_15_gram2128_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781 box17503_15_gram2128_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x934232914251923154a0327072302130321093a850a8439884a743a72197a08772969276 box17503_15_gram2128_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x934232914251923154a0327072302130321093a8 box17503_15_gram2128_run56_eq (box17503_15_gram2128_run64_eq))))))))

def box17503_15_gram2128 : Tree 11 := .close 66 0x934232914251923154a0327072302130321093a850a8439884a743a72197a0877296927642769184a974518374a140a1a9819781a081a371725192318031703184a021a0327072302130321075a853a871a851a881a7a387a08772859183718351837083817387a175a19381745121a075a854a853a851a8a285918487a384a140a1a081
private theorem box17503_15_gram2128_checked : box17503_15_gram2128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2124_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2128_run (by decide +kernel)

def box17503_15_gram2124 : Tree 11 := .split 7 0x91839381918487a384a1a381a081 8 10 (-16915968338578) box17503_15_gram2125 box17503_15_gram2128
private theorem box17503_15_gram2124_checked : box17503_15_gram2124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2123_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2124_run box17503_15_gram2124_left_eq box17503_15_gram2124_right_eq box17503_15_gram2125_checked box17503_15_gram2128_checked

private def box17503_15_gram2129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2123_right.bind (run row17503Orientation.signs 3 0x51a4918484a1))).map Grid.toRows)
private def box17503_15_gram2129_run0 : Option (Grid 11) := box17503_15_gram2129_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2129_run0_eq : (box17503_15_gram2123_right.bind (run row17503Orientation.signs 3 0x51a4918484a1)) = box17503_15_gram2129_run0 := by decide +kernel

private theorem box17503_15_gram2129_run : box17503_15_gram2123_right.bind (run row17503Orientation.signs 3 0x51a4918484a1) = box17503_15_gram2129_run0 :=
  box17503_15_gram2129_run0_eq

private def box17503_15_gram2129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2129_run0 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2129_left : Option (Grid 11) := box17503_15_gram2129_leftRows.map Grid.ofRows
private theorem box17503_15_gram2129_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2129_run0 0 0 8 10 (-16915968338578) false = box17503_15_gram2129_left := by decide +kernel

private def box17503_15_gram2129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2129_run0 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2129_right : Option (Grid 11) := box17503_15_gram2129_rightRows.map Grid.ofRows
private theorem box17503_15_gram2129_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2129_run0 0 0 8 10 (-16915968338578) true = box17503_15_gram2129_right := by decide +kernel

private def box17503_15_gram2130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2129_left.bind (run row17503Orientation.signs 6 0xa08787a187a575a151a8a285))).map Grid.toRows)
private def box17503_15_gram2130_run0 : Option (Grid 11) := box17503_15_gram2130_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2130_run0_eq : (box17503_15_gram2129_left.bind (run row17503Orientation.signs 6 0xa08787a187a575a151a8a285)) = box17503_15_gram2130_run0 := by decide +kernel

private theorem box17503_15_gram2130_run : box17503_15_gram2129_left.bind (run row17503Orientation.signs 6 0xa08787a187a575a151a8a285) = box17503_15_gram2130_run0 :=
  box17503_15_gram2130_run0_eq

private def box17503_15_gram2130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2130_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2130_left : Option (Grid 11) := box17503_15_gram2130_leftRows.map Grid.ofRows
private theorem box17503_15_gram2130_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2130_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2130_left := by decide +kernel

private def box17503_15_gram2130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2130_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2130_right : Option (Grid 11) := box17503_15_gram2130_rightRows.map Grid.ofRows
private theorem box17503_15_gram2130_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2130_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2130_right := by decide +kernel

private def box17503_15_gram2131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2130_left.bind (run row17503Orientation.signs 8 0x934242a132914381a2512130321042989276219397819381923182a042a0321092769184918397819381a25184a021a0723071a851a870a8a08791849183708387a184a140a19381a0818031))).map Grid.toRows)
private def box17503_15_gram2131_run0 : Option (Grid 11) := box17503_15_gram2131_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2131_run0_eq : (box17503_15_gram2130_left.bind (run row17503Orientation.signs 8 0x934242a132914381a2512130321042989276219397819381923182a042a0321092769184918397819381a25184a021a0723071a851a870a8a08791849183708387a184a140a19381a0818031)) = box17503_15_gram2131_run0 := by decide +kernel

private def box17503_15_gram2131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2131_run0.bind (run row17503Orientation.signs 8 0x934242a132914381a2512130321042989276219397819381923182a042a0321092769184918397819381a25184a021a0723071a851a870a8a0879184))).map Grid.toRows)
private def box17503_15_gram2131_run8 : Option (Grid 11) := box17503_15_gram2131_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2131_run8_eq : (box17503_15_gram2131_run0.bind (run row17503Orientation.signs 8 0x934242a132914381a2512130321042989276219397819381923182a042a0321092769184918397819381a25184a021a0723071a851a870a8a0879184)) = box17503_15_gram2131_run8 := by decide +kernel

private def box17503_15_gram2131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2131_run8.bind (run row17503Orientation.signs 8 0x934242a132914381a2512130321042989276219397819381923182a042a0321092769184918397819381a251))).map Grid.toRows)
private def box17503_15_gram2131_run16 : Option (Grid 11) := box17503_15_gram2131_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2131_run16_eq : (box17503_15_gram2131_run8.bind (run row17503Orientation.signs 8 0x934242a132914381a2512130321042989276219397819381923182a042a0321092769184918397819381a251)) = box17503_15_gram2131_run16 := by decide +kernel

private def box17503_15_gram2131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2131_run16.bind (run row17503Orientation.signs 8 0x934242a132914381a2512130321042989276219397819381923182a0))).map Grid.toRows)
private def box17503_15_gram2131_run24 : Option (Grid 11) := box17503_15_gram2131_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2131_run24_eq : (box17503_15_gram2131_run16.bind (run row17503Orientation.signs 8 0x934242a132914381a2512130321042989276219397819381923182a0)) = box17503_15_gram2131_run24 := by decide +kernel

private def box17503_15_gram2131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2131_run24.bind (run row17503Orientation.signs 6 0x934242a132914381a2512130))).map Grid.toRows)
private def box17503_15_gram2131_run32 : Option (Grid 11) := box17503_15_gram2131_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2131_run32_eq : (box17503_15_gram2131_run24.bind (run row17503Orientation.signs 6 0x934242a132914381a2512130)) = box17503_15_gram2131_run32 := by decide +kernel

private theorem box17503_15_gram2131_run : box17503_15_gram2130_left.bind (run row17503Orientation.signs 38 0x934242a132914381a2512130321042989276219397819381923182a042a0321092769184918397819381a25184a021a0723071a851a870a8a08791849183708387a184a140a19381a0818031) = box17503_15_gram2131_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x934242a132914381a2512130321042989276219397819381923182a042a0321092769184918397819381a25184a021a0723071a851a870a8a08791849183708387a184a140a19381a0818031 box17503_15_gram2131_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x934242a132914381a2512130321042989276219397819381923182a042a0321092769184918397819381a25184a021a0723071a851a870a8a0879184 box17503_15_gram2131_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x934242a132914381a2512130321042989276219397819381923182a042a0321092769184918397819381a251 box17503_15_gram2131_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x934242a132914381a2512130321042989276219397819381923182a0 box17503_15_gram2131_run24_eq (box17503_15_gram2131_run32_eq))))

def box17503_15_gram2131 : Tree 11 := .close 38 0x934242a132914381a2512130321042989276219397819381923182a042a0321092769184918397819381a25184a021a0723071a851a870a8a08791849183708387a184a140a19381a0818031
private theorem box17503_15_gram2131_checked : box17503_15_gram2131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2130_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2131_run (by decide +kernel)

private def box17503_15_gram2132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2130_right.bind (run row17503Orientation.signs 8 0x93a8325491834251a94193a8a087918354a193814381a94153a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2132_run0 : Option (Grid 11) := box17503_15_gram2132_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2132_run0_eq : (box17503_15_gram2130_right.bind (run row17503Orientation.signs 8 0x93a8325491834251a94193a8a087918354a193814381a94153a851a89184918384a1a3819381a0818031)) = box17503_15_gram2132_run0 := by decide +kernel

private def box17503_15_gram2132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2132_run0.bind (run row17503Orientation.signs 8 0x93a8325491834251a94193a8a087918354a193814381a94153a8))).map Grid.toRows)
private def box17503_15_gram2132_run8 : Option (Grid 11) := box17503_15_gram2132_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2132_run8_eq : (box17503_15_gram2132_run0.bind (run row17503Orientation.signs 8 0x93a8325491834251a94193a8a087918354a193814381a94153a8)) = box17503_15_gram2132_run8 := by decide +kernel

private def box17503_15_gram2132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2132_run8.bind (run row17503Orientation.signs 5 0x93a8325491834251a941))).map Grid.toRows)
private def box17503_15_gram2132_run16 : Option (Grid 11) := box17503_15_gram2132_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2132_run16_eq : (box17503_15_gram2132_run8.bind (run row17503Orientation.signs 5 0x93a8325491834251a941)) = box17503_15_gram2132_run16 := by decide +kernel

private theorem box17503_15_gram2132_run : box17503_15_gram2130_right.bind (run row17503Orientation.signs 21 0x93a8325491834251a94193a8a087918354a193814381a94153a851a89184918384a1a3819381a0818031) = box17503_15_gram2132_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93a8325491834251a94193a8a087918354a193814381a94153a851a89184918384a1a3819381a0818031 box17503_15_gram2132_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93a8325491834251a94193a8a087918354a193814381a94153a8 box17503_15_gram2132_run8_eq (box17503_15_gram2132_run16_eq))

private def box17503_15_gram2132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2132_run16 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram2132_left : Option (Grid 11) := box17503_15_gram2132_leftRows.map Grid.ofRows
private theorem box17503_15_gram2132_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2132_run16 0 0 1 10 (121284412105608) false = box17503_15_gram2132_left := by decide +kernel

private def box17503_15_gram2132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2132_run16 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram2132_right : Option (Grid 11) := box17503_15_gram2132_rightRows.map Grid.ofRows
private theorem box17503_15_gram2132_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2132_run16 0 0 1 10 (121284412105608) true = box17503_15_gram2132_right := by decide +kernel

private def box17503_15_gram2133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2132_left.bind (run row17503Orientation.signs 8 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a98143814251a94184a07230213093a853a871a851a870a8a08791843254918387a184a154a140a1a381a0814251a9412130))).map Grid.toRows)
private def box17503_15_gram2133_run0 : Option (Grid 11) := box17503_15_gram2133_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2133_run0_eq : (box17503_15_gram2132_left.bind (run row17503Orientation.signs 8 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a98143814251a94184a07230213093a853a871a851a870a8a08791843254918387a184a154a140a1a381a0814251a9412130)) = box17503_15_gram2133_run0 := by decide +kernel

private def box17503_15_gram2133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2133_run0.bind (run row17503Orientation.signs 8 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a98143814251a94184a07230213093a853a871a851a870a8a08791843254918387a1))).map Grid.toRows)
private def box17503_15_gram2133_run8 : Option (Grid 11) := box17503_15_gram2133_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2133_run8_eq : (box17503_15_gram2133_run0.bind (run row17503Orientation.signs 8 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a98143814251a94184a07230213093a853a871a851a870a8a08791843254918387a1)) = box17503_15_gram2133_run8 := by decide +kernel

private def box17503_15_gram2133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2133_run8.bind (run row17503Orientation.signs 8 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a98143814251a94184a07230213093a853a8))).map Grid.toRows)
private def box17503_15_gram2133_run16 : Option (Grid 11) := box17503_15_gram2133_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2133_run16_eq : (box17503_15_gram2133_run8.bind (run row17503Orientation.signs 8 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a98143814251a94184a07230213093a853a8)) = box17503_15_gram2133_run16 := by decide +kernel

private def box17503_15_gram2133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2133_run16.bind (run row17503Orientation.signs 8 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a981))).map Grid.toRows)
private def box17503_15_gram2133_run24 : Option (Grid 11) := box17503_15_gram2133_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2133_run24_eq : (box17503_15_gram2133_run16.bind (run row17503Orientation.signs 8 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a981)) = box17503_15_gram2133_run24 := by decide +kernel

private def box17503_15_gram2133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2133_run24.bind (run row17503Orientation.signs 8 0xa8408410409890766072978172969184918340a19781923184a032402130))).map Grid.toRows)
private def box17503_15_gram2133_run32 : Option (Grid 11) := box17503_15_gram2133_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2133_run32_eq : (box17503_15_gram2133_run24.bind (run row17503Orientation.signs 8 0xa8408410409890766072978172969184918340a19781923184a032402130)) = box17503_15_gram2133_run32 := by decide +kernel

private def box17503_15_gram2133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2133_run32.bind (run row17503Orientation.signs 7 0xa840841040989076607297817296))).map Grid.toRows)
private def box17503_15_gram2133_run40 : Option (Grid 11) := box17503_15_gram2133_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2133_run40_eq : (box17503_15_gram2133_run32.bind (run row17503Orientation.signs 7 0xa840841040989076607297817296)) = box17503_15_gram2133_run40 := by decide +kernel

private theorem box17503_15_gram2133_run : box17503_15_gram2132_left.bind (run row17503Orientation.signs 47 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a98143814251a94184a07230213093a853a871a851a870a8a08791843254918387a184a154a140a1a381a0814251a9412130) = box17503_15_gram2133_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a98143814251a94184a07230213093a853a871a851a870a8a08791843254918387a184a154a140a1a381a0814251a9412130 box17503_15_gram2133_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a98143814251a94184a07230213093a853a871a851a870a8a08791843254918387a1 box17503_15_gram2133_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a98143814251a94184a07230213093a853a8 box17503_15_gram2133_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a981 box17503_15_gram2133_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa8408410409890766072978172969184918340a19781923184a032402130 box17503_15_gram2133_run32_eq (box17503_15_gram2133_run40_eq)))))

def box17503_15_gram2133 : Tree 11 := .close 47 0xa8408410409890766072978172969184918340a19781923184a03240213093a8a08791843254918354a140a1a98143814251a94184a07230213093a853a871a851a870a8a08791843254918387a184a154a140a1a381a0814251a9412130
private theorem box17503_15_gram2133_checked : box17503_15_gram2133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2132_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2133_run (by decide +kernel)

private def box17503_15_gram2134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2132_right.bind (run row17503Orientation.signs 8 0x325491834251213093a832544251a9412130325491834251213054a1978193a853a851a89184325484a154a140a1a381a941))).map Grid.toRows)
private def box17503_15_gram2134_run0 : Option (Grid 11) := box17503_15_gram2134_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2134_run0_eq : (box17503_15_gram2132_right.bind (run row17503Orientation.signs 8 0x325491834251213093a832544251a9412130325491834251213054a1978193a853a851a89184325484a154a140a1a381a941)) = box17503_15_gram2134_run0 := by decide +kernel

private def box17503_15_gram2134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2134_run0.bind (run row17503Orientation.signs 8 0x325491834251213093a832544251a9412130325491834251213054a1978193a853a8))).map Grid.toRows)
private def box17503_15_gram2134_run8 : Option (Grid 11) := box17503_15_gram2134_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2134_run8_eq : (box17503_15_gram2134_run0.bind (run row17503Orientation.signs 8 0x325491834251213093a832544251a9412130325491834251213054a1978193a853a8)) = box17503_15_gram2134_run8 := by decide +kernel

private def box17503_15_gram2134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2134_run8.bind (run row17503Orientation.signs 8 0x325491834251213093a832544251a9412130))).map Grid.toRows)
private def box17503_15_gram2134_run16 : Option (Grid 11) := box17503_15_gram2134_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2134_run16_eq : (box17503_15_gram2134_run8.bind (run row17503Orientation.signs 8 0x325491834251213093a832544251a9412130)) = box17503_15_gram2134_run16 := by decide +kernel

private def box17503_15_gram2134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2134_run16.bind (run row17503Orientation.signs 1 0x3254))).map Grid.toRows)
private def box17503_15_gram2134_run24 : Option (Grid 11) := box17503_15_gram2134_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2134_run24_eq : (box17503_15_gram2134_run16.bind (run row17503Orientation.signs 1 0x3254)) = box17503_15_gram2134_run24 := by decide +kernel

private theorem box17503_15_gram2134_run : box17503_15_gram2132_right.bind (run row17503Orientation.signs 25 0x325491834251213093a832544251a9412130325491834251213054a1978193a853a851a89184325484a154a140a1a381a941) = box17503_15_gram2134_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x325491834251213093a832544251a9412130325491834251213054a1978193a853a851a89184325484a154a140a1a381a941 box17503_15_gram2134_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x325491834251213093a832544251a9412130325491834251213054a1978193a853a8 box17503_15_gram2134_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x325491834251213093a832544251a9412130 box17503_15_gram2134_run16_eq (box17503_15_gram2134_run24_eq)))

private def box17503_15_gram2134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2134_run24 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2134_left : Option (Grid 11) := box17503_15_gram2134_leftRows.map Grid.ofRows
private theorem box17503_15_gram2134_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2134_run24 0 0 8 10 (-23055288560168) false = box17503_15_gram2134_left := by decide +kernel

private def box17503_15_gram2134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2134_run24 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2134_right : Option (Grid 11) := box17503_15_gram2134_rightRows.map Grid.ofRows
private theorem box17503_15_gram2134_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2134_run24 0 0 8 10 (-23055288560168) true = box17503_15_gram2134_right := by decide +kernel

private def box17503_15_gram2135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2134_left.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a08772963254918375a154a143814251a9419231213097a893a853a871a851a870a89184325484a1a38143814251a94184a02130))).map Grid.toRows)
private def box17503_15_gram2135_run0 : Option (Grid 11) := box17503_15_gram2135_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2135_run0_eq : (box17503_15_gram2134_left.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a08772963254918375a154a143814251a9419231213097a893a853a871a851a870a89184325484a1a38143814251a94184a02130)) = box17503_15_gram2135_run0 := by decide +kernel

private def box17503_15_gram2135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2135_run0.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a08772963254918375a154a143814251a9419231213097a893a853a871a851a870a89184))).map Grid.toRows)
private def box17503_15_gram2135_run8 : Option (Grid 11) := box17503_15_gram2135_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2135_run8_eq : (box17503_15_gram2135_run0.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a08772963254918375a154a143814251a9419231213097a893a853a871a851a870a89184)) = box17503_15_gram2135_run8 := by decide +kernel

private def box17503_15_gram2135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2135_run8.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a08772963254918375a154a143814251a9419231))).map Grid.toRows)
private def box17503_15_gram2135_run16 : Option (Grid 11) := box17503_15_gram2135_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2135_run16_eq : (box17503_15_gram2135_run8.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a08772963254918375a154a143814251a9419231)) = box17503_15_gram2135_run16 := by decide +kernel

private def box17503_15_gram2135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2135_run16.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a0877296))).map Grid.toRows)
private def box17503_15_gram2135_run24 : Option (Grid 11) := box17503_15_gram2135_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2135_run24_eq : (box17503_15_gram2135_run16.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a0877296)) = box17503_15_gram2135_run24 := by decide +kernel

private def box17503_15_gram2135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2135_run24.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a89276325460727251))).map Grid.toRows)
private def box17503_15_gram2135_run32 : Option (Grid 11) := box17503_15_gram2135_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2135_run32_eq : (box17503_15_gram2135_run24.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a89276325460727251)) = box17503_15_gram2135_run32 := by decide +kernel

private def box17503_15_gram2135_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2135_run32.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a9409540213090a84098927690627251))).map Grid.toRows)
private def box17503_15_gram2135_run40 : Option (Grid 11) := box17503_15_gram2135_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2135_run40_eq : (box17503_15_gram2135_run32.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a9409540213090a84098927690627251)) = box17503_15_gram2135_run40 := by decide +kernel

private def box17503_15_gram2135_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2135_run40.bind (run row17503Orientation.signs 7 0x905290a150a19251a041a9809580))).map Grid.toRows)
private def box17503_15_gram2135_run48 : Option (Grid 11) := box17503_15_gram2135_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2135_run48_eq : (box17503_15_gram2135_run40.bind (run row17503Orientation.signs 7 0x905290a150a19251a041a9809580)) = box17503_15_gram2135_run48 := by decide +kernel

private theorem box17503_15_gram2135_run : box17503_15_gram2134_left.bind (run row17503Orientation.signs 55 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a08772963254918375a154a143814251a9419231213097a893a853a871a851a870a89184325484a1a38143814251a94184a02130) = box17503_15_gram2135_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a08772963254918375a154a143814251a9419231213097a893a853a871a851a870a89184325484a1a38143814251a94184a02130 box17503_15_gram2135_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a08772963254918375a154a143814251a9419231213097a893a853a871a851a870a89184 box17503_15_gram2135_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a08772963254918375a154a143814251a9419231 box17503_15_gram2135_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a0877296 box17503_15_gram2135_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a89276325460727251 box17503_15_gram2135_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x905290a150a19251a041a9809580a9409540213090a84098927690627251 box17503_15_gram2135_run40_eq (box17503_15_gram2135_run48_eq))))))

def box17503_15_gram2135 : Tree 11 := .close 55 0x905290a150a19251a041a9809580a9409540213090a8409892769062725192313240213097a8927632546072725142514051a941213097a850a8a08772963254918375a154a143814251a9419231213097a893a853a871a851a870a89184325484a1a38143814251a94184a02130
private theorem box17503_15_gram2135_checked : box17503_15_gram2135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2134_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2135_run (by decide +kernel)

private def box17503_15_gram2136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2134_right.bind (run row17503Orientation.signs 8 0x4098809490624051923132402130927691843254605454a140a143816571425184a021a0723097a875a853a871a851a870a850a8a087a28587a184a140a1a981a381a0816120))).map Grid.toRows)
private def box17503_15_gram2136_run0 : Option (Grid 11) := box17503_15_gram2136_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2136_run0_eq : (box17503_15_gram2134_right.bind (run row17503Orientation.signs 8 0x4098809490624051923132402130927691843254605454a140a143816571425184a021a0723097a875a853a871a851a870a850a8a087a28587a184a140a1a981a381a0816120)) = box17503_15_gram2136_run0 := by decide +kernel

private def box17503_15_gram2136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2136_run0.bind (run row17503Orientation.signs 8 0x4098809490624051923132402130927691843254605454a140a143816571425184a021a0723097a875a853a871a851a870a850a8a087))).map Grid.toRows)
private def box17503_15_gram2136_run8 : Option (Grid 11) := box17503_15_gram2136_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2136_run8_eq : (box17503_15_gram2136_run0.bind (run row17503Orientation.signs 8 0x4098809490624051923132402130927691843254605454a140a143816571425184a021a0723097a875a853a871a851a870a850a8a087)) = box17503_15_gram2136_run8 := by decide +kernel

private def box17503_15_gram2136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2136_run8.bind (run row17503Orientation.signs 8 0x4098809490624051923132402130927691843254605454a140a143816571425184a021a07230))).map Grid.toRows)
private def box17503_15_gram2136_run16 : Option (Grid 11) := box17503_15_gram2136_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2136_run16_eq : (box17503_15_gram2136_run8.bind (run row17503Orientation.signs 8 0x4098809490624051923132402130927691843254605454a140a143816571425184a021a07230)) = box17503_15_gram2136_run16 := by decide +kernel

private def box17503_15_gram2136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2136_run16.bind (run row17503Orientation.signs 8 0x40988094906240519231324021309276918432546054))).map Grid.toRows)
private def box17503_15_gram2136_run24 : Option (Grid 11) := box17503_15_gram2136_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2136_run24_eq : (box17503_15_gram2136_run16.bind (run row17503Orientation.signs 8 0x40988094906240519231324021309276918432546054)) = box17503_15_gram2136_run24 := by decide +kernel

private def box17503_15_gram2136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2136_run24.bind (run row17503Orientation.signs 3 0x409880949062))).map Grid.toRows)
private def box17503_15_gram2136_run32 : Option (Grid 11) := box17503_15_gram2136_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2136_run32_eq : (box17503_15_gram2136_run24.bind (run row17503Orientation.signs 3 0x409880949062)) = box17503_15_gram2136_run32 := by decide +kernel

private theorem box17503_15_gram2136_run : box17503_15_gram2134_right.bind (run row17503Orientation.signs 35 0x4098809490624051923132402130927691843254605454a140a143816571425184a021a0723097a875a853a871a851a870a850a8a087a28587a184a140a1a981a381a0816120) = box17503_15_gram2136_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x4098809490624051923132402130927691843254605454a140a143816571425184a021a0723097a875a853a871a851a870a850a8a087a28587a184a140a1a981a381a0816120 box17503_15_gram2136_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x4098809490624051923132402130927691843254605454a140a143816571425184a021a0723097a875a853a871a851a870a850a8a087 box17503_15_gram2136_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x4098809490624051923132402130927691843254605454a140a143816571425184a021a07230 box17503_15_gram2136_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094906240519231324021309276918432546054 box17503_15_gram2136_run24_eq (box17503_15_gram2136_run32_eq))))

def box17503_15_gram2136 : Tree 11 := .close 35 0x4098809490624051923132402130927691843254605454a140a143816571425184a021a0723097a875a853a871a851a870a850a8a087a28587a184a140a1a981a381a0816120
private theorem box17503_15_gram2136_checked : box17503_15_gram2136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2134_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2136_run (by decide +kernel)

def box17503_15_gram2134 : Tree 11 := .split 25 0x325491834251213093a832544251a9412130325491834251213054a1978193a853a851a89184325484a154a140a1a381a941 8 10 (-23055288560168) box17503_15_gram2135 box17503_15_gram2136
private theorem box17503_15_gram2134_checked : box17503_15_gram2134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2132_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2134_run box17503_15_gram2134_left_eq box17503_15_gram2134_right_eq box17503_15_gram2135_checked box17503_15_gram2136_checked

def box17503_15_gram2132 : Tree 11 := .split 21 0x93a8325491834251a94193a8a087918354a193814381a94153a851a89184918384a1a3819381a0818031 1 10 (121284412105608) box17503_15_gram2133 box17503_15_gram2134
private theorem box17503_15_gram2132_checked : box17503_15_gram2132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2130_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2132_run box17503_15_gram2132_left_eq box17503_15_gram2132_right_eq box17503_15_gram2133_checked box17503_15_gram2134_checked

def box17503_15_gram2130 : Tree 11 := .split 6 0xa08787a187a575a151a8a285 1 8 (165292165390749) box17503_15_gram2131 box17503_15_gram2132
private theorem box17503_15_gram2130_checked : box17503_15_gram2130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2129_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2130_run box17503_15_gram2130_left_eq box17503_15_gram2130_right_eq box17503_15_gram2131_checked box17503_15_gram2132_checked

private def box17503_15_gram2137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2129_right.bind (run row17503Orientation.signs 8 0x657175a871a870a8a08787a187a575a153a851a8a2856194918484a1a381))).map Grid.toRows)
private def box17503_15_gram2137_run0 : Option (Grid 11) := box17503_15_gram2137_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2137_run0_eq : (box17503_15_gram2129_right.bind (run row17503Orientation.signs 8 0x657175a871a870a8a08787a187a575a153a851a8a2856194918484a1a381)) = box17503_15_gram2137_run0 := by decide +kernel

private def box17503_15_gram2137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2137_run0.bind (run row17503Orientation.signs 7 0x657175a871a870a8a08787a187a5))).map Grid.toRows)
private def box17503_15_gram2137_run8 : Option (Grid 11) := box17503_15_gram2137_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2137_run8_eq : (box17503_15_gram2137_run0.bind (run row17503Orientation.signs 7 0x657175a871a870a8a08787a187a5)) = box17503_15_gram2137_run8 := by decide +kernel

private theorem box17503_15_gram2137_run : box17503_15_gram2129_right.bind (run row17503Orientation.signs 15 0x657175a871a870a8a08787a187a575a153a851a8a2856194918484a1a381) = box17503_15_gram2137_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x657175a871a870a8a08787a187a575a153a851a8a2856194918484a1a381 box17503_15_gram2137_run0_eq (box17503_15_gram2137_run8_eq)

private def box17503_15_gram2137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2137_run8 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2137_left : Option (Grid 11) := box17503_15_gram2137_leftRows.map Grid.ofRows
private theorem box17503_15_gram2137_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2137_run8 0 0 1 8 (165292165390749) false = box17503_15_gram2137_left := by decide +kernel

private def box17503_15_gram2137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2137_run8 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2137_right : Option (Grid 11) := box17503_15_gram2137_rightRows.map Grid.ofRows
private theorem box17503_15_gram2137_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2137_run8 0 0 1 8 (165292165390749) true = box17503_15_gram2137_right := by decide +kernel

private def box17503_15_gram2138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2137_left.bind (run row17503Orientation.signs 8 0x40989076605440a1978184a054a050a8a087708387a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram2138_run0 : Option (Grid 11) := box17503_15_gram2138_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2138_run0_eq : (box17503_15_gram2137_left.bind (run row17503Orientation.signs 8 0x40989076605440a1978184a054a050a8a087708387a140a1a0818031)) = box17503_15_gram2138_run0 := by decide +kernel

private def box17503_15_gram2138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2138_run0.bind (run row17503Orientation.signs 6 0x40989076605440a1978184a0))).map Grid.toRows)
private def box17503_15_gram2138_run8 : Option (Grid 11) := box17503_15_gram2138_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2138_run8_eq : (box17503_15_gram2138_run0.bind (run row17503Orientation.signs 6 0x40989076605440a1978184a0)) = box17503_15_gram2138_run8 := by decide +kernel

private theorem box17503_15_gram2138_run : box17503_15_gram2137_left.bind (run row17503Orientation.signs 14 0x40989076605440a1978184a054a050a8a087708387a140a1a0818031) = box17503_15_gram2138_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x40989076605440a1978184a054a050a8a087708387a140a1a0818031 box17503_15_gram2138_run0_eq (box17503_15_gram2138_run8_eq)

def box17503_15_gram2138 : Tree 11 := .close 14 0x40989076605440a1978184a054a050a8a087708387a140a1a0818031
private theorem box17503_15_gram2138_checked : box17503_15_gram2138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2137_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2138_run (by decide +kernel)

private def box17503_15_gram2139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2137_right.bind (run row17503Orientation.signs 8 0x80949062605192316120321060a892768694619497819381657184a021a064507230213054a870a850a8a08732a561949184918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2139_run0 : Option (Grid 11) := box17503_15_gram2139_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2139_run0_eq : (box17503_15_gram2137_right.bind (run row17503Orientation.signs 8 0x80949062605192316120321060a892768694619497819381657184a021a064507230213054a870a850a8a08732a561949184918384a140a1a3819381a0818031)) = box17503_15_gram2139_run0 := by decide +kernel

private def box17503_15_gram2139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2139_run0.bind (run row17503Orientation.signs 8 0x80949062605192316120321060a892768694619497819381657184a021a064507230213054a870a850a8a08732a56194))).map Grid.toRows)
private def box17503_15_gram2139_run8 : Option (Grid 11) := box17503_15_gram2139_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2139_run8_eq : (box17503_15_gram2139_run0.bind (run row17503Orientation.signs 8 0x80949062605192316120321060a892768694619497819381657184a021a064507230213054a870a850a8a08732a56194)) = box17503_15_gram2139_run8 := by decide +kernel

private def box17503_15_gram2139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2139_run8.bind (run row17503Orientation.signs 8 0x80949062605192316120321060a892768694619497819381657184a021a06450))).map Grid.toRows)
private def box17503_15_gram2139_run16 : Option (Grid 11) := box17503_15_gram2139_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2139_run16_eq : (box17503_15_gram2139_run8.bind (run row17503Orientation.signs 8 0x80949062605192316120321060a892768694619497819381657184a021a06450)) = box17503_15_gram2139_run16 := by decide +kernel

private def box17503_15_gram2139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2139_run16.bind (run row17503Orientation.signs 8 0x80949062605192316120321060a89276))).map Grid.toRows)
private def box17503_15_gram2139_run24 : Option (Grid 11) := box17503_15_gram2139_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2139_run24_eq : (box17503_15_gram2139_run16.bind (run row17503Orientation.signs 8 0x80949062605192316120321060a89276)) = box17503_15_gram2139_run24 := by decide +kernel

private theorem box17503_15_gram2139_run : box17503_15_gram2137_right.bind (run row17503Orientation.signs 32 0x80949062605192316120321060a892768694619497819381657184a021a064507230213054a870a850a8a08732a561949184918384a140a1a3819381a0818031) = box17503_15_gram2139_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x80949062605192316120321060a892768694619497819381657184a021a064507230213054a870a850a8a08732a561949184918384a140a1a3819381a0818031 box17503_15_gram2139_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x80949062605192316120321060a892768694619497819381657184a021a064507230213054a870a850a8a08732a56194 box17503_15_gram2139_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x80949062605192316120321060a892768694619497819381657184a021a06450 box17503_15_gram2139_run16_eq (box17503_15_gram2139_run24_eq)))

def box17503_15_gram2139 : Tree 11 := .close 32 0x80949062605192316120321060a892768694619497819381657184a021a064507230213054a870a850a8a08732a561949184918384a140a1a3819381a0818031
private theorem box17503_15_gram2139_checked : box17503_15_gram2139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2137_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2139_run (by decide +kernel)

def box17503_15_gram2137 : Tree 11 := .split 15 0x657175a871a870a8a08787a187a575a153a851a8a2856194918484a1a381 1 8 (165292165390749) box17503_15_gram2138 box17503_15_gram2139
private theorem box17503_15_gram2137_checked : box17503_15_gram2137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2129_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2137_run box17503_15_gram2137_left_eq box17503_15_gram2137_right_eq box17503_15_gram2138_checked box17503_15_gram2139_checked

def box17503_15_gram2129 : Tree 11 := .split 3 0x51a4918484a1 8 10 (-16915968338578) box17503_15_gram2130 box17503_15_gram2137
private theorem box17503_15_gram2129_checked : box17503_15_gram2129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2123_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2129_run box17503_15_gram2129_left_eq box17503_15_gram2129_right_eq box17503_15_gram2130_checked box17503_15_gram2137_checked

def box17503_15_gram2123 : Tree 11 := .split 4 0x904140a1a0818031 1 10 (115145091884018) box17503_15_gram2124 box17503_15_gram2129
theorem box17503_15_gram2123_checked : box17503_15_gram2123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2122_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2123_run box17503_15_gram2123_left_eq box17503_15_gram2123_right_eq box17503_15_gram2124_checked box17503_15_gram2129_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
