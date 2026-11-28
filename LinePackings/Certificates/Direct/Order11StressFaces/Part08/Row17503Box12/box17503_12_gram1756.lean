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
private def box17503_12_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1746_right.bind (run row17503Orientation.signs 6 0x4381a08384a1a38184318031))).map Grid.toRows)
private def box17503_12_gram1756_run0 : Option (Grid 11) := box17503_12_gram1756_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1756_run0_eq : (box17503_12_gram1746_right.bind (run row17503Orientation.signs 6 0x4381a08384a1a38184318031)) = box17503_12_gram1756_run0 := by decide +kernel

private theorem box17503_12_gram1756_run : box17503_12_gram1746_right.bind (run row17503Orientation.signs 6 0x4381a08384a1a38184318031) = box17503_12_gram1756_run0 :=
  box17503_12_gram1756_run0_eq

private def box17503_12_gram1756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1756_run0 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram1756_left : Option (Grid 11) := box17503_12_gram1756_leftRows.map Grid.ofRows
private theorem box17503_12_gram1756_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1756_run0 0 0 8 10 (-13398837472053) false = box17503_12_gram1756_left := by decide +kernel

private def box17503_12_gram1756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1756_run0 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram1756_right : Option (Grid 11) := box17503_12_gram1756_rightRows.map Grid.ofRows
private theorem box17503_12_gram1756_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1756_run0 0 0 8 10 (-13398837472053) true = box17503_12_gram1756_right := by decide +kernel

private def box17503_12_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1756_left.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_12_gram1757_run0 : Option (Grid 11) := box17503_12_gram1757_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1757_run0_eq : (box17503_12_gram1756_left.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_12_gram1757_run0 := by decide +kernel

private theorem box17503_12_gram1757_run : box17503_12_gram1756_left.bind (run row17503Orientation.signs 1 0x51a8) = box17503_12_gram1757_run0 :=
  box17503_12_gram1757_run0_eq

private def box17503_12_gram1757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1757_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1757_left : Option (Grid 11) := box17503_12_gram1757_leftRows.map Grid.ofRows
private theorem box17503_12_gram1757_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1757_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1757_left := by decide +kernel

private def box17503_12_gram1757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1757_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1757_right : Option (Grid 11) := box17503_12_gram1757_rightRows.map Grid.ofRows
private theorem box17503_12_gram1757_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1757_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1757_right := by decide +kernel

private def box17503_12_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1757_left.bind (run row17503Orientation.signs 8 0x91839381a087918387a187a5918475a184a1))).map Grid.toRows)
private def box17503_12_gram1758_run0 : Option (Grid 11) := box17503_12_gram1758_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1758_run0_eq : (box17503_12_gram1757_left.bind (run row17503Orientation.signs 8 0x91839381a087918387a187a5918475a184a1)) = box17503_12_gram1758_run0 := by decide +kernel

private def box17503_12_gram1758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1758_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_12_gram1758_run8 : Option (Grid 11) := box17503_12_gram1758_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1758_run8_eq : (box17503_12_gram1758_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_12_gram1758_run8 := by decide +kernel

private theorem box17503_12_gram1758_run : box17503_12_gram1757_left.bind (run row17503Orientation.signs 9 0x91839381a087918387a187a5918475a184a1) = box17503_12_gram1758_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91839381a087918387a187a5918475a184a1 box17503_12_gram1758_run0_eq (box17503_12_gram1758_run8_eq)

private def box17503_12_gram1758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1758_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1758_left : Option (Grid 11) := box17503_12_gram1758_leftRows.map Grid.ofRows
private theorem box17503_12_gram1758_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1758_run8 0 0 1 8 (187740317091245) false = box17503_12_gram1758_left := by decide +kernel

private def box17503_12_gram1758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1758_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1758_right : Option (Grid 11) := box17503_12_gram1758_rightRows.map Grid.ofRows
private theorem box17503_12_gram1758_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1758_run8 0 0 1 8 (187740317091245) true = box17503_12_gram1758_right := by decide +kernel

private def box17503_12_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1758_left.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a981978193814251a94184a054a0723053a871a851a870a850a8a387a08791849183708387a184a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1759_run0 : Option (Grid 11) := box17503_12_gram1759_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1759_run0_eq : (box17503_12_gram1758_left.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a981978193814251a94184a054a0723053a871a851a870a850a8a387a08791849183708387a184a140a1a38193814381a0818031)) = box17503_12_gram1759_run0 := by decide +kernel

private def box17503_12_gram1759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1759_run0.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a981978193814251a94184a054a0723053a871a851a870a850a8a387a087918491837083))).map Grid.toRows)
private def box17503_12_gram1759_run8 : Option (Grid 11) := box17503_12_gram1759_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1759_run8_eq : (box17503_12_gram1759_run0.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a981978193814251a94184a054a0723053a871a851a870a850a8a387a087918491837083)) = box17503_12_gram1759_run8 := by decide +kernel

private def box17503_12_gram1759_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1759_run8.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a981978193814251a94184a054a0723053a871a8))).map Grid.toRows)
private def box17503_12_gram1759_run16 : Option (Grid 11) := box17503_12_gram1759_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1759_run16_eq : (box17503_12_gram1759_run8.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a981978193814251a94184a054a0723053a871a8)) = box17503_12_gram1759_run16 := by decide +kernel

private def box17503_12_gram1759_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1759_run16.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a9819781))).map Grid.toRows)
private def box17503_12_gram1759_run24 : Option (Grid 11) := box17503_12_gram1759_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1759_run24_eq : (box17503_12_gram1759_run16.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a9819781)) = box17503_12_gram1759_run24 := by decide +kernel

private def box17503_12_gram1759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1759_run24.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296))).map Grid.toRows)
private def box17503_12_gram1759_run32 : Option (Grid 11) := box17503_12_gram1759_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1759_run32_eq : (box17503_12_gram1759_run24.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296)) = box17503_12_gram1759_run32 := by decide +kernel

private def box17503_12_gram1759_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1759_run32.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a25193212130321092769184))).map Grid.toRows)
private def box17503_12_gram1759_run40 : Option (Grid 11) := box17503_12_gram1759_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1759_run40_eq : (box17503_12_gram1759_run32.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a25193212130321092769184)) = box17503_12_gram1759_run40 := by decide +kernel

private def box17503_12_gram1759_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1759_run40.bind (run row17503Orientation.signs 3 0x943242a1a291))).map Grid.toRows)
private def box17503_12_gram1759_run48 : Option (Grid 11) := box17503_12_gram1759_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1759_run48_eq : (box17503_12_gram1759_run40.bind (run row17503Orientation.signs 3 0x943242a1a291)) = box17503_12_gram1759_run48 := by decide +kernel

private theorem box17503_12_gram1759_run : box17503_12_gram1758_left.bind (run row17503Orientation.signs 51 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a981978193814251a94184a054a0723053a871a851a870a850a8a387a08791849183708387a184a140a1a38193814381a0818031) = box17503_12_gram1759_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a981978193814251a94184a054a0723053a871a851a870a850a8a387a08791849183708387a184a140a1a38193814381a0818031 box17503_12_gram1759_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a981978193814251a94184a054a0723053a871a851a870a850a8a387a087918491837083 box17503_12_gram1759_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a981978193814251a94184a054a0723053a871a8 box17503_12_gram1759_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a9819781 box17503_12_gram1759_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296 box17503_12_gram1759_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x943242a1a29132914381a25193212130321092769184 box17503_12_gram1759_run40_eq (box17503_12_gram1759_run48_eq))))))

def box17503_12_gram1759 : Tree 11 := .close 51 0x943242a1a29132914381a2519321213032109276918421939781a94184a03240213093a84296927691843254918354a140a1a981978193814251a94184a054a0723053a871a851a870a850a8a387a08791849183708387a184a140a1a38193814381a0818031
private theorem box17503_12_gram1759_checked : box17503_12_gram1759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1758_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1759_run (by decide +kernel)

private def box17503_12_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1758_right.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a8325491834251a941a38093a8a087918354a19381a941a38053a871a851a870a843989184918384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1760_run0 : Option (Grid 11) := box17503_12_gram1760_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1760_run0_eq : (box17503_12_gram1758_right.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a8325491834251a941a38093a8a087918354a19381a941a38053a871a851a870a843989184918384a1a38193814381a0818031)) = box17503_12_gram1760_run0 := by decide +kernel

private def box17503_12_gram1760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1760_run0.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a8325491834251a941a38093a8a087918354a19381a941a38053a871a851a870a84398))).map Grid.toRows)
private def box17503_12_gram1760_run8 : Option (Grid 11) := box17503_12_gram1760_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1760_run8_eq : (box17503_12_gram1760_run0.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a8325491834251a941a38093a8a087918354a19381a941a38053a871a851a870a84398)) = box17503_12_gram1760_run8 := by decide +kernel

private def box17503_12_gram1760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1760_run8.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a8325491834251a941a38093a8a087918354a1))).map Grid.toRows)
private def box17503_12_gram1760_run16 : Option (Grid 11) := box17503_12_gram1760_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1760_run16_eq : (box17503_12_gram1760_run8.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a8325491834251a941a38093a8a087918354a1)) = box17503_12_gram1760_run16 := by decide +kernel

private def box17503_12_gram1760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1760_run16.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a83254))).map Grid.toRows)
private def box17503_12_gram1760_run24 : Option (Grid 11) := box17503_12_gram1760_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1760_run24_eq : (box17503_12_gram1760_run16.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a83254)) = box17503_12_gram1760_run24 := by decide +kernel

private def box17503_12_gram1760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1760_run24.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a941))).map Grid.toRows)
private def box17503_12_gram1760_run32 : Option (Grid 11) := box17503_12_gram1760_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1760_run32_eq : (box17503_12_gram1760_run24.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a941)) = box17503_12_gram1760_run32 := by decide +kernel

private def box17503_12_gram1760_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1760_run32.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a981))).map Grid.toRows)
private def box17503_12_gram1760_run40 : Option (Grid 11) := box17503_12_gram1760_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1760_run40_eq : (box17503_12_gram1760_run32.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a981)) = box17503_12_gram1760_run40 := by decide +kernel

private def box17503_12_gram1760_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1760_run40.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251))).map Grid.toRows)
private def box17503_12_gram1760_run48 : Option (Grid 11) := box17503_12_gram1760_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1760_run48_eq : (box17503_12_gram1760_run40.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251)) = box17503_12_gram1760_run48 := by decide +kernel

private def box17503_12_gram1760_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1760_run48.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a9819271))).map Grid.toRows)
private def box17503_12_gram1760_run56 : Option (Grid 11) := box17503_12_gram1760_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1760_run56_eq : (box17503_12_gram1760_run48.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a9819271)) = box17503_12_gram1760_run56 := by decide +kernel

private def box17503_12_gram1760_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1760_run56.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a941))).map Grid.toRows)
private def box17503_12_gram1760_run64 : Option (Grid 11) := box17503_12_gram1760_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1760_run64_eq : (box17503_12_gram1760_run56.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a941)) = box17503_12_gram1760_run64 := by decide +kernel

private def box17503_12_gram1760_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1760_run64.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a8729690766072))).map Grid.toRows)
private def box17503_12_gram1760_run72 : Option (Grid 11) := box17503_12_gram1760_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1760_run72_eq : (box17503_12_gram1760_run64.bind (run row17503Orientation.signs 8 0x60a997a890a8a697907691836072a941a98097a893a891a8729690766072)) = box17503_12_gram1760_run72 := by decide +kernel

private def box17503_12_gram1760_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1760_run72.bind (run row17503Orientation.signs 7 0x60a997a890a8a697907691836072))).map Grid.toRows)
private def box17503_12_gram1760_run80 : Option (Grid 11) := box17503_12_gram1760_run80Rows.map Grid.ofRows
private theorem box17503_12_gram1760_run80_eq : (box17503_12_gram1760_run72.bind (run row17503Orientation.signs 7 0x60a997a890a8a697907691836072)) = box17503_12_gram1760_run80 := by decide +kernel

private theorem box17503_12_gram1760_run : box17503_12_gram1758_right.bind (run row17503Orientation.signs 87 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a8325491834251a941a38093a8a087918354a19381a941a38053a871a851a870a843989184918384a1a38193814381a0818031) = box17503_12_gram1760_run80 :=
  run_from_eq row17503Orientation.signs 8 79 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a8325491834251a941a38093a8a087918354a19381a941a38053a871a851a870a843989184918384a1a38193814381a0818031 box17503_12_gram1760_run0_eq (run_from_eq row17503Orientation.signs 8 71 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a8325491834251a941a38093a8a087918354a19381a941a38053a871a851a870a84398 box17503_12_gram1760_run8_eq (run_from_eq row17503Orientation.signs 8 63 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a8325491834251a941a38093a8a087918354a1 box17503_12_gram1760_run16_eq (run_from_eq row17503Orientation.signs 8 55 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a83254 box17503_12_gram1760_run24_eq (run_from_eq row17503Orientation.signs 8 47 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a941 box17503_12_gram1760_run32_eq (run_from_eq row17503Orientation.signs 8 39 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a981 box17503_12_gram1760_run40_eq (run_from_eq row17503Orientation.signs 8 31 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251 box17503_12_gram1760_run48_eq (run_from_eq row17503Orientation.signs 8 23 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a9819271 box17503_12_gram1760_run56_eq (run_from_eq row17503Orientation.signs 8 15 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a941 box17503_12_gram1760_run64_eq (run_from_eq row17503Orientation.signs 8 7 0x60a997a890a8a697907691836072a941a98097a893a891a8729690766072 box17503_12_gram1760_run72_eq (box17503_12_gram1760_run80_eq))))))))))

private def box17503_12_gram1760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1760_run80 0 0 8 10 (-19612408882595) false).map Grid.toRows)
private def box17503_12_gram1760_left : Option (Grid 11) := box17503_12_gram1760_leftRows.map Grid.ofRows
private theorem box17503_12_gram1760_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1760_run80 0 0 8 10 (-19612408882595) false = box17503_12_gram1760_left := by decide +kernel

private def box17503_12_gram1760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1760_run80 0 0 8 10 (-19612408882595) true).map Grid.toRows)
private def box17503_12_gram1760_right : Option (Grid 11) := box17503_12_gram1760_rightRows.map Grid.ofRows
private theorem box17503_12_gram1760_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1760_run80 0 0 8 10 (-19612408882595) true = box17503_12_gram1760_right := by decide +kernel

private def box17503_12_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1760_left.bind (run row17503Orientation.signs 4 0xa976a941a690a980))).map Grid.toRows)
private def box17503_12_gram1761_run0 : Option (Grid 11) := box17503_12_gram1761_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1761_run0_eq : (box17503_12_gram1760_left.bind (run row17503Orientation.signs 4 0xa976a941a690a980)) = box17503_12_gram1761_run0 := by decide +kernel

private theorem box17503_12_gram1761_run : box17503_12_gram1760_left.bind (run row17503Orientation.signs 4 0xa976a941a690a980) = box17503_12_gram1761_run0 :=
  box17503_12_gram1761_run0_eq

def box17503_12_gram1761 : Tree 11 := .close 4 0xa976a941a690a980
private theorem box17503_12_gram1761_checked : box17503_12_gram1761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1760_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1761_run (by decide +kernel)

private def box17503_12_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1760_right.bind (run row17503Orientation.signs 3 0xa976a690a980))).map Grid.toRows)
private def box17503_12_gram1762_run0 : Option (Grid 11) := box17503_12_gram1762_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1762_run0_eq : (box17503_12_gram1760_right.bind (run row17503Orientation.signs 3 0xa976a690a980)) = box17503_12_gram1762_run0 := by decide +kernel

private theorem box17503_12_gram1762_run : box17503_12_gram1760_right.bind (run row17503Orientation.signs 3 0xa976a690a980) = box17503_12_gram1762_run0 :=
  box17503_12_gram1762_run0_eq

def box17503_12_gram1762 : Tree 11 := .close 3 0xa976a690a980
private theorem box17503_12_gram1762_checked : box17503_12_gram1762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1760_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1762_run (by decide +kernel)

def box17503_12_gram1760 : Tree 11 := .split 87 0x60a997a890a8a697907691836072a941a98097a893a891a87296907660729271a9417296927191a872969271a9419031213097a8729632549183a981927193a891a87296918392a1a981a2514251a941213097a893a891a832549183a9814251a941213093a891a89183a981a94193a891a89183a981a94193a891a8325491834251a941a38093a8a087918354a19381a941a38053a871a851a870a843989184918384a1a38193814381a0818031 8 10 (-19612408882595) box17503_12_gram1761 box17503_12_gram1762
private theorem box17503_12_gram1760_checked : box17503_12_gram1760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1758_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1760_run box17503_12_gram1760_left_eq box17503_12_gram1760_right_eq box17503_12_gram1761_checked box17503_12_gram1762_checked

def box17503_12_gram1758 : Tree 11 := .split 9 0x91839381a087918387a187a5918475a184a1 1 8 (187740317091245) box17503_12_gram1759 box17503_12_gram1760
private theorem box17503_12_gram1758_checked : box17503_12_gram1758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1757_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1758_run box17503_12_gram1758_left_eq box17503_12_gram1758_right_eq box17503_12_gram1759_checked box17503_12_gram1760_checked

private def box17503_12_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1757_right.bind (run row17503Orientation.signs 8 0x918387a1938187a5918375a151a4918484a1))).map Grid.toRows)
private def box17503_12_gram1763_run0 : Option (Grid 11) := box17503_12_gram1763_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1763_run0_eq : (box17503_12_gram1757_right.bind (run row17503Orientation.signs 8 0x918387a1938187a5918375a151a4918484a1)) = box17503_12_gram1763_run0 := by decide +kernel

private def box17503_12_gram1763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1763_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_12_gram1763_run8 : Option (Grid 11) := box17503_12_gram1763_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1763_run8_eq : (box17503_12_gram1763_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_12_gram1763_run8 := by decide +kernel

private theorem box17503_12_gram1763_run : box17503_12_gram1757_right.bind (run row17503Orientation.signs 9 0x918387a1938187a5918375a151a4918484a1) = box17503_12_gram1763_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x918387a1938187a5918375a151a4918484a1 box17503_12_gram1763_run0_eq (box17503_12_gram1763_run8_eq)

private def box17503_12_gram1763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1763_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1763_left : Option (Grid 11) := box17503_12_gram1763_leftRows.map Grid.ofRows
private theorem box17503_12_gram1763_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1763_run8 0 0 1 8 (187740317091245) false = box17503_12_gram1763_left := by decide +kernel

private def box17503_12_gram1763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1763_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1763_right : Option (Grid 11) := box17503_12_gram1763_rightRows.map Grid.ofRows
private theorem box17503_12_gram1763_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1763_run8 0 0 1 8 (187740317091245) true = box17503_12_gram1763_right := by decide +kernel

private def box17503_12_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1763_left.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a891a8a9412130918393a832544251a941918354a193a853a851a870a84398918487a184a1a38193814381a081a9418031))).map Grid.toRows)
private def box17503_12_gram1764_run0 : Option (Grid 11) := box17503_12_gram1764_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1764_run0_eq : (box17503_12_gram1763_left.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a891a8a9412130918393a832544251a941918354a193a853a851a870a84398918487a184a1a38193814381a081a9418031)) = box17503_12_gram1764_run0 := by decide +kernel

private def box17503_12_gram1764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1764_run0.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a891a8a9412130918393a832544251a941918354a193a853a851a870a843989184))).map Grid.toRows)
private def box17503_12_gram1764_run8 : Option (Grid 11) := box17503_12_gram1764_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1764_run8_eq : (box17503_12_gram1764_run0.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a891a8a9412130918393a832544251a941918354a193a853a851a870a843989184)) = box17503_12_gram1764_run8 := by decide +kernel

private def box17503_12_gram1764_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1764_run8.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a891a8a9412130918393a832544251a941))).map Grid.toRows)
private def box17503_12_gram1764_run16 : Option (Grid 11) := box17503_12_gram1764_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1764_run16_eq : (box17503_12_gram1764_run8.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a891a8a9412130918393a832544251a941)) = box17503_12_gram1764_run16 := by decide +kernel

private def box17503_12_gram1764_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1764_run16.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a8))).map Grid.toRows)
private def box17503_12_gram1764_run24 : Option (Grid 11) := box17503_12_gram1764_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1764_run24_eq : (box17503_12_gram1764_run16.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a8)) = box17503_12_gram1764_run24 := by decide +kernel

private def box17503_12_gram1764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1764_run24.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a981))).map Grid.toRows)
private def box17503_12_gram1764_run32 : Option (Grid 11) := box17503_12_gram1764_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1764_run32_eq : (box17503_12_gram1764_run24.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a981)) = box17503_12_gram1764_run32 := by decide +kernel

private def box17503_12_gram1764_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1764_run32.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a8))).map Grid.toRows)
private def box17503_12_gram1764_run40 : Option (Grid 11) := box17503_12_gram1764_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1764_run40_eq : (box17503_12_gram1764_run32.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a8)) = box17503_12_gram1764_run40 := by decide +kernel

private def box17503_12_gram1764_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1764_run40.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a8))).map Grid.toRows)
private def box17503_12_gram1764_run48 : Option (Grid 11) := box17503_12_gram1764_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1764_run48_eq : (box17503_12_gram1764_run40.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a8)) = box17503_12_gram1764_run48 := by decide +kernel

private def box17503_12_gram1764_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1764_run48.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a8))).map Grid.toRows)
private def box17503_12_gram1764_run56 : Option (Grid 11) := box17503_12_gram1764_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1764_run56_eq : (box17503_12_gram1764_run48.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a8)) = box17503_12_gram1764_run56 := by decide +kernel

private def box17503_12_gram1764_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1764_run56.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a8))).map Grid.toRows)
private def box17503_12_gram1764_run64 : Option (Grid 11) := box17503_12_gram1764_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1764_run64_eq : (box17503_12_gram1764_run56.bind (run row17503Orientation.signs 8 0x93a891a832549183a9814251a941213093a891a8)) = box17503_12_gram1764_run64 := by decide +kernel

private def box17503_12_gram1764_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1764_run64.bind (run row17503Orientation.signs 2 0x93a891a8))).map Grid.toRows)
private def box17503_12_gram1764_run72 : Option (Grid 11) := box17503_12_gram1764_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1764_run72_eq : (box17503_12_gram1764_run64.bind (run row17503Orientation.signs 2 0x93a891a8)) = box17503_12_gram1764_run72 := by decide +kernel

private theorem box17503_12_gram1764_run : box17503_12_gram1763_left.bind (run row17503Orientation.signs 74 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a891a8a9412130918393a832544251a941918354a193a853a851a870a84398918487a184a1a38193814381a081a9418031) = box17503_12_gram1764_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a891a8a9412130918393a832544251a941918354a193a853a851a870a84398918487a184a1a38193814381a081a9418031 box17503_12_gram1764_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a891a8a9412130918393a832544251a941918354a193a853a851a870a843989184 box17503_12_gram1764_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a891a8a9412130918393a832544251a941 box17503_12_gram1764_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a8 box17503_12_gram1764_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a981 box17503_12_gram1764_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a8 box17503_12_gram1764_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a8 box17503_12_gram1764_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a8 box17503_12_gram1764_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x93a891a832549183a9814251a941213093a891a8 box17503_12_gram1764_run64_eq (box17503_12_gram1764_run72_eq)))))))))

private def box17503_12_gram1764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1764_run72 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1764_left : Option (Grid 11) := box17503_12_gram1764_leftRows.map Grid.ofRows
private theorem box17503_12_gram1764_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1764_run72 0 0 1 10 (119029551451253) false = box17503_12_gram1764_left := by decide +kernel

private def box17503_12_gram1764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1764_run72 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1764_right : Option (Grid 11) := box17503_12_gram1764_rightRows.map Grid.ofRows
private theorem box17503_12_gram1764_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1764_run72 0 0 1 10 (119029551451253) true = box17503_12_gram1764_right := by decide +kernel

private def box17503_12_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1764_left.bind (run row17503Orientation.signs 8 0x431040989076607240a1a087729692a1a251a94197a891a851a870a887a184a1a981a081a9419031))).map Grid.toRows)
private def box17503_12_gram1765_run0 : Option (Grid 11) := box17503_12_gram1765_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1765_run0_eq : (box17503_12_gram1764_left.bind (run row17503Orientation.signs 8 0x431040989076607240a1a087729692a1a251a94197a891a851a870a887a184a1a981a081a9419031)) = box17503_12_gram1765_run0 := by decide +kernel

private def box17503_12_gram1765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1765_run0.bind (run row17503Orientation.signs 8 0x431040989076607240a1a087729692a1a251a94197a891a8))).map Grid.toRows)
private def box17503_12_gram1765_run8 : Option (Grid 11) := box17503_12_gram1765_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1765_run8_eq : (box17503_12_gram1765_run0.bind (run row17503Orientation.signs 8 0x431040989076607240a1a087729692a1a251a94197a891a8)) = box17503_12_gram1765_run8 := by decide +kernel

private def box17503_12_gram1765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1765_run8.bind (run row17503Orientation.signs 4 0x4310409890766072))).map Grid.toRows)
private def box17503_12_gram1765_run16 : Option (Grid 11) := box17503_12_gram1765_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1765_run16_eq : (box17503_12_gram1765_run8.bind (run row17503Orientation.signs 4 0x4310409890766072)) = box17503_12_gram1765_run16 := by decide +kernel

private theorem box17503_12_gram1765_run : box17503_12_gram1764_left.bind (run row17503Orientation.signs 20 0x431040989076607240a1a087729692a1a251a94197a891a851a870a887a184a1a981a081a9419031) = box17503_12_gram1765_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x431040989076607240a1a087729692a1a251a94197a891a851a870a887a184a1a981a081a9419031 box17503_12_gram1765_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x431040989076607240a1a087729692a1a251a94197a891a8 box17503_12_gram1765_run8_eq (box17503_12_gram1765_run16_eq))

def box17503_12_gram1765 : Tree 11 := .close 20 0x431040989076607240a1a087729692a1a251a94197a891a851a870a887a184a1a981a081a9419031
private theorem box17503_12_gram1765_checked : box17503_12_gram1765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1764_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1765_run (by decide +kernel)

private def box17503_12_gram1766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1764_right.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a872963254918354a192a1a981a2514251a941213097a893a853a891a851a843983254918384a154a1a981a3814251a9412130))).map Grid.toRows)
private def box17503_12_gram1766_run0 : Option (Grid 11) := box17503_12_gram1766_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1766_run0_eq : (box17503_12_gram1764_right.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a872963254918354a192a1a981a2514251a941213097a893a853a891a851a843983254918384a154a1a981a3814251a9412130)) = box17503_12_gram1766_run0 := by decide +kernel

private def box17503_12_gram1766_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1766_run0.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a872963254918354a192a1a981a2514251a941213097a893a853a891a851a843983254))).map Grid.toRows)
private def box17503_12_gram1766_run8 : Option (Grid 11) := box17503_12_gram1766_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1766_run8_eq : (box17503_12_gram1766_run0.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a872963254918354a192a1a981a2514251a941213097a893a853a891a851a843983254)) = box17503_12_gram1766_run8 := by decide +kernel

private def box17503_12_gram1766_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1766_run8.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a872963254918354a192a1a981a2514251a941))).map Grid.toRows)
private def box17503_12_gram1766_run16 : Option (Grid 11) := box17503_12_gram1766_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1766_run16_eq : (box17503_12_gram1766_run8.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a872963254918354a192a1a981a2514251a941)) = box17503_12_gram1766_run16 := by decide +kernel

private def box17503_12_gram1766_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1766_run16.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a87296))).map Grid.toRows)
private def box17503_12_gram1766_run24 : Option (Grid 11) := box17503_12_gram1766_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1766_run24_eq : (box17503_12_gram1766_run16.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a87296)) = box17503_12_gram1766_run24 := by decide +kernel

private def box17503_12_gram1766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1766_run24.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a251))).map Grid.toRows)
private def box17503_12_gram1766_run32 : Option (Grid 11) := box17503_12_gram1766_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1766_run32_eq : (box17503_12_gram1766_run24.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a251)) = box17503_12_gram1766_run32 := by decide +kernel

private def box17503_12_gram1766_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1766_run32.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a8))).map Grid.toRows)
private def box17503_12_gram1766_run40 : Option (Grid 11) := box17503_12_gram1766_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1766_run40_eq : (box17503_12_gram1766_run32.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a8)) = box17503_12_gram1766_run40 := by decide +kernel

private def box17503_12_gram1766_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1766_run40.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4))).map Grid.toRows)
private def box17503_12_gram1766_run48 : Option (Grid 11) := box17503_12_gram1766_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1766_run48_eq : (box17503_12_gram1766_run40.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4)) = box17503_12_gram1766_run48 := by decide +kernel

private def box17503_12_gram1766_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1766_run48.bind (run row17503Orientation.signs 7 0x906292a190a1a251a941a041a290))).map Grid.toRows)
private def box17503_12_gram1766_run56 : Option (Grid 11) := box17503_12_gram1766_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1766_run56_eq : (box17503_12_gram1766_run48.bind (run row17503Orientation.signs 7 0x906292a190a1a251a941a041a290)) = box17503_12_gram1766_run56 := by decide +kernel

private theorem box17503_12_gram1766_run : box17503_12_gram1764_right.bind (run row17503Orientation.signs 63 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a872963254918354a192a1a981a2514251a941213097a893a853a891a851a843983254918384a154a1a981a3814251a9412130) = box17503_12_gram1766_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a872963254918354a192a1a981a2514251a941213097a893a853a891a851a843983254918384a154a1a981a3814251a9412130 box17503_12_gram1766_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a872963254918354a192a1a981a2514251a941213097a893a853a891a851a843983254 box17503_12_gram1766_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a872963254918354a192a1a981a2514251a941 box17503_12_gram1766_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a87296 box17503_12_gram1766_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a251 box17503_12_gram1766_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a8 box17503_12_gram1766_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4 box17503_12_gram1766_run48_eq (box17503_12_gram1766_run56_eq)))))))

def box17503_12_gram1766 : Tree 11 := .close 63 0x906292a190a1a251a941a041a290a9809180213090a8a0984098907691a4325460724251a941a980213097a891a87296907632549183607292a1a981a2514251a9419031213097a893a891a872963254918354a192a1a981a2514251a941213097a893a853a891a851a843983254918384a154a1a981a3814251a9412130
private theorem box17503_12_gram1766_checked : box17503_12_gram1766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1764_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1766_run (by decide +kernel)

def box17503_12_gram1764 : Tree 11 := .split 74 0x93a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a891a89183a981a94193a891a832549183a9814251a94193a891a89183a981a94193a891a8a9412130918393a832544251a941918354a193a853a851a870a84398918487a184a1a38193814381a081a9418031 1 10 (119029551451253) box17503_12_gram1765 box17503_12_gram1766
private theorem box17503_12_gram1764_checked : box17503_12_gram1764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1763_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1764_run box17503_12_gram1764_left_eq box17503_12_gram1764_right_eq box17503_12_gram1765_checked box17503_12_gram1766_checked

private def box17503_12_gram1767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1763_right.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a843989184918384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1767_run0 : Option (Grid 11) := box17503_12_gram1767_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1767_run0_eq : (box17503_12_gram1763_right.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a843989184918384a1a38193814381a0818031)) = box17503_12_gram1767_run0 := by decide +kernel

private def box17503_12_gram1767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1767_run0.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a84398))).map Grid.toRows)
private def box17503_12_gram1767_run8 : Option (Grid 11) := box17503_12_gram1767_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1767_run8_eq : (box17503_12_gram1767_run0.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a84398)) = box17503_12_gram1767_run8 := by decide +kernel

private def box17503_12_gram1767_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1767_run8.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183))).map Grid.toRows)
private def box17503_12_gram1767_run16 : Option (Grid 11) := box17503_12_gram1767_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1767_run16_eq : (box17503_12_gram1767_run8.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183)) = box17503_12_gram1767_run16 := by decide +kernel

private def box17503_12_gram1767_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1767_run16.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_12_gram1767_run24 : Option (Grid 11) := box17503_12_gram1767_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1767_run24_eq : (box17503_12_gram1767_run16.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a8)) = box17503_12_gram1767_run24 := by decide +kernel

private def box17503_12_gram1767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1767_run24.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a88493))).map Grid.toRows)
private def box17503_12_gram1767_run32 : Option (Grid 11) := box17503_12_gram1767_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1767_run32_eq : (box17503_12_gram1767_run24.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a88493)) = box17503_12_gram1767_run32 := by decide +kernel

private def box17503_12_gram1767_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1767_run32.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a8))).map Grid.toRows)
private def box17503_12_gram1767_run40 : Option (Grid 11) := box17503_12_gram1767_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1767_run40_eq : (box17503_12_gram1767_run32.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a8)) = box17503_12_gram1767_run40 := by decide +kernel

private def box17503_12_gram1767_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1767_run40.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381))).map Grid.toRows)
private def box17503_12_gram1767_run48 : Option (Grid 11) := box17503_12_gram1767_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1767_run48_eq : (box17503_12_gram1767_run40.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381)) = box17503_12_gram1767_run48 := by decide +kernel

private def box17503_12_gram1767_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1767_run48.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a88493))).map Grid.toRows)
private def box17503_12_gram1767_run56 : Option (Grid 11) := box17503_12_gram1767_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1767_run56_eq : (box17503_12_gram1767_run48.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a88493)) = box17503_12_gram1767_run56 := by decide +kernel

private def box17503_12_gram1767_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1767_run56.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_12_gram1767_run64 : Option (Grid 11) := box17503_12_gram1767_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1767_run64_eq : (box17503_12_gram1767_run56.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_12_gram1767_run64 := by decide +kernel

private theorem box17503_12_gram1767_run : box17503_12_gram1763_right.bind (run row17503Orientation.signs 65 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a843989184918384a1a38193814381a0818031) = box17503_12_gram1767_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a843989184918384a1a38193814381a0818031 box17503_12_gram1767_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a84398 box17503_12_gram1767_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183 box17503_12_gram1767_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a8 box17503_12_gram1767_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a88493 box17503_12_gram1767_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a8 box17503_12_gram1767_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381 box17503_12_gram1767_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x93a891a8849391834381a94193a891a88493 box17503_12_gram1767_run56_eq (box17503_12_gram1767_run64_eq))))))))

private def box17503_12_gram1767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1767_run64 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1767_left : Option (Grid 11) := box17503_12_gram1767_leftRows.map Grid.ofRows
private theorem box17503_12_gram1767_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1767_run64 0 0 1 10 (119029551451253) false = box17503_12_gram1767_left := by decide +kernel

private def box17503_12_gram1767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1767_run64 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1767_right : Option (Grid 11) := box17503_12_gram1767_rightRows.map Grid.ofRows
private theorem box17503_12_gram1767_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1767_run64 0 0 1 10 (119029551451253) true = box17503_12_gram1767_right := by decide +kernel

private def box17503_12_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1767_left.bind (run row17503Orientation.signs 8 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240213097a893a891a87296325492a1a2514251a941403197a853a891a851a870a8439887a184a154a1a981a381a081a941))).map Grid.toRows)
private def box17503_12_gram1768_run0 : Option (Grid 11) := box17503_12_gram1768_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1768_run0_eq : (box17503_12_gram1767_left.bind (run row17503Orientation.signs 8 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240213097a893a891a87296325492a1a2514251a941403197a853a891a851a870a8439887a184a154a1a981a381a081a941)) = box17503_12_gram1768_run0 := by decide +kernel

private def box17503_12_gram1768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1768_run0.bind (run row17503Orientation.signs 8 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240213097a893a891a87296325492a1a2514251a941403197a853a891a851a870a8))).map Grid.toRows)
private def box17503_12_gram1768_run8 : Option (Grid 11) := box17503_12_gram1768_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1768_run8_eq : (box17503_12_gram1768_run0.bind (run row17503Orientation.signs 8 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240213097a893a891a87296325492a1a2514251a941403197a853a891a851a870a8)) = box17503_12_gram1768_run8 := by decide +kernel

private def box17503_12_gram1768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1768_run8.bind (run row17503Orientation.signs 8 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240213097a893a891a87296325492a1a251))).map Grid.toRows)
private def box17503_12_gram1768_run16 : Option (Grid 11) := box17503_12_gram1768_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1768_run16_eq : (box17503_12_gram1768_run8.bind (run row17503Orientation.signs 8 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240213097a893a891a87296325492a1a251)) = box17503_12_gram1768_run16 := by decide +kernel

private def box17503_12_gram1768_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1768_run16.bind (run row17503Orientation.signs 8 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240))).map Grid.toRows)
private def box17503_12_gram1768_run24 : Option (Grid 11) := box17503_12_gram1768_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1768_run24_eq : (box17503_12_gram1768_run16.bind (run row17503Orientation.signs 8 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240)) = box17503_12_gram1768_run24 := by decide +kernel

private def box17503_12_gram1768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1768_run24.bind (run row17503Orientation.signs 8 0xa84084304310a0984098906292a1a271a251a9412130))).map Grid.toRows)
private def box17503_12_gram1768_run32 : Option (Grid 11) := box17503_12_gram1768_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1768_run32_eq : (box17503_12_gram1768_run24.bind (run row17503Orientation.signs 8 0xa84084304310a0984098906292a1a271a251a9412130)) = box17503_12_gram1768_run32 := by decide +kernel

private def box17503_12_gram1768_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1768_run32.bind (run row17503Orientation.signs 3 0xa84084304310))).map Grid.toRows)
private def box17503_12_gram1768_run40 : Option (Grid 11) := box17503_12_gram1768_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1768_run40_eq : (box17503_12_gram1768_run32.bind (run row17503Orientation.signs 3 0xa84084304310)) = box17503_12_gram1768_run40 := by decide +kernel

private theorem box17503_12_gram1768_run : box17503_12_gram1767_left.bind (run row17503Orientation.signs 43 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240213097a893a891a87296325492a1a2514251a941403197a853a891a851a870a8439887a184a154a1a981a381a081a941) = box17503_12_gram1768_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240213097a893a891a87296325492a1a2514251a941403197a853a891a851a870a8439887a184a154a1a981a381a081a941 box17503_12_gram1768_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240213097a893a891a87296325492a1a2514251a941403197a853a891a851a870a8 box17503_12_gram1768_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240213097a893a891a87296325492a1a251 box17503_12_gram1768_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240 box17503_12_gram1768_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa84084304310a0984098906292a1a271a251a9412130 box17503_12_gram1768_run32_eq (box17503_12_gram1768_run40_eq)))))

def box17503_12_gram1768 : Tree 11 := .close 43 0xa84084304310a0984098906292a1a271a251a941213091a8729691836072a941923190313240213097a893a891a87296325492a1a2514251a941403197a853a891a851a870a8439887a184a154a1a981a381a081a941
private theorem box17503_12_gram1768_checked : box17503_12_gram1768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1767_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1768_run (by decide +kernel)

private def box17503_12_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1767_right.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941213097a893a891a832548493918354a143814251a94193a853a891a851a8439851a48493918384a154a1a3814381a941))).map Grid.toRows)
private def box17503_12_gram1769_run0 : Option (Grid 11) := box17503_12_gram1769_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1769_run0_eq : (box17503_12_gram1767_right.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941213097a893a891a832548493918354a143814251a94193a853a891a851a8439851a48493918384a154a1a3814381a941)) = box17503_12_gram1769_run0 := by decide +kernel

private def box17503_12_gram1769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1769_run0.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941213097a893a891a832548493918354a143814251a94193a853a891a851a84398))).map Grid.toRows)
private def box17503_12_gram1769_run8 : Option (Grid 11) := box17503_12_gram1769_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1769_run8_eq : (box17503_12_gram1769_run0.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941213097a893a891a832548493918354a143814251a94193a853a891a851a84398)) = box17503_12_gram1769_run8 := by decide +kernel

private def box17503_12_gram1769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1769_run8.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941213097a893a891a832548493918354a1))).map Grid.toRows)
private def box17503_12_gram1769_run16 : Option (Grid 11) := box17503_12_gram1769_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1769_run16_eq : (box17503_12_gram1769_run8.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941213097a893a891a832548493918354a1)) = box17503_12_gram1769_run16 := by decide +kernel

private def box17503_12_gram1769_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1769_run16.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941))).map Grid.toRows)
private def box17503_12_gram1769_run24 : Option (Grid 11) := box17503_12_gram1769_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1769_run24_eq : (box17503_12_gram1769_run16.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941)) = box17503_12_gram1769_run24 := by decide +kernel

private def box17503_12_gram1769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1769_run24.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a872963254))).map Grid.toRows)
private def box17503_12_gram1769_run32 : Option (Grid 11) := box17503_12_gram1769_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1769_run32_eq : (box17503_12_gram1769_run24.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a872963254)) = box17503_12_gram1769_run32 := by decide +kernel

private def box17503_12_gram1769_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1769_run32.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251))).map Grid.toRows)
private def box17503_12_gram1769_run40 : Option (Grid 11) := box17503_12_gram1769_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1769_run40_eq : (box17503_12_gram1769_run32.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251)) = box17503_12_gram1769_run40 := by decide +kernel

private def box17503_12_gram1769_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1769_run40.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a872963254))).map Grid.toRows)
private def box17503_12_gram1769_run48 : Option (Grid 11) := box17503_12_gram1769_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1769_run48_eq : (box17503_12_gram1769_run40.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a872963254)) = box17503_12_gram1769_run48 := by decide +kernel

private def box17503_12_gram1769_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1769_run48.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381))).map Grid.toRows)
private def box17503_12_gram1769_run56 : Option (Grid 11) := box17503_12_gram1769_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1769_run56_eq : (box17503_12_gram1769_run48.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381)) = box17503_12_gram1769_run56 := by decide +kernel

private def box17503_12_gram1769_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1769_run56.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a098))).map Grid.toRows)
private def box17503_12_gram1769_run64 : Option (Grid 11) := box17503_12_gram1769_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1769_run64_eq : (box17503_12_gram1769_run56.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a098)) = box17503_12_gram1769_run64 := by decide +kernel

private def box17503_12_gram1769_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1769_run64.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381))).map Grid.toRows)
private def box17503_12_gram1769_run72 : Option (Grid 11) := box17503_12_gram1769_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1769_run72_eq : (box17503_12_gram1769_run64.bind (run row17503Orientation.signs 8 0xa84084304310a09840988493906292a140a14381)) = box17503_12_gram1769_run72 := by decide +kernel

private def box17503_12_gram1769_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1769_run72.bind (run row17503Orientation.signs 2 0xa8408430))).map Grid.toRows)
private def box17503_12_gram1769_run80 : Option (Grid 11) := box17503_12_gram1769_run80Rows.map Grid.ofRows
private theorem box17503_12_gram1769_run80_eq : (box17503_12_gram1769_run72.bind (run row17503Orientation.signs 2 0xa8408430)) = box17503_12_gram1769_run80 := by decide +kernel

private theorem box17503_12_gram1769_run : box17503_12_gram1767_right.bind (run row17503Orientation.signs 82 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941213097a893a891a832548493918354a143814251a94193a853a891a851a8439851a48493918384a154a1a3814381a941) = box17503_12_gram1769_run80 :=
  run_from_eq row17503Orientation.signs 8 74 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941213097a893a891a832548493918354a143814251a94193a853a891a851a8439851a48493918384a154a1a3814381a941 box17503_12_gram1769_run0_eq (run_from_eq row17503Orientation.signs 8 66 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941213097a893a891a832548493918354a143814251a94193a853a891a851a84398 box17503_12_gram1769_run8_eq (run_from_eq row17503Orientation.signs 8 58 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941213097a893a891a832548493918354a1 box17503_12_gram1769_run16_eq (run_from_eq row17503Orientation.signs 8 50 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941 box17503_12_gram1769_run24_eq (run_from_eq row17503Orientation.signs 8 42 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a872963254 box17503_12_gram1769_run32_eq (run_from_eq row17503Orientation.signs 8 34 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251 box17503_12_gram1769_run40_eq (run_from_eq row17503Orientation.signs 8 26 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a872963254 box17503_12_gram1769_run48_eq (run_from_eq row17503Orientation.signs 8 18 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381 box17503_12_gram1769_run56_eq (run_from_eq row17503Orientation.signs 8 10 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a098 box17503_12_gram1769_run64_eq (run_from_eq row17503Orientation.signs 8 2 0xa84084304310a09840988493906292a140a14381 box17503_12_gram1769_run72_eq (box17503_12_gram1769_run80_eq))))))))))

def box17503_12_gram1769 : Tree 11 := .close 82 0xa84084304310a09840988493906292a140a14381a251a941a290213093a891a890a8a0983254849391836072906292a1a3914381a2514251a941213093a891a87296325484939183607292a1a3914381a2514251a9419031213097a893a891a8729632548493918392a1a3914381a2514251a941213097a893a891a832548493918354a143814251a94193a853a891a851a8439851a48493918384a154a1a3814381a941
private theorem box17503_12_gram1769_checked : box17503_12_gram1769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1767_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1769_run (by decide +kernel)

def box17503_12_gram1767 : Tree 11 := .split 65 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a884939183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a843989184918384a1a38193814381a0818031 1 10 (119029551451253) box17503_12_gram1768 box17503_12_gram1769
private theorem box17503_12_gram1767_checked : box17503_12_gram1767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1763_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1767_run box17503_12_gram1767_left_eq box17503_12_gram1767_right_eq box17503_12_gram1768_checked box17503_12_gram1769_checked

def box17503_12_gram1763 : Tree 11 := .split 9 0x918387a1938187a5918375a151a4918484a1 1 8 (187740317091245) box17503_12_gram1764 box17503_12_gram1767
private theorem box17503_12_gram1763_checked : box17503_12_gram1763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1757_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1763_run box17503_12_gram1763_left_eq box17503_12_gram1763_right_eq box17503_12_gram1764_checked box17503_12_gram1767_checked

def box17503_12_gram1757 : Tree 11 := .split 1 0x51a8 1 10 (112815980040712) box17503_12_gram1758 box17503_12_gram1763
private theorem box17503_12_gram1757_checked : box17503_12_gram1757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1756_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1757_run box17503_12_gram1757_left_eq box17503_12_gram1757_right_eq box17503_12_gram1758_checked box17503_12_gram1763_checked

private def box17503_12_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1756_right.bind (run row17503Orientation.signs 8 0x91839381903187a5918375a1938151a850a8a2859184918384a1a081))).map Grid.toRows)
private def box17503_12_gram1770_run0 : Option (Grid 11) := box17503_12_gram1770_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1770_run0_eq : (box17503_12_gram1756_right.bind (run row17503Orientation.signs 8 0x91839381903187a5918375a1938151a850a8a2859184918384a1a081)) = box17503_12_gram1770_run0 := by decide +kernel

private def box17503_12_gram1770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1770_run0.bind (run row17503Orientation.signs 6 0x91839381903187a5918375a1))).map Grid.toRows)
private def box17503_12_gram1770_run8 : Option (Grid 11) := box17503_12_gram1770_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1770_run8_eq : (box17503_12_gram1770_run0.bind (run row17503Orientation.signs 6 0x91839381903187a5918375a1)) = box17503_12_gram1770_run8 := by decide +kernel

private theorem box17503_12_gram1770_run : box17503_12_gram1756_right.bind (run row17503Orientation.signs 14 0x91839381903187a5918375a1938151a850a8a2859184918384a1a081) = box17503_12_gram1770_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x91839381903187a5918375a1938151a850a8a2859184918384a1a081 box17503_12_gram1770_run0_eq (box17503_12_gram1770_run8_eq)

private def box17503_12_gram1770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1770_run8 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1770_left : Option (Grid 11) := box17503_12_gram1770_leftRows.map Grid.ofRows
private theorem box17503_12_gram1770_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1770_run8 0 0 1 10 (112815980040712) false = box17503_12_gram1770_left := by decide +kernel

private def box17503_12_gram1770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1770_run8 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1770_right : Option (Grid 11) := box17503_12_gram1770_rightRows.map Grid.ofRows
private theorem box17503_12_gram1770_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1770_run8 0 0 1 10 (112815980040712) true = box17503_12_gram1770_right := by decide +kernel

private def box17503_12_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1770_left.bind (run row17503Orientation.signs 8 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8927632a5a983918340a1a941723097a893a853a89183a08397819381a371a941703171a8a387a0879184708387a184a1))).map Grid.toRows)
private def box17503_12_gram1771_run0 : Option (Grid 11) := box17503_12_gram1771_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1771_run0_eq : (box17503_12_gram1770_left.bind (run row17503Orientation.signs 8 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8927632a5a983918340a1a941723097a893a853a89183a08397819381a371a941703171a8a387a0879184708387a184a1)) = box17503_12_gram1771_run0 := by decide +kernel

private def box17503_12_gram1771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1771_run0.bind (run row17503Orientation.signs 8 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8927632a5a983918340a1a941723097a893a853a89183a08397819381a371a941))).map Grid.toRows)
private def box17503_12_gram1771_run8 : Option (Grid 11) := box17503_12_gram1771_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1771_run8_eq : (box17503_12_gram1771_run0.bind (run row17503Orientation.signs 8 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8927632a5a983918340a1a941723097a893a853a89183a08397819381a371a941)) = box17503_12_gram1771_run8 := by decide +kernel

private def box17503_12_gram1771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1771_run8.bind (run row17503Orientation.signs 8 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8927632a5a983918340a1a941723097a8))).map Grid.toRows)
private def box17503_12_gram1771_run16 : Option (Grid 11) := box17503_12_gram1771_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1771_run16_eq : (box17503_12_gram1771_run8.bind (run row17503Orientation.signs 8 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8927632a5a983918340a1a941723097a8)) = box17503_12_gram1771_run16 := by decide +kernel

private def box17503_12_gram1771_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1771_run16.bind (run row17503Orientation.signs 8 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8))).map Grid.toRows)
private def box17503_12_gram1771_run24 : Option (Grid 11) := box17503_12_gram1771_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1771_run24_eq : (box17503_12_gram1771_run16.bind (run row17503Orientation.signs 8 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8)) = box17503_12_gram1771_run24 := by decide +kernel

private def box17503_12_gram1771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1771_run24.bind (run row17503Orientation.signs 8 0x40989076607297629231213097a891a87296927632a5))).map Grid.toRows)
private def box17503_12_gram1771_run32 : Option (Grid 11) := box17503_12_gram1771_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1771_run32_eq : (box17503_12_gram1771_run24.bind (run row17503Orientation.signs 8 0x40989076607297629231213097a891a87296927632a5)) = box17503_12_gram1771_run32 := by decide +kernel

private def box17503_12_gram1771_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1771_run32.bind (run row17503Orientation.signs 3 0x409890766072))).map Grid.toRows)
private def box17503_12_gram1771_run40 : Option (Grid 11) := box17503_12_gram1771_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1771_run40_eq : (box17503_12_gram1771_run32.bind (run row17503Orientation.signs 3 0x409890766072)) = box17503_12_gram1771_run40 := by decide +kernel

private theorem box17503_12_gram1771_run : box17503_12_gram1770_left.bind (run row17503Orientation.signs 43 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8927632a5a983918340a1a941723097a893a853a89183a08397819381a371a941703171a8a387a0879184708387a184a1) = box17503_12_gram1771_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8927632a5a983918340a1a941723097a893a853a89183a08397819381a371a941703171a8a387a0879184708387a184a1 box17503_12_gram1771_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8927632a5a983918340a1a941723097a893a853a89183a08397819381a371a941 box17503_12_gram1771_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8927632a5a983918340a1a941723097a8 box17503_12_gram1771_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8 box17503_12_gram1771_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x40989076607297629231213097a891a87296927632a5 box17503_12_gram1771_run32_eq (box17503_12_gram1771_run40_eq)))))

def box17503_12_gram1771 : Tree 11 := .close 43 0x40989076607297629231213097a891a87296927632a52193a983a251a9419231213097a893a8927632a5a983918340a1a941723097a893a853a89183a08397819381a371a941703171a8a387a0879184708387a184a1
private theorem box17503_12_gram1771_checked : box17503_12_gram1771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1770_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1771_run (by decide +kernel)

private def box17503_12_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1770_right.bind (run row17503Orientation.signs 8 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a941619464506571619491834251645093a854a193816571a371a941403175a853a871a851a8439851a46194918487a184a1a381))).map Grid.toRows)
private def box17503_12_gram1772_run0 : Option (Grid 11) := box17503_12_gram1772_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1772_run0_eq : (box17503_12_gram1770_right.bind (run row17503Orientation.signs 8 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a941619464506571619491834251645093a854a193816571a371a941403175a853a871a851a8439851a46194918487a184a1a381)) = box17503_12_gram1772_run0 := by decide +kernel

private def box17503_12_gram1772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1772_run0.bind (run row17503Orientation.signs 8 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a941619464506571619491834251645093a854a193816571a371a941403175a853a871a8))).map Grid.toRows)
private def box17503_12_gram1772_run8 : Option (Grid 11) := box17503_12_gram1772_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1772_run8_eq : (box17503_12_gram1772_run0.bind (run row17503Orientation.signs 8 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a941619464506571619491834251645093a854a193816571a371a941403175a853a871a8)) = box17503_12_gram1772_run8 := by decide +kernel

private def box17503_12_gram1772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1772_run8.bind (run row17503Orientation.signs 8 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a941619464506571619491834251645093a854a1))).map Grid.toRows)
private def box17503_12_gram1772_run16 : Option (Grid 11) := box17503_12_gram1772_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1772_run16_eq : (box17503_12_gram1772_run8.bind (run row17503Orientation.signs 8 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a941619464506571619491834251645093a854a1)) = box17503_12_gram1772_run16 := by decide +kernel

private def box17503_12_gram1772_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1772_run16.bind (run row17503Orientation.signs 8 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a9416194))).map Grid.toRows)
private def box17503_12_gram1772_run24 : Option (Grid 11) := box17503_12_gram1772_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1772_run24_eq : (box17503_12_gram1772_run16.bind (run row17503Orientation.signs 8 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a9416194)) = box17503_12_gram1772_run24 := by decide +kernel

private def box17503_12_gram1772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1772_run24.bind (run row17503Orientation.signs 8 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a941))).map Grid.toRows)
private def box17503_12_gram1772_run32 : Option (Grid 11) := box17503_12_gram1772_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1772_run32_eq : (box17503_12_gram1772_run24.bind (run row17503Orientation.signs 8 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a941)) = box17503_12_gram1772_run32 := by decide +kernel

private def box17503_12_gram1772_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1772_run32.bind (run row17503Orientation.signs 8 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a8))).map Grid.toRows)
private def box17503_12_gram1772_run40 : Option (Grid 11) := box17503_12_gram1772_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1772_run40_eq : (box17503_12_gram1772_run32.bind (run row17503Orientation.signs 8 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a8)) = box17503_12_gram1772_run40 := by decide +kernel

private def box17503_12_gram1772_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1772_run40.bind (run row17503Orientation.signs 7 0x93a86571a94191a861949183a941))).map Grid.toRows)
private def box17503_12_gram1772_run48 : Option (Grid 11) := box17503_12_gram1772_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1772_run48_eq : (box17503_12_gram1772_run40.bind (run row17503Orientation.signs 7 0x93a86571a94191a861949183a941)) = box17503_12_gram1772_run48 := by decide +kernel

private theorem box17503_12_gram1772_run : box17503_12_gram1770_right.bind (run row17503Orientation.signs 55 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a941619464506571619491834251645093a854a193816571a371a941403175a853a871a851a8439851a46194918487a184a1a381) = box17503_12_gram1772_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a941619464506571619491834251645093a854a193816571a371a941403175a853a871a851a8439851a46194918487a184a1a381 box17503_12_gram1772_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a941619464506571619491834251645093a854a193816571a371a941403175a853a871a8 box17503_12_gram1772_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a941619464506571619491834251645093a854a1 box17503_12_gram1772_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a9416194 box17503_12_gram1772_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a941 box17503_12_gram1772_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a8 box17503_12_gram1772_run40_eq (box17503_12_gram1772_run48_eq))))))

private def box17503_12_gram1772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1772_run48 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1772_left : Option (Grid 11) := box17503_12_gram1772_leftRows.map Grid.ofRows
private theorem box17503_12_gram1772_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1772_run48 0 0 1 8 (187740317091245) false = box17503_12_gram1772_left := by decide +kernel

private def box17503_12_gram1772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1772_run48 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1772_right : Option (Grid 11) := box17503_12_gram1772_rightRows.map Grid.ofRows
private theorem box17503_12_gram1772_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1772_run48 0 0 1 8 (187740317091245) true = box17503_12_gram1772_right := by decide +kernel

private def box17503_12_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1772_left.bind (run row17503Orientation.signs 8 0x9062923190a860a8a697927632a591a4869464507230213097a853a870a850a8325487a184a1a981a3814381a08140818031))).map Grid.toRows)
private def box17503_12_gram1773_run0 : Option (Grid 11) := box17503_12_gram1773_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1773_run0_eq : (box17503_12_gram1772_left.bind (run row17503Orientation.signs 8 0x9062923190a860a8a697927632a591a4869464507230213097a853a870a850a8325487a184a1a981a3814381a08140818031)) = box17503_12_gram1773_run0 := by decide +kernel

private def box17503_12_gram1773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1773_run0.bind (run row17503Orientation.signs 8 0x9062923190a860a8a697927632a591a4869464507230213097a853a870a850a83254))).map Grid.toRows)
private def box17503_12_gram1773_run8 : Option (Grid 11) := box17503_12_gram1773_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1773_run8_eq : (box17503_12_gram1773_run0.bind (run row17503Orientation.signs 8 0x9062923190a860a8a697927632a591a4869464507230213097a853a870a850a83254)) = box17503_12_gram1773_run8 := by decide +kernel

private def box17503_12_gram1773_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1773_run8.bind (run row17503Orientation.signs 8 0x9062923190a860a8a697927632a591a48694))).map Grid.toRows)
private def box17503_12_gram1773_run16 : Option (Grid 11) := box17503_12_gram1773_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1773_run16_eq : (box17503_12_gram1773_run8.bind (run row17503Orientation.signs 8 0x9062923190a860a8a697927632a591a48694)) = box17503_12_gram1773_run16 := by decide +kernel

private def box17503_12_gram1773_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1773_run16.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_12_gram1773_run24 : Option (Grid 11) := box17503_12_gram1773_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1773_run24_eq : (box17503_12_gram1773_run16.bind (run row17503Orientation.signs 1 0x9062)) = box17503_12_gram1773_run24 := by decide +kernel

private theorem box17503_12_gram1773_run : box17503_12_gram1772_left.bind (run row17503Orientation.signs 25 0x9062923190a860a8a697927632a591a4869464507230213097a853a870a850a8325487a184a1a981a3814381a08140818031) = box17503_12_gram1773_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9062923190a860a8a697927632a591a4869464507230213097a853a870a850a8325487a184a1a981a3814381a08140818031 box17503_12_gram1773_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9062923190a860a8a697927632a591a4869464507230213097a853a870a850a83254 box17503_12_gram1773_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9062923190a860a8a697927632a591a48694 box17503_12_gram1773_run16_eq (box17503_12_gram1773_run24_eq)))

def box17503_12_gram1773 : Tree 11 := .close 25 0x9062923190a860a8a697927632a591a4869464507230213097a853a870a850a8325487a184a1a981a3814381a08140818031
private theorem box17503_12_gram1773_checked : box17503_12_gram1773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1772_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1773_run (by decide +kernel)

private def box17503_12_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1772_right.bind (run row17503Orientation.signs 8 0x8490906292313240213091a890a83254605454a165714251a9414031213053a871a851a850a84398619491843254918384a1a3814381a08180316450))).map Grid.toRows)
private def box17503_12_gram1774_run0 : Option (Grid 11) := box17503_12_gram1774_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1774_run0_eq : (box17503_12_gram1772_right.bind (run row17503Orientation.signs 8 0x8490906292313240213091a890a83254605454a165714251a9414031213053a871a851a850a84398619491843254918384a1a3814381a08180316450)) = box17503_12_gram1774_run0 := by decide +kernel

private def box17503_12_gram1774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1774_run0.bind (run row17503Orientation.signs 8 0x8490906292313240213091a890a83254605454a165714251a9414031213053a871a851a850a8439861949184))).map Grid.toRows)
private def box17503_12_gram1774_run8 : Option (Grid 11) := box17503_12_gram1774_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1774_run8_eq : (box17503_12_gram1774_run0.bind (run row17503Orientation.signs 8 0x8490906292313240213091a890a83254605454a165714251a9414031213053a871a851a850a8439861949184)) = box17503_12_gram1774_run8 := by decide +kernel

private def box17503_12_gram1774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1774_run8.bind (run row17503Orientation.signs 8 0x8490906292313240213091a890a83254605454a165714251a9414031))).map Grid.toRows)
private def box17503_12_gram1774_run16 : Option (Grid 11) := box17503_12_gram1774_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1774_run16_eq : (box17503_12_gram1774_run8.bind (run row17503Orientation.signs 8 0x8490906292313240213091a890a83254605454a165714251a9414031)) = box17503_12_gram1774_run16 := by decide +kernel

private def box17503_12_gram1774_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1774_run16.bind (run row17503Orientation.signs 6 0x8490906292313240213091a8))).map Grid.toRows)
private def box17503_12_gram1774_run24 : Option (Grid 11) := box17503_12_gram1774_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1774_run24_eq : (box17503_12_gram1774_run16.bind (run row17503Orientation.signs 6 0x8490906292313240213091a8)) = box17503_12_gram1774_run24 := by decide +kernel

private theorem box17503_12_gram1774_run : box17503_12_gram1772_right.bind (run row17503Orientation.signs 30 0x8490906292313240213091a890a83254605454a165714251a9414031213053a871a851a850a84398619491843254918384a1a3814381a08180316450) = box17503_12_gram1774_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8490906292313240213091a890a83254605454a165714251a9414031213053a871a851a850a84398619491843254918384a1a3814381a08180316450 box17503_12_gram1774_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8490906292313240213091a890a83254605454a165714251a9414031213053a871a851a850a8439861949184 box17503_12_gram1774_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8490906292313240213091a890a83254605454a165714251a9414031 box17503_12_gram1774_run16_eq (box17503_12_gram1774_run24_eq)))

def box17503_12_gram1774 : Tree 11 := .close 30 0x8490906292313240213091a890a83254605454a165714251a9414031213053a871a851a850a84398619491843254918384a1a3814381a08180316450
private theorem box17503_12_gram1774_checked : box17503_12_gram1774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1772_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1774_run (by decide +kernel)

def box17503_12_gram1772 : Tree 11 := .split 55 0x93a86571a94191a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94191a861949183645093a86571a941619464506571619491834251645093a854a193816571a371a941403175a853a871a851a8439851a46194918487a184a1a381 1 8 (187740317091245) box17503_12_gram1773 box17503_12_gram1774
private theorem box17503_12_gram1772_checked : box17503_12_gram1772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1770_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1772_run box17503_12_gram1772_left_eq box17503_12_gram1772_right_eq box17503_12_gram1773_checked box17503_12_gram1774_checked

def box17503_12_gram1770 : Tree 11 := .split 14 0x91839381903187a5918375a1938151a850a8a2859184918384a1a081 1 10 (112815980040712) box17503_12_gram1771 box17503_12_gram1772
private theorem box17503_12_gram1770_checked : box17503_12_gram1770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1756_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1770_run box17503_12_gram1770_left_eq box17503_12_gram1770_right_eq box17503_12_gram1771_checked box17503_12_gram1772_checked

def box17503_12_gram1756 : Tree 11 := .split 6 0x4381a08384a1a38184318031 8 10 (-13398837472053) box17503_12_gram1757 box17503_12_gram1770
theorem box17503_12_gram1756_checked : box17503_12_gram1756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1746_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1756_run box17503_12_gram1756_left_eq box17503_12_gram1756_right_eq box17503_12_gram1757_checked box17503_12_gram1770_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
