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
private theorem box17503_15_gram680_run : box17503_15_gram679_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram679_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram679_left

private def box17503_15_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram679_left 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram680_left : Option (Grid 11) := box17503_15_gram680_leftRows.map Grid.ofRows
private theorem box17503_15_gram680_left_eq : splitChild? row17503Orientation.signs box17503_15_gram679_left 0 0 8 10 (-90587810997658) false = box17503_15_gram680_left := by decide +kernel

private def box17503_15_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram679_left 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram680_right : Option (Grid 11) := box17503_15_gram680_rightRows.map Grid.ofRows
private theorem box17503_15_gram680_right_eq : splitChild? row17503Orientation.signs box17503_15_gram679_left 0 0 8 10 (-90587810997658) true = box17503_15_gram680_right := by decide +kernel

private def box17503_15_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram680_left.bind (run row17503Orientation.signs 4 0xa0414031438191a8))).map Grid.toRows)
private def box17503_15_gram681_run0 : Option (Grid 11) := box17503_15_gram681_run0Rows.map Grid.ofRows
private theorem box17503_15_gram681_run0_eq : (box17503_15_gram680_left.bind (run row17503Orientation.signs 4 0xa0414031438191a8)) = box17503_15_gram681_run0 := by decide +kernel

private theorem box17503_15_gram681_run : box17503_15_gram680_left.bind (run row17503Orientation.signs 4 0xa0414031438191a8) = box17503_15_gram681_run0 :=
  box17503_15_gram681_run0_eq

private def box17503_15_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram681_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram681_left : Option (Grid 11) := box17503_15_gram681_leftRows.map Grid.ofRows
private theorem box17503_15_gram681_left_eq : splitChild? row17503Orientation.signs box17503_15_gram681_run0 0 0 1 8 (189161105121101) false = box17503_15_gram681_left := by decide +kernel

private def box17503_15_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram681_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram681_right : Option (Grid 11) := box17503_15_gram681_rightRows.map Grid.ofRows
private theorem box17503_15_gram681_right_eq : splitChild? row17503Orientation.signs box17503_15_gram681_run0 0 0 1 8 (189161105121101) true = box17503_15_gram681_right := by decide +kernel

private def box17503_15_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram681_left.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a182a0a98082a593849084904375a154a190a14381a251a9419031215053a851a850a89384918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram682_run0 : Option (Grid 11) := box17503_15_gram682_run0Rows.map Grid.ofRows
private theorem box17503_15_gram682_run0_eq : (box17503_15_gram681_left.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a182a0a98082a593849084904375a154a190a14381a251a9419031215053a851a850a89384918484a140a1a381a0818031)) = box17503_15_gram682_run0 := by decide +kernel

private def box17503_15_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram682_run0.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a182a0a98082a593849084904375a154a190a14381a251a9419031215053a851a8))).map Grid.toRows)
private def box17503_15_gram682_run8 : Option (Grid 11) := box17503_15_gram682_run8Rows.map Grid.ofRows
private theorem box17503_15_gram682_run8_eq : (box17503_15_gram682_run0.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a182a0a98082a593849084904375a154a190a14381a251a9419031215053a851a8)) = box17503_15_gram682_run8 := by decide +kernel

private def box17503_15_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram682_run8.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a182a0a98082a593849084904375a154a1))).map Grid.toRows)
private def box17503_15_gram682_run16 : Option (Grid 11) := box17503_15_gram682_run16Rows.map Grid.ofRows
private theorem box17503_15_gram682_run16_eq : (box17503_15_gram682_run8.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a182a0a98082a593849084904375a154a1)) = box17503_15_gram682_run16 := by decide +kernel

private def box17503_15_gram682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram682_run16.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a1))).map Grid.toRows)
private def box17503_15_gram682_run24 : Option (Grid 11) := box17503_15_gram682_run24Rows.map Grid.ofRows
private theorem box17503_15_gram682_run24_eq : (box17503_15_gram682_run16.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a1)) = box17503_15_gram682_run24 := by decide +kernel

private def box17503_15_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram682_run24.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a0))).map Grid.toRows)
private def box17503_15_gram682_run32 : Option (Grid 11) := box17503_15_gram682_run32Rows.map Grid.ofRows
private theorem box17503_15_gram682_run32_eq : (box17503_15_gram682_run24.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a0)) = box17503_15_gram682_run32 := by decide +kernel

private def box17503_15_gram682_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram682_run32.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a9807296))).map Grid.toRows)
private def box17503_15_gram682_run40 : Option (Grid 11) := box17503_15_gram682_run40Rows.map Grid.ofRows
private theorem box17503_15_gram682_run40_eq : (box17503_15_gram682_run32.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a9807296)) = box17503_15_gram682_run40 := by decide +kernel

private def box17503_15_gram682_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram682_run40.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276))).map Grid.toRows)
private def box17503_15_gram682_run48 : Option (Grid 11) := box17503_15_gram682_run48Rows.map Grid.ofRows
private theorem box17503_15_gram682_run48_eq : (box17503_15_gram682_run40.bind (run row17503Orientation.signs 8 0x92858294429392a142a19381a94121a0321042989276)) = box17503_15_gram682_run48 := by decide +kernel

private def box17503_15_gram682_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram682_run48.bind (run row17503Orientation.signs 3 0x928582944293))).map Grid.toRows)
private def box17503_15_gram682_run56 : Option (Grid 11) := box17503_15_gram682_run56Rows.map Grid.ofRows
private theorem box17503_15_gram682_run56_eq : (box17503_15_gram682_run48.bind (run row17503Orientation.signs 3 0x928582944293)) = box17503_15_gram682_run56 := by decide +kernel

private theorem box17503_15_gram682_run : box17503_15_gram681_left.bind (run row17503Orientation.signs 59 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a182a0a98082a593849084904375a154a190a14381a251a9419031215053a851a850a89384918484a140a1a381a0818031) = box17503_15_gram682_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a182a0a98082a593849084904375a154a190a14381a251a9419031215053a851a850a89384918484a140a1a381a0818031 box17503_15_gram682_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a182a0a98082a593849084904375a154a190a14381a251a9419031215053a851a8 box17503_15_gram682_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a182a0a98082a593849084904375a154a1 box17503_15_gram682_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a1 box17503_15_gram682_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a0 box17503_15_gram682_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a9807296 box17503_15_gram682_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x92858294429392a142a19381a94121a0321042989276 box17503_15_gram682_run48_eq (box17503_15_gram682_run56_eq)))))))

def box17503_15_gram682 : Tree 11 := .close 59 0x92858294429392a142a19381a94121a0321042989276a28591a297a1725182a021a0a98072969276a285905292a17251425182a021a09276a285725182a021a0a285954397a182a0a98082a593849084904375a154a190a14381a251a9419031215053a851a850a89384918484a140a1a381a0818031
private theorem box17503_15_gram682_checked : box17503_15_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram681_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram682_run (by decide +kernel)

private def box17503_15_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram681_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram683_run0 : Option (Grid 11) := box17503_15_gram683_run0Rows.map Grid.ofRows
private theorem box17503_15_gram683_run0_eq : (box17503_15_gram681_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram683_run0 := by decide +kernel

private theorem box17503_15_gram683_run : box17503_15_gram681_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram683_run0 :=
  box17503_15_gram683_run0_eq

private def box17503_15_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram683_run0 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram683_left : Option (Grid 11) := box17503_15_gram683_leftRows.map Grid.ofRows
private theorem box17503_15_gram683_left_eq : splitChild? row17503Orientation.signs box17503_15_gram683_run0 0 0 1 10 (84448490776068) false = box17503_15_gram683_left := by decide +kernel

private def box17503_15_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram683_run0 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram683_right : Option (Grid 11) := box17503_15_gram683_rightRows.map Grid.ofRows
private theorem box17503_15_gram683_right_eq : splitChild? row17503Orientation.signs box17503_15_gram683_run0 0 0 1 10 (84448490776068) true = box17503_15_gram683_right := by decide +kernel

private def box17503_15_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram683_left.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a2517251425121a09276a251725121a0938497a175a154a14381a251a941215051a850a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram684_run0 : Option (Grid 11) := box17503_15_gram684_run0Rows.map Grid.ofRows
private theorem box17503_15_gram684_run0_eq : (box17503_15_gram683_left.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a2517251425121a09276a251725121a0938497a175a154a14381a251a941215051a850a8918484a1a081)) = box17503_15_gram684_run0 := by decide +kernel

private def box17503_15_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram684_run0.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a2517251425121a09276a251725121a0938497a175a154a14381))).map Grid.toRows)
private def box17503_15_gram684_run8 : Option (Grid 11) := box17503_15_gram684_run8Rows.map Grid.ofRows
private theorem box17503_15_gram684_run8_eq : (box17503_15_gram684_run0.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a2517251425121a09276a251725121a0938497a175a154a14381)) = box17503_15_gram684_run8 := by decide +kernel

private def box17503_15_gram684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram684_run8.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a2517251425121a09276))).map Grid.toRows)
private def box17503_15_gram684_run16 : Option (Grid 11) := box17503_15_gram684_run16Rows.map Grid.ofRows
private theorem box17503_15_gram684_run16_eq : (box17503_15_gram684_run8.bind (run row17503Orientation.signs 8 0x321021a99276329492a142a1a2517251425121a09276)) = box17503_15_gram684_run16 := by decide +kernel

private def box17503_15_gram684_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram684_run16.bind (run row17503Orientation.signs 3 0x321021a99276))).map Grid.toRows)
private def box17503_15_gram684_run24 : Option (Grid 11) := box17503_15_gram684_run24Rows.map Grid.ofRows
private theorem box17503_15_gram684_run24_eq : (box17503_15_gram684_run16.bind (run row17503Orientation.signs 3 0x321021a99276)) = box17503_15_gram684_run24 := by decide +kernel

private theorem box17503_15_gram684_run : box17503_15_gram683_left.bind (run row17503Orientation.signs 27 0x321021a99276329492a142a1a2517251425121a09276a251725121a0938497a175a154a14381a251a941215051a850a8918484a1a081) = box17503_15_gram684_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321021a99276329492a142a1a2517251425121a09276a251725121a0938497a175a154a14381a251a941215051a850a8918484a1a081 box17503_15_gram684_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a99276329492a142a1a2517251425121a09276a251725121a0938497a175a154a14381 box17503_15_gram684_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a99276329492a142a1a2517251425121a09276 box17503_15_gram684_run16_eq (box17503_15_gram684_run24_eq)))

def box17503_15_gram684 : Tree 11 := .close 27 0x321021a99276329492a142a1a2517251425121a09276a251725121a0938497a175a154a14381a251a941215051a850a8918484a1a081
private theorem box17503_15_gram684_checked : box17503_15_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram683_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram684_run (by decide +kernel)

private def box17503_15_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram683_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a097a175a1a251a94191a851a851a4918484a1a081))).map Grid.toRows)
private def box17503_15_gram685_run0 : Option (Grid 11) := box17503_15_gram685_run0Rows.map Grid.ofRows
private theorem box17503_15_gram685_run0_eq : (box17503_15_gram683_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a097a175a1a251a94191a851a851a4918484a1a081)) = box17503_15_gram685_run0 := by decide +kernel

private def box17503_15_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram685_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a097a175a1))).map Grid.toRows)
private def box17503_15_gram685_run8 : Option (Grid 11) := box17503_15_gram685_run8Rows.map Grid.ofRows
private theorem box17503_15_gram685_run8_eq : (box17503_15_gram685_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a097a175a1)) = box17503_15_gram685_run8 := by decide +kernel

private theorem box17503_15_gram685_run : box17503_15_gram683_right.bind (run row17503Orientation.signs 16 0xa25121a0a25121a0a25121a097a175a1a251a94191a851a851a4918484a1a081) = box17503_15_gram685_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25121a0a25121a0a25121a097a175a1a251a94191a851a851a4918484a1a081 box17503_15_gram685_run0_eq (box17503_15_gram685_run8_eq)

private def box17503_15_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram685_run8 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram685_left : Option (Grid 11) := box17503_15_gram685_leftRows.map Grid.ofRows
private theorem box17503_15_gram685_left_eq : splitChild? row17503Orientation.signs box17503_15_gram685_run8 0 0 8 10 (-96727131219248) false = box17503_15_gram685_left := by decide +kernel

private def box17503_15_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram685_run8 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram685_right : Option (Grid 11) := box17503_15_gram685_rightRows.map Grid.ofRows
private theorem box17503_15_gram685_right_eq : splitChild? row17503Orientation.signs box17503_15_gram685_run8 0 0 8 10 (-96727131219248) true = box17503_15_gram685_right := by decide +kernel

private def box17503_15_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram685_left.bind (run row17503Orientation.signs 8 0x321021a9a2973297729692769384976297a192a14381a25172513251a94121a053a891a851a872969276918484a192a1a381a081a251725121a0))).map Grid.toRows)
private def box17503_15_gram686_run0 : Option (Grid 11) := box17503_15_gram686_run0Rows.map Grid.ofRows
private theorem box17503_15_gram686_run0_eq : (box17503_15_gram685_left.bind (run row17503Orientation.signs 8 0x321021a9a2973297729692769384976297a192a14381a25172513251a94121a053a891a851a872969276918484a192a1a381a081a251725121a0)) = box17503_15_gram686_run0 := by decide +kernel

private def box17503_15_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram686_run0.bind (run row17503Orientation.signs 8 0x321021a9a2973297729692769384976297a192a14381a25172513251a94121a053a891a851a872969276))).map Grid.toRows)
private def box17503_15_gram686_run8 : Option (Grid 11) := box17503_15_gram686_run8Rows.map Grid.ofRows
private theorem box17503_15_gram686_run8_eq : (box17503_15_gram686_run0.bind (run row17503Orientation.signs 8 0x321021a9a2973297729692769384976297a192a14381a25172513251a94121a053a891a851a872969276)) = box17503_15_gram686_run8 := by decide +kernel

private def box17503_15_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram686_run8.bind (run row17503Orientation.signs 8 0x321021a9a2973297729692769384976297a192a14381a2517251))).map Grid.toRows)
private def box17503_15_gram686_run16 : Option (Grid 11) := box17503_15_gram686_run16Rows.map Grid.ofRows
private theorem box17503_15_gram686_run16_eq : (box17503_15_gram686_run8.bind (run row17503Orientation.signs 8 0x321021a9a2973297729692769384976297a192a14381a2517251)) = box17503_15_gram686_run16 := by decide +kernel

private def box17503_15_gram686_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram686_run16.bind (run row17503Orientation.signs 5 0x321021a9a29732977296))).map Grid.toRows)
private def box17503_15_gram686_run24 : Option (Grid 11) := box17503_15_gram686_run24Rows.map Grid.ofRows
private theorem box17503_15_gram686_run24_eq : (box17503_15_gram686_run16.bind (run row17503Orientation.signs 5 0x321021a9a29732977296)) = box17503_15_gram686_run24 := by decide +kernel

private theorem box17503_15_gram686_run : box17503_15_gram685_left.bind (run row17503Orientation.signs 29 0x321021a9a2973297729692769384976297a192a14381a25172513251a94121a053a891a851a872969276918484a192a1a381a081a251725121a0) = box17503_15_gram686_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321021a9a2973297729692769384976297a192a14381a25172513251a94121a053a891a851a872969276918484a192a1a381a081a251725121a0 box17503_15_gram686_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321021a9a2973297729692769384976297a192a14381a25172513251a94121a053a891a851a872969276 box17503_15_gram686_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a9a2973297729692769384976297a192a14381a2517251 box17503_15_gram686_run16_eq (box17503_15_gram686_run24_eq)))

def box17503_15_gram686 : Tree 11 := .close 29 0x321021a9a2973297729692769384976297a192a14381a25172513251a94121a053a891a851a872969276918484a192a1a381a081a251725121a0
private theorem box17503_15_gram686_checked : box17503_15_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram685_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram686_run (by decide +kernel)

private def box17503_15_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram685_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a051a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram687_run0 : Option (Grid 11) := box17503_15_gram687_run0Rows.map Grid.ofRows
private theorem box17503_15_gram687_run0_eq : (box17503_15_gram685_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a051a8918484a1a081)) = box17503_15_gram687_run0 := by decide +kernel

private def box17503_15_gram687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram687_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_15_gram687_run8 : Option (Grid 11) := box17503_15_gram687_run8Rows.map Grid.ofRows
private theorem box17503_15_gram687_run8_eq : (box17503_15_gram687_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_15_gram687_run8 := by decide +kernel

private theorem box17503_15_gram687_run : box17503_15_gram685_right.bind (run row17503Orientation.signs 11 0x927697a192a1a2517251a94121a051a8918484a1a081) = box17503_15_gram687_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a1a2517251a94121a051a8918484a1a081 box17503_15_gram687_run0_eq (box17503_15_gram687_run8_eq)

def box17503_15_gram687 : Tree 11 := .close 11 0x927697a192a1a2517251a94121a051a8918484a1a081
private theorem box17503_15_gram687_checked : box17503_15_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram685_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram687_run (by decide +kernel)

def box17503_15_gram685 : Tree 11 := .split 16 0xa25121a0a25121a0a25121a097a175a1a251a94191a851a851a4918484a1a081 8 10 (-96727131219248) box17503_15_gram686 box17503_15_gram687
private theorem box17503_15_gram685_checked : box17503_15_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram683_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram685_run box17503_15_gram685_left_eq box17503_15_gram685_right_eq box17503_15_gram686_checked box17503_15_gram687_checked

def box17503_15_gram683 : Tree 11 := .split 1 0x8031 1 10 (84448490776068) box17503_15_gram684 box17503_15_gram685
private theorem box17503_15_gram683_checked : box17503_15_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram681_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram683_run box17503_15_gram683_left_eq box17503_15_gram683_right_eq box17503_15_gram684_checked box17503_15_gram685_checked

def box17503_15_gram681 : Tree 11 := .split 4 0xa0414031438191a8 1 8 (189161105121101) box17503_15_gram682 box17503_15_gram683
private theorem box17503_15_gram681_checked : box17503_15_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram680_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram681_run box17503_15_gram681_left_eq box17503_15_gram681_right_eq box17503_15_gram682_checked box17503_15_gram683_checked

private def box17503_15_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram680_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_15_gram688_run0 : Option (Grid 11) := box17503_15_gram688_run0Rows.map Grid.ofRows
private theorem box17503_15_gram688_run0_eq : (box17503_15_gram680_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_15_gram688_run0 := by decide +kernel

private theorem box17503_15_gram688_run : box17503_15_gram680_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_15_gram688_run0 :=
  box17503_15_gram688_run0_eq

private def box17503_15_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram688_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram688_left : Option (Grid 11) := box17503_15_gram688_leftRows.map Grid.ofRows
private theorem box17503_15_gram688_left_eq : splitChild? row17503Orientation.signs box17503_15_gram688_run0 0 0 1 8 (189161105121101) false = box17503_15_gram688_left := by decide +kernel

private def box17503_15_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram688_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram688_right : Option (Grid 11) := box17503_15_gram688_rightRows.map Grid.ofRows
private theorem box17503_15_gram688_right_eq : splitChild? row17503Orientation.signs box17503_15_gram688_run0 0 0 1 8 (189161105121101) true = box17503_15_gram688_right := by decide +kernel

private def box17503_15_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram688_left.bind (run row17503Orientation.signs 6 0xa28582a0a25151a8a0818031))).map Grid.toRows)
private def box17503_15_gram689_run0 : Option (Grid 11) := box17503_15_gram689_run0Rows.map Grid.ofRows
private theorem box17503_15_gram689_run0_eq : (box17503_15_gram688_left.bind (run row17503Orientation.signs 6 0xa28582a0a25151a8a0818031)) = box17503_15_gram689_run0 := by decide +kernel

private theorem box17503_15_gram689_run : box17503_15_gram688_left.bind (run row17503Orientation.signs 6 0xa28582a0a25151a8a0818031) = box17503_15_gram689_run0 :=
  box17503_15_gram689_run0_eq

private def box17503_15_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram689_run0 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram689_left : Option (Grid 11) := box17503_15_gram689_leftRows.map Grid.ofRows
private theorem box17503_15_gram689_left_eq : splitChild? row17503Orientation.signs box17503_15_gram689_run0 0 0 1 10 (84448490776068) false = box17503_15_gram689_left := by decide +kernel

private def box17503_15_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram689_run0 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram689_right : Option (Grid 11) := box17503_15_gram689_rightRows.map Grid.ofRows
private theorem box17503_15_gram689_right_eq : splitChild? row17503Orientation.signs box17503_15_gram689_run0 0 0 1 10 (84448490776068) true = box17503_15_gram689_right := by decide +kernel

private def box17503_15_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram689_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0a285918475a184a182a0))).map Grid.toRows)
private def box17503_15_gram690_run0 : Option (Grid 11) := box17503_15_gram690_run0Rows.map Grid.ofRows
private theorem box17503_15_gram690_run0_eq : (box17503_15_gram689_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0a285918475a184a182a0)) = box17503_15_gram690_run0 := by decide +kernel

private def box17503_15_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram690_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_15_gram690_run8 : Option (Grid 11) := box17503_15_gram690_run8Rows.map Grid.ofRows
private theorem box17503_15_gram690_run8_eq : (box17503_15_gram690_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_15_gram690_run8 := by decide +kernel

private theorem box17503_15_gram690_run : box17503_15_gram689_left.bind (run row17503Orientation.signs 11 0x927697a192a1a981725121a0a285918475a184a182a0) = box17503_15_gram690_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a1a981725121a0a285918475a184a182a0 box17503_15_gram690_run0_eq (box17503_15_gram690_run8_eq)

def box17503_15_gram690 : Tree 11 := .close 11 0x927697a192a1a981725121a0a285918475a184a182a0
private theorem box17503_15_gram690_checked : box17503_15_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram689_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram690_run (by decide +kernel)

private def box17503_15_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram689_right.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a051a8a285918475a184a182a0))).map Grid.toRows)
private def box17503_15_gram691_run0 : Option (Grid 11) := box17503_15_gram691_run0Rows.map Grid.ofRows
private theorem box17503_15_gram691_run0_eq : (box17503_15_gram689_right.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a051a8a285918475a184a182a0)) = box17503_15_gram691_run0 := by decide +kernel

private def box17503_15_gram691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram691_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a981))).map Grid.toRows)
private def box17503_15_gram691_run8 : Option (Grid 11) := box17503_15_gram691_run8Rows.map Grid.ofRows
private theorem box17503_15_gram691_run8_eq : (box17503_15_gram691_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a981)) = box17503_15_gram691_run8 := by decide +kernel

private theorem box17503_15_gram691_run : box17503_15_gram689_right.bind (run row17503Orientation.signs 12 0x927697a192a1a981725121a051a8a285918475a184a182a0) = box17503_15_gram691_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a1a981725121a051a8a285918475a184a182a0 box17503_15_gram691_run0_eq (box17503_15_gram691_run8_eq)

def box17503_15_gram691 : Tree 11 := .close 12 0x927697a192a1a981725121a051a8a285918475a184a182a0
private theorem box17503_15_gram691_checked : box17503_15_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram689_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram691_run (by decide +kernel)

def box17503_15_gram689 : Tree 11 := .split 6 0xa28582a0a25151a8a0818031 1 10 (84448490776068) box17503_15_gram690 box17503_15_gram691
private theorem box17503_15_gram689_checked : box17503_15_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram688_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram689_run box17503_15_gram689_left_eq box17503_15_gram689_right_eq box17503_15_gram690_checked box17503_15_gram691_checked

private def box17503_15_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram688_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25191a851a8918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram692_run0 : Option (Grid 11) := box17503_15_gram692_run0Rows.map Grid.ofRows
private theorem box17503_15_gram692_run0_eq : (box17503_15_gram688_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25191a851a8918484a1a0818031)) = box17503_15_gram692_run0 := by decide +kernel

private def box17503_15_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram692_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_15_gram692_run8 : Option (Grid 11) := box17503_15_gram692_run8Rows.map Grid.ofRows
private theorem box17503_15_gram692_run8_eq : (box17503_15_gram692_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0)) = box17503_15_gram692_run8 := by decide +kernel

private def box17503_15_gram692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram692_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_15_gram692_run16 : Option (Grid 11) := box17503_15_gram692_run16Rows.map Grid.ofRows
private theorem box17503_15_gram692_run16_eq : (box17503_15_gram692_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0)) = box17503_15_gram692_run16 := by decide +kernel

private theorem box17503_15_gram692_run : box17503_15_gram688_right.bind (run row17503Orientation.signs 24 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25191a851a8918484a1a0818031) = box17503_15_gram692_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25191a851a8918484a1a0818031 box17503_15_gram692_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0 box17503_15_gram692_run8_eq (box17503_15_gram692_run16_eq))

private def box17503_15_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram692_run16 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram692_left : Option (Grid 11) := box17503_15_gram692_leftRows.map Grid.ofRows
private theorem box17503_15_gram692_left_eq : splitChild? row17503Orientation.signs box17503_15_gram692_run16 0 0 1 10 (84448490776068) false = box17503_15_gram692_left := by decide +kernel

private def box17503_15_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram692_run16 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram692_right : Option (Grid 11) := box17503_15_gram692_rightRows.map Grid.ofRows
private theorem box17503_15_gram692_right_eq : splitChild? row17503Orientation.signs box17503_15_gram692_run16 0 0 1 10 (84448490776068) true = box17503_15_gram692_right := by decide +kernel

private def box17503_15_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram692_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a175a184a192a1a081a2517251a941))).map Grid.toRows)
private def box17503_15_gram693_run0 : Option (Grid 11) := box17503_15_gram693_run0Rows.map Grid.ofRows
private theorem box17503_15_gram693_run0_eq : (box17503_15_gram692_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a175a184a192a1a081a2517251a941)) = box17503_15_gram693_run0 := by decide +kernel

private def box17503_15_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram693_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a8729692769184))).map Grid.toRows)
private def box17503_15_gram693_run8 : Option (Grid 11) := box17503_15_gram693_run8Rows.map Grid.ofRows
private theorem box17503_15_gram693_run8_eq : (box17503_15_gram693_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a8729692769184)) = box17503_15_gram693_run8 := by decide +kernel

private def box17503_15_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram693_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276976297a192a1))).map Grid.toRows)
private def box17503_15_gram693_run16 : Option (Grid 11) := box17503_15_gram693_run16Rows.map Grid.ofRows
private theorem box17503_15_gram693_run16_eq : (box17503_15_gram693_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276976297a192a1)) = box17503_15_gram693_run16 := by decide +kernel

private theorem box17503_15_gram693_run : box17503_15_gram692_left.bind (run row17503Orientation.signs 23 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a175a184a192a1a081a2517251a941) = box17503_15_gram693_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a175a184a192a1a081a2517251a941 box17503_15_gram693_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276976297a192a1a2517251a94121a051a8729692769184 box17503_15_gram693_run8_eq (box17503_15_gram693_run16_eq))

def box17503_15_gram693 : Tree 11 := .close 23 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a175a184a192a1a081a2517251a941
private theorem box17503_15_gram693_checked : box17503_15_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram692_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram693_run (by decide +kernel)

private def box17503_15_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram692_right.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a2517251a94121a091a851a850a8918484a1a081a25121a0))).map Grid.toRows)
private def box17503_15_gram694_run0 : Option (Grid 11) := box17503_15_gram694_run0Rows.map Grid.ofRows
private theorem box17503_15_gram694_run0_eq : (box17503_15_gram692_right.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a2517251a94121a091a851a850a8918484a1a081a25121a0)) = box17503_15_gram694_run0 := by decide +kernel

private def box17503_15_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram694_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a2517251a94121a0))).map Grid.toRows)
private def box17503_15_gram694_run8 : Option (Grid 11) := box17503_15_gram694_run8Rows.map Grid.ofRows
private theorem box17503_15_gram694_run8_eq : (box17503_15_gram694_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a2517251a94121a0)) = box17503_15_gram694_run8 := by decide +kernel

private def box17503_15_gram694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram694_run8.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_15_gram694_run16 : Option (Grid 11) := box17503_15_gram694_run16Rows.map Grid.ofRows
private theorem box17503_15_gram694_run16_eq : (box17503_15_gram694_run8.bind (run row17503Orientation.signs 1 0x8051)) = box17503_15_gram694_run16 := by decide +kernel

private theorem box17503_15_gram694_run : box17503_15_gram692_right.bind (run row17503Orientation.signs 17 0x8051512021a9927697a1a2517251a94121a091a851a850a8918484a1a081a25121a0) = box17503_15_gram694_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8051512021a9927697a1a2517251a94121a091a851a850a8918484a1a081a25121a0 box17503_15_gram694_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8051512021a9927697a1a2517251a94121a0 box17503_15_gram694_run8_eq (box17503_15_gram694_run16_eq))

def box17503_15_gram694 : Tree 11 := .close 17 0x8051512021a9927697a1a2517251a94121a091a851a850a8918484a1a081a25121a0
private theorem box17503_15_gram694_checked : box17503_15_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram692_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram694_run (by decide +kernel)

def box17503_15_gram692 : Tree 11 := .split 24 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a1a25191a851a8918484a1a0818031 1 10 (84448490776068) box17503_15_gram693 box17503_15_gram694
private theorem box17503_15_gram692_checked : box17503_15_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram688_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram692_run box17503_15_gram692_left_eq box17503_15_gram692_right_eq box17503_15_gram693_checked box17503_15_gram694_checked

def box17503_15_gram688 : Tree 11 := .split 2 0xa083a381 1 8 (189161105121101) box17503_15_gram689 box17503_15_gram692
private theorem box17503_15_gram688_checked : box17503_15_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram680_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram688_run box17503_15_gram688_left_eq box17503_15_gram688_right_eq box17503_15_gram689_checked box17503_15_gram692_checked

def box17503_15_gram680 : Tree 11 := .split 0 0x0 8 10 (-90587810997658) box17503_15_gram681 box17503_15_gram688
theorem box17503_15_gram680_checked : box17503_15_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram679_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram680_run box17503_15_gram680_left_eq box17503_15_gram680_right_eq box17503_15_gram681_checked box17503_15_gram688_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
