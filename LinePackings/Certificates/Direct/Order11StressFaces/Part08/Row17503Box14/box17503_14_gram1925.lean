module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1899_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_14_gram1925_run0 : Option (Grid 11) := box17503_14_gram1925_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1925_run0_eq : (box17503_14_gram1899_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_14_gram1925_run0 := by decide +kernel

private theorem box17503_14_gram1925_run : box17503_14_gram1899_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_14_gram1925_run0 :=
  box17503_14_gram1925_run0_eq

private def box17503_14_gram1925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1925_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram1925_left : Option (Grid 11) := box17503_14_gram1925_leftRows.map Grid.ofRows
private theorem box17503_14_gram1925_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1925_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram1925_left := by decide +kernel

private def box17503_14_gram1925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1925_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram1925_right : Option (Grid 11) := box17503_14_gram1925_rightRows.map Grid.ofRows
private theorem box17503_14_gram1925_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1925_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram1925_right := by decide +kernel

private theorem box17503_14_gram1926_run : box17503_14_gram1925_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1925_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1925_left

private def box17503_14_gram1926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1925_left 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1926_left : Option (Grid 11) := box17503_14_gram1926_leftRows.map Grid.ofRows
private theorem box17503_14_gram1926_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1925_left 0 0 1 8 (188687280159868) false = box17503_14_gram1926_left := by decide +kernel

private def box17503_14_gram1926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1925_left 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1926_right : Option (Grid 11) := box17503_14_gram1926_rightRows.map Grid.ofRows
private theorem box17503_14_gram1926_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1925_left 0 0 1 8 (188687280159868) true = box17503_14_gram1926_right := by decide +kernel

private def box17503_14_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1926_left.bind (run row17503Orientation.signs 8 0x938191839031918487a384a1a38193818031))).map Grid.toRows)
private def box17503_14_gram1927_run0 : Option (Grid 11) := box17503_14_gram1927_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1927_run0_eq : (box17503_14_gram1926_left.bind (run row17503Orientation.signs 8 0x938191839031918487a384a1a38193818031)) = box17503_14_gram1927_run0 := by decide +kernel

private def box17503_14_gram1927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1927_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_14_gram1927_run8 : Option (Grid 11) := box17503_14_gram1927_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1927_run8_eq : (box17503_14_gram1927_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_14_gram1927_run8 := by decide +kernel

private theorem box17503_14_gram1927_run : box17503_14_gram1926_left.bind (run row17503Orientation.signs 9 0x938191839031918487a384a1a38193818031) = box17503_14_gram1927_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x938191839031918487a384a1a38193818031 box17503_14_gram1927_run0_eq (box17503_14_gram1927_run8_eq)

private def box17503_14_gram1927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1927_run8 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1927_left : Option (Grid 11) := box17503_14_gram1927_leftRows.map Grid.ofRows
private theorem box17503_14_gram1927_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1927_run8 0 0 1 10 (120531725100087) false = box17503_14_gram1927_left := by decide +kernel

private def box17503_14_gram1927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1927_run8 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1927_right : Option (Grid 11) := box17503_14_gram1927_rightRows.map Grid.ofRows
private theorem box17503_14_gram1927_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1927_run8 0 0 1 10 (120531725100087) true = box17503_14_gram1927_right := by decide +kernel

private def box17503_14_gram1928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1927_left.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a875a154a14381a251a94153a851a870a89184918387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1928_run0 : Option (Grid 11) := box17503_14_gram1928_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1928_run0_eq : (box17503_14_gram1927_left.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a875a154a14381a251a94153a851a870a89184918387a184a140a1a381a081)) = box17503_14_gram1928_run0 := by decide +kernel

private def box17503_14_gram1928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1928_run0.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a875a154a14381a251a94153a851a8))).map Grid.toRows)
private def box17503_14_gram1928_run8 : Option (Grid 11) := box17503_14_gram1928_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1928_run8_eq : (box17503_14_gram1928_run0.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a875a154a14381a251a94153a851a8)) = box17503_14_gram1928_run8 := by decide +kernel

private def box17503_14_gram1928_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1928_run8.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0))).map Grid.toRows)
private def box17503_14_gram1928_run16 : Option (Grid 11) := box17503_14_gram1928_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1928_run16_eq : (box17503_14_gram1928_run8.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0)) = box17503_14_gram1928_run16 := by decide +kernel

private def box17503_14_gram1928_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1928_run16.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a2859183))).map Grid.toRows)
private def box17503_14_gram1928_run24 : Option (Grid 11) := box17503_14_gram1928_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1928_run24_eq : (box17503_14_gram1928_run16.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a2859183)) = box17503_14_gram1928_run24 := by decide +kernel

private def box17503_14_gram1928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1928_run24.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a0))).map Grid.toRows)
private def box17503_14_gram1928_run32 : Option (Grid 11) := box17503_14_gram1928_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1928_run32_eq : (box17503_14_gram1928_run24.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a0)) = box17503_14_gram1928_run32 := by decide +kernel

private def box17503_14_gram1928_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1928_run32.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a07296))).map Grid.toRows)
private def box17503_14_gram1928_run40 : Option (Grid 11) := box17503_14_gram1928_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1928_run40_eq : (box17503_14_gram1928_run32.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a07296)) = box17503_14_gram1928_run40 := by decide +kernel

private def box17503_14_gram1928_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1928_run40.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285))).map Grid.toRows)
private def box17503_14_gram1928_run48 : Option (Grid 11) := box17503_14_gram1928_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1928_run48_eq : (box17503_14_gram1928_run40.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285)) = box17503_14_gram1928_run48 := by decide +kernel

private def box17503_14_gram1928_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1928_run48.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a2859285))).map Grid.toRows)
private def box17503_14_gram1928_run56 : Option (Grid 11) := box17503_14_gram1928_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1928_run56_eq : (box17503_14_gram1928_run48.bind (run row17503Orientation.signs 8 0x809490a2905250a140a1a271a041a94040989276a2859285)) = box17503_14_gram1928_run56 := by decide +kernel

private def box17503_14_gram1928_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1928_run56.bind (run row17503Orientation.signs 4 0x809490a2905250a1))).map Grid.toRows)
private def box17503_14_gram1928_run64 : Option (Grid 11) := box17503_14_gram1928_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1928_run64_eq : (box17503_14_gram1928_run56.bind (run row17503Orientation.signs 4 0x809490a2905250a1)) = box17503_14_gram1928_run64 := by decide +kernel

private theorem box17503_14_gram1928_run : box17503_14_gram1927_left.bind (run row17503Orientation.signs 68 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a875a154a14381a251a94153a851a870a89184918387a184a140a1a381a081) = box17503_14_gram1928_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a875a154a14381a251a94153a851a870a89184918387a184a140a1a381a081 box17503_14_gram1928_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a875a154a14381a251a94153a851a8 box17503_14_gram1928_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0 box17503_14_gram1928_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a2859183 box17503_14_gram1928_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a0 box17503_14_gram1928_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a07296 box17503_14_gram1928_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285 box17503_14_gram1928_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905250a140a1a271a041a94040989276a2859285 box17503_14_gram1928_run56_eq (box17503_14_gram1928_run64_eq))))))))

def box17503_14_gram1928 : Tree 11 := .close 68 0x809490a2905250a140a1a271a041a94040989276a28592859062725182a021a072969276a2859285607297a1a2717251a94182a021a072969276a28592859183954397a1725182a021a093a890a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a875a154a14381a251a94153a851a870a89184918387a184a140a1a381a081
private theorem box17503_14_gram1928_checked : box17503_14_gram1928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1927_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1928_run (by decide +kernel)

private def box17503_14_gram1929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1927_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a285a94382a093a854a14381a251a94153a851a8918384a1a381a081))).map Grid.toRows)
private def box17503_14_gram1929_run0 : Option (Grid 11) := box17503_14_gram1929_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1929_run0_eq : (box17503_14_gram1927_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a285a94382a093a854a14381a251a94153a851a8918384a1a381a081)) = box17503_14_gram1929_run0 := by decide +kernel

private def box17503_14_gram1929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1929_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a285a94382a093a854a14381))).map Grid.toRows)
private def box17503_14_gram1929_run8 : Option (Grid 11) := box17503_14_gram1929_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1929_run8_eq : (box17503_14_gram1929_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a285a94382a093a854a14381)) = box17503_14_gram1929_run8 := by decide +kernel

private def box17503_14_gram1929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1929_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram1929_run16 : Option (Grid 11) := box17503_14_gram1929_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1929_run16_eq : (box17503_14_gram1929_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_14_gram1929_run16 := by decide +kernel

private def box17503_14_gram1929_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1929_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram1929_run24 : Option (Grid 11) := box17503_14_gram1929_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1929_run24_eq : (box17503_14_gram1929_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram1929_run24 := by decide +kernel

private theorem box17503_14_gram1929_run : box17503_14_gram1927_right.bind (run row17503Orientation.signs 25 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a285a94382a093a854a14381a251a94153a851a8918384a1a381a081) = box17503_14_gram1929_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a285a94382a093a854a14381a251a94153a851a8918384a1a381a081 box17503_14_gram1929_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a285a94382a093a854a14381 box17503_14_gram1929_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_14_gram1929_run16_eq (box17503_14_gram1929_run24_eq)))

private def box17503_14_gram1929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1929_run24 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram1929_left : Option (Grid 11) := box17503_14_gram1929_leftRows.map Grid.ofRows
private theorem box17503_14_gram1929_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1929_run24 0 0 8 10 (-46561892958370) false = box17503_14_gram1929_left := by decide +kernel

private def box17503_14_gram1929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1929_run24 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram1929_right : Option (Grid 11) := box17503_14_gram1929_rightRows.map Grid.ofRows
private theorem box17503_14_gram1929_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1929_run24 0 0 8 10 (-46561892958370) true = box17503_14_gram1929_right := by decide +kernel

private def box17503_14_gram1930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1929_left.bind (run row17503Orientation.signs 8 0x905290a150a1a04140989285a9439543905254a192a182a021a095a893a853a851a850a8a28591849183a943954384a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1930_run0 : Option (Grid 11) := box17503_14_gram1930_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1930_run0_eq : (box17503_14_gram1929_left.bind (run row17503Orientation.signs 8 0x905290a150a1a04140989285a9439543905254a192a182a021a095a893a853a851a850a8a28591849183a943954384a1a381a08182a0)) = box17503_14_gram1930_run0 := by decide +kernel

private def box17503_14_gram1930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1930_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a04140989285a9439543905254a192a182a021a095a893a853a851a850a8a285))).map Grid.toRows)
private def box17503_14_gram1930_run8 : Option (Grid 11) := box17503_14_gram1930_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1930_run8_eq : (box17503_14_gram1930_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a04140989285a9439543905254a192a182a021a095a893a853a851a850a8a285)) = box17503_14_gram1930_run8 := by decide +kernel

private def box17503_14_gram1930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1930_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a04140989285a9439543905254a192a1))).map Grid.toRows)
private def box17503_14_gram1930_run16 : Option (Grid 11) := box17503_14_gram1930_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1930_run16_eq : (box17503_14_gram1930_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a04140989285a9439543905254a192a1)) = box17503_14_gram1930_run16 := by decide +kernel

private def box17503_14_gram1930_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1930_run16.bind (run row17503Orientation.signs 3 0x905290a150a1))).map Grid.toRows)
private def box17503_14_gram1930_run24 : Option (Grid 11) := box17503_14_gram1930_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1930_run24_eq : (box17503_14_gram1930_run16.bind (run row17503Orientation.signs 3 0x905290a150a1)) = box17503_14_gram1930_run24 := by decide +kernel

private theorem box17503_14_gram1930_run : box17503_14_gram1929_left.bind (run row17503Orientation.signs 27 0x905290a150a1a04140989285a9439543905254a192a182a021a095a893a853a851a850a8a28591849183a943954384a1a381a08182a0) = box17503_14_gram1930_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905290a150a1a04140989285a9439543905254a192a182a021a095a893a853a851a850a8a28591849183a943954384a1a381a08182a0 box17503_14_gram1930_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905290a150a1a04140989285a9439543905254a192a182a021a095a893a853a851a850a8a285 box17503_14_gram1930_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905290a150a1a04140989285a9439543905254a192a1 box17503_14_gram1930_run16_eq (box17503_14_gram1930_run24_eq)))

def box17503_14_gram1930 : Tree 11 := .close 27 0x905290a150a1a04140989285a9439543905254a192a182a021a095a893a853a851a850a8a28591849183a943954384a1a381a08182a0
private theorem box17503_14_gram1930_checked : box17503_14_gram1930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1929_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1930_run (by decide +kernel)

private def box17503_14_gram1931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1929_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980409892859183905282a095a851a850a8a28592859184a943954384a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1931_run0 : Option (Grid 11) := box17503_14_gram1931_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1931_run0_eq : (box17503_14_gram1929_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980409892859183905282a095a851a850a8a28592859184a943954384a1a381a08182a0)) = box17503_14_gram1931_run0 := by decide +kernel

private def box17503_14_gram1931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1931_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980409892859183905282a095a851a850a8a285))).map Grid.toRows)
private def box17503_14_gram1931_run8 : Option (Grid 11) := box17503_14_gram1931_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1931_run8_eq : (box17503_14_gram1931_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980409892859183905282a095a851a850a8a285)) = box17503_14_gram1931_run8 := by decide +kernel

private def box17503_14_gram1931_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1931_run8.bind (run row17503Orientation.signs 6 0x905290a150a1a041a9804098))).map Grid.toRows)
private def box17503_14_gram1931_run16 : Option (Grid 11) := box17503_14_gram1931_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1931_run16_eq : (box17503_14_gram1931_run8.bind (run row17503Orientation.signs 6 0x905290a150a1a041a9804098)) = box17503_14_gram1931_run16 := by decide +kernel

private theorem box17503_14_gram1931_run : box17503_14_gram1929_right.bind (run row17503Orientation.signs 22 0x905290a150a1a041a980409892859183905282a095a851a850a8a28592859184a943954384a1a381a08182a0) = box17503_14_gram1931_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905290a150a1a041a980409892859183905282a095a851a850a8a28592859184a943954384a1a381a08182a0 box17503_14_gram1931_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905290a150a1a041a980409892859183905282a095a851a850a8a285 box17503_14_gram1931_run8_eq (box17503_14_gram1931_run16_eq))

def box17503_14_gram1931 : Tree 11 := .close 22 0x905290a150a1a041a980409892859183905282a095a851a850a8a28592859184a943954384a1a381a08182a0
private theorem box17503_14_gram1931_checked : box17503_14_gram1931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1929_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1931_run (by decide +kernel)

def box17503_14_gram1929 : Tree 11 := .split 25 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a285a94382a093a854a14381a251a94153a851a8918384a1a381a081 8 10 (-46561892958370) box17503_14_gram1930 box17503_14_gram1931
private theorem box17503_14_gram1929_checked : box17503_14_gram1929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1927_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1929_run box17503_14_gram1929_left_eq box17503_14_gram1929_right_eq box17503_14_gram1930_checked box17503_14_gram1931_checked

def box17503_14_gram1927 : Tree 11 := .split 9 0x938191839031918487a384a1a38193818031 1 10 (120531725100087) box17503_14_gram1928 box17503_14_gram1929
private theorem box17503_14_gram1927_checked : box17503_14_gram1927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1926_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1927_run box17503_14_gram1927_left_eq box17503_14_gram1927_right_eq box17503_14_gram1928_checked box17503_14_gram1929_checked

private def box17503_14_gram1932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1926_right.bind (run row17503Orientation.signs 6 0x938191a890a440a1a0818031))).map Grid.toRows)
private def box17503_14_gram1932_run0 : Option (Grid 11) := box17503_14_gram1932_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1932_run0_eq : (box17503_14_gram1926_right.bind (run row17503Orientation.signs 6 0x938191a890a440a1a0818031)) = box17503_14_gram1932_run0 := by decide +kernel

private theorem box17503_14_gram1932_run : box17503_14_gram1926_right.bind (run row17503Orientation.signs 6 0x938191a890a440a1a0818031) = box17503_14_gram1932_run0 :=
  box17503_14_gram1932_run0_eq

private def box17503_14_gram1932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1932_run0 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1932_left : Option (Grid 11) := box17503_14_gram1932_leftRows.map Grid.ofRows
private theorem box17503_14_gram1932_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1932_run0 0 0 1 10 (120531725100087) false = box17503_14_gram1932_left := by decide +kernel

private def box17503_14_gram1932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1932_run0 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1932_right : Option (Grid 11) := box17503_14_gram1932_rightRows.map Grid.ofRows
private theorem box17503_14_gram1932_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1932_run0 0 0 1 10 (120531725100087) true = box17503_14_gram1932_right := by decide +kernel

private def box17503_14_gram1933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1932_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941918393a8a9419183954375a154a1438193a853a851a8918487a384a1a381a941))).map Grid.toRows)
private def box17503_14_gram1933_run0 : Option (Grid 11) := box17503_14_gram1933_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1933_run0_eq : (box17503_14_gram1932_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941918393a8a9419183954375a154a1438193a853a851a8918487a384a1a381a941)) = box17503_14_gram1933_run0 := by decide +kernel

private def box17503_14_gram1933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1933_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941918393a8a9419183954375a154a14381))).map Grid.toRows)
private def box17503_14_gram1933_run8 : Option (Grid 11) := box17503_14_gram1933_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1933_run8_eq : (box17503_14_gram1933_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941918393a8a9419183954375a154a14381)) = box17503_14_gram1933_run8 := by decide +kernel

private def box17503_14_gram1933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1933_run8.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941))).map Grid.toRows)
private def box17503_14_gram1933_run16 : Option (Grid 11) := box17503_14_gram1933_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1933_run16_eq : (box17503_14_gram1933_run8.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941)) = box17503_14_gram1933_run16 := by decide +kernel

private def box17503_14_gram1933_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1933_run16.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_14_gram1933_run24 : Option (Grid 11) := box17503_14_gram1933_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1933_run24_eq : (box17503_14_gram1933_run16.bind (run row17503Orientation.signs 1 0x9183)) = box17503_14_gram1933_run24 := by decide +kernel

private theorem box17503_14_gram1933_run : box17503_14_gram1932_left.bind (run row17503Orientation.signs 25 0x918393a8a941918393a8a941918393a8a941918393a8a9419183954375a154a1438193a853a851a8918487a384a1a381a941) = box17503_14_gram1933_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x918393a8a941918393a8a941918393a8a941918393a8a9419183954375a154a1438193a853a851a8918487a384a1a381a941 box17503_14_gram1933_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x918393a8a941918393a8a941918393a8a941918393a8a9419183954375a154a14381 box17503_14_gram1933_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a8a941918393a8a941918393a8a941 box17503_14_gram1933_run16_eq (box17503_14_gram1933_run24_eq)))

private def box17503_14_gram1933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1933_run24 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram1933_left : Option (Grid 11) := box17503_14_gram1933_leftRows.map Grid.ofRows
private theorem box17503_14_gram1933_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1933_run24 0 0 8 10 (-46561892958370) false = box17503_14_gram1933_left := by decide +kernel

private def box17503_14_gram1933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1933_run24 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram1933_right : Option (Grid 11) := box17503_14_gram1933_rightRows.map Grid.ofRows
private theorem box17503_14_gram1933_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1933_run24 0 0 8 10 (-46561892958370) true = box17503_14_gram1933_right := by decide +kernel

private def box17503_14_gram1934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1933_left.bind (run row17503Orientation.signs 8 0x905292a190a1a25121a0a94050a8927690a140a17251a04121a097a84098905275a192a1a251a941215095a851a850a8918487a184a1a081))).map Grid.toRows)
private def box17503_14_gram1934_run0 : Option (Grid 11) := box17503_14_gram1934_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1934_run0_eq : (box17503_14_gram1933_left.bind (run row17503Orientation.signs 8 0x905292a190a1a25121a0a94050a8927690a140a17251a04121a097a84098905275a192a1a251a941215095a851a850a8918487a184a1a081)) = box17503_14_gram1934_run0 := by decide +kernel

private def box17503_14_gram1934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1934_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a25121a0a94050a8927690a140a17251a04121a097a84098905275a192a1a251a941))).map Grid.toRows)
private def box17503_14_gram1934_run8 : Option (Grid 11) := box17503_14_gram1934_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1934_run8_eq : (box17503_14_gram1934_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a25121a0a94050a8927690a140a17251a04121a097a84098905275a192a1a251a941)) = box17503_14_gram1934_run8 := by decide +kernel

private def box17503_14_gram1934_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1934_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a25121a0a94050a8927690a140a17251a041))).map Grid.toRows)
private def box17503_14_gram1934_run16 : Option (Grid 11) := box17503_14_gram1934_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1934_run16_eq : (box17503_14_gram1934_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a25121a0a94050a8927690a140a17251a041)) = box17503_14_gram1934_run16 := by decide +kernel

private def box17503_14_gram1934_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1934_run16.bind (run row17503Orientation.signs 4 0x905292a190a1a251))).map Grid.toRows)
private def box17503_14_gram1934_run24 : Option (Grid 11) := box17503_14_gram1934_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1934_run24_eq : (box17503_14_gram1934_run16.bind (run row17503Orientation.signs 4 0x905292a190a1a251)) = box17503_14_gram1934_run24 := by decide +kernel

private theorem box17503_14_gram1934_run : box17503_14_gram1933_left.bind (run row17503Orientation.signs 28 0x905292a190a1a25121a0a94050a8927690a140a17251a04121a097a84098905275a192a1a251a941215095a851a850a8918487a184a1a081) = box17503_14_gram1934_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x905292a190a1a25121a0a94050a8927690a140a17251a04121a097a84098905275a192a1a251a941215095a851a850a8918487a184a1a081 box17503_14_gram1934_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x905292a190a1a25121a0a94050a8927690a140a17251a04121a097a84098905275a192a1a251a941 box17503_14_gram1934_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a190a1a25121a0a94050a8927690a140a17251a041 box17503_14_gram1934_run16_eq (box17503_14_gram1934_run24_eq)))

def box17503_14_gram1934 : Tree 11 := .close 28 0x905292a190a1a25121a0a94050a8927690a140a17251a04121a097a84098905275a192a1a251a941215095a851a850a8918487a184a1a081
private theorem box17503_14_gram1934_checked : box17503_14_gram1934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1933_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1934_run (by decide +kernel)

private def box17503_14_gram1935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1933_right.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a890a840989276905292a1a2517251a941215097a895a851a850a8918487a184a140a1a081a941))).map Grid.toRows)
private def box17503_14_gram1935_run0 : Option (Grid 11) := box17503_14_gram1935_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1935_run0_eq : (box17503_14_gram1933_right.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a890a840989276905292a1a2517251a941215097a895a851a850a8918487a184a140a1a081a941)) = box17503_14_gram1935_run0 := by decide +kernel

private def box17503_14_gram1935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1935_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a890a840989276905292a1a2517251a941215097a895a8))).map Grid.toRows)
private def box17503_14_gram1935_run8 : Option (Grid 11) := box17503_14_gram1935_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1935_run8_eq : (box17503_14_gram1935_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a890a840989276905292a1a2517251a941215097a895a8)) = box17503_14_gram1935_run8 := by decide +kernel

private def box17503_14_gram1935_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1935_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a890a840989276))).map Grid.toRows)
private def box17503_14_gram1935_run16 : Option (Grid 11) := box17503_14_gram1935_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1935_run16_eq : (box17503_14_gram1935_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a890a840989276)) = box17503_14_gram1935_run16 := by decide +kernel

private def box17503_14_gram1935_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1935_run16.bind (run row17503Orientation.signs 3 0x409880949052))).map Grid.toRows)
private def box17503_14_gram1935_run24 : Option (Grid 11) := box17503_14_gram1935_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1935_run24_eq : (box17503_14_gram1935_run16.bind (run row17503Orientation.signs 3 0x409880949052)) = box17503_14_gram1935_run24 := by decide +kernel

private theorem box17503_14_gram1935_run : box17503_14_gram1933_right.bind (run row17503Orientation.signs 27 0x40988094905250a140a1a041849095a890a840989276905292a1a2517251a941215097a895a851a850a8918487a184a140a1a081a941) = box17503_14_gram1935_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x40988094905250a140a1a041849095a890a840989276905292a1a2517251a941215097a895a851a850a8918487a184a140a1a081a941 box17503_14_gram1935_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x40988094905250a140a1a041849095a890a840989276905292a1a2517251a941215097a895a8 box17503_14_gram1935_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094905250a140a1a041849095a890a840989276 box17503_14_gram1935_run16_eq (box17503_14_gram1935_run24_eq)))

def box17503_14_gram1935 : Tree 11 := .close 27 0x40988094905250a140a1a041849095a890a840989276905292a1a2517251a941215097a895a851a850a8918487a184a140a1a081a941
private theorem box17503_14_gram1935_checked : box17503_14_gram1935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1933_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1935_run (by decide +kernel)

def box17503_14_gram1933 : Tree 11 := .split 25 0x918393a8a941918393a8a941918393a8a941918393a8a9419183954375a154a1438193a853a851a8918487a384a1a381a941 8 10 (-46561892958370) box17503_14_gram1934 box17503_14_gram1935
private theorem box17503_14_gram1933_checked : box17503_14_gram1933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1932_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1933_run box17503_14_gram1933_left_eq box17503_14_gram1933_right_eq box17503_14_gram1934_checked box17503_14_gram1935_checked

private def box17503_14_gram1936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1932_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a890a884a1a381a941))).map Grid.toRows)
private def box17503_14_gram1936_run0 : Option (Grid 11) := box17503_14_gram1936_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1936_run0_eq : (box17503_14_gram1932_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438193a853a851a890a884a1a381a941)) = box17503_14_gram1936_run0 := by decide +kernel

private def box17503_14_gram1936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1936_run0.bind (run row17503Orientation.signs 4 0x93a8a943954354a1))).map Grid.toRows)
private def box17503_14_gram1936_run8 : Option (Grid 11) := box17503_14_gram1936_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1936_run8_eq : (box17503_14_gram1936_run0.bind (run row17503Orientation.signs 4 0x93a8a943954354a1)) = box17503_14_gram1936_run8 := by decide +kernel

private theorem box17503_14_gram1936_run : box17503_14_gram1932_right.bind (run row17503Orientation.signs 12 0x93a8a943954354a1438193a853a851a890a884a1a381a941) = box17503_14_gram1936_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a943954354a1438193a853a851a890a884a1a381a941 box17503_14_gram1936_run0_eq (box17503_14_gram1936_run8_eq)

private def box17503_14_gram1936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1936_run8 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram1936_left : Option (Grid 11) := box17503_14_gram1936_leftRows.map Grid.ofRows
private theorem box17503_14_gram1936_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1936_run8 0 0 8 10 (-46561892958370) false = box17503_14_gram1936_left := by decide +kernel

private def box17503_14_gram1936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1936_run8 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram1936_right : Option (Grid 11) := box17503_14_gram1936_rightRows.map Grid.ofRows
private theorem box17503_14_gram1936_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1936_run8 0 0 8 10 (-46561892958370) true = box17503_14_gram1936_right := by decide +kernel

private def box17503_14_gram1937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1936_left.bind (run row17503Orientation.signs 8 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251a04121a0849095a84098a943905292a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1937_run0 : Option (Grid 11) := box17503_14_gram1937_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1937_run0_eq : (box17503_14_gram1936_left.bind (run row17503Orientation.signs 8 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251a04121a0849095a84098a943905292a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081)) = box17503_14_gram1937_run0 := by decide +kernel

private def box17503_14_gram1937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1937_run0.bind (run row17503Orientation.signs 8 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251a04121a0849095a84098a943905292a14381a2515031215095a893a853a891a8))).map Grid.toRows)
private def box17503_14_gram1937_run8 : Option (Grid 11) := box17503_14_gram1937_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1937_run8_eq : (box17503_14_gram1937_run0.bind (run row17503Orientation.signs 8 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251a04121a0849095a84098a943905292a14381a2515031215095a893a853a891a8)) = box17503_14_gram1937_run8 := by decide +kernel

private def box17503_14_gram1937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1937_run8.bind (run row17503Orientation.signs 8 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251a04121a0849095a84098a943905292a1))).map Grid.toRows)
private def box17503_14_gram1937_run16 : Option (Grid 11) := box17503_14_gram1937_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1937_run16_eq : (box17503_14_gram1937_run8.bind (run row17503Orientation.signs 8 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251a04121a0849095a84098a943905292a1)) = box17503_14_gram1937_run16 := by decide +kernel

private def box17503_14_gram1937_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1937_run16.bind (run row17503Orientation.signs 8 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251))).map Grid.toRows)
private def box17503_14_gram1937_run24 : Option (Grid 11) := box17503_14_gram1937_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1937_run24_eq : (box17503_14_gram1937_run16.bind (run row17503Orientation.signs 8 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251)) = box17503_14_gram1937_run24 := by decide +kernel

private def box17503_14_gram1937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1937_run24.bind (run row17503Orientation.signs 8 0x9084905292a150a1a251a941a04121a08490a980))).map Grid.toRows)
private def box17503_14_gram1937_run32 : Option (Grid 11) := box17503_14_gram1937_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1937_run32_eq : (box17503_14_gram1937_run24.bind (run row17503Orientation.signs 8 0x9084905292a150a1a251a941a04121a08490a980)) = box17503_14_gram1937_run32 := by decide +kernel

private def box17503_14_gram1937_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1937_run32.bind (run row17503Orientation.signs 2 0x90849052))).map Grid.toRows)
private def box17503_14_gram1937_run40 : Option (Grid 11) := box17503_14_gram1937_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1937_run40_eq : (box17503_14_gram1937_run32.bind (run row17503Orientation.signs 2 0x90849052)) = box17503_14_gram1937_run40 := by decide +kernel

private theorem box17503_14_gram1937_run : box17503_14_gram1936_left.bind (run row17503Orientation.signs 42 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251a04121a0849095a84098a943905292a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081) = box17503_14_gram1937_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251a04121a0849095a84098a943905292a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081 box17503_14_gram1937_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251a04121a0849095a84098a943905292a14381a2515031215095a893a853a891a8 box17503_14_gram1937_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251a04121a0849095a84098a943905292a1 box17503_14_gram1937_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251 box17503_14_gram1937_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9084905292a150a1a251a941a04121a08490a980 box17503_14_gram1937_run32_eq (box17503_14_gram1937_run40_eq)))))

def box17503_14_gram1937 : Tree 11 := .close 42 0x9084905292a150a1a251a941a04121a08490a98091809130409891849084905292a1a251a04121a0849095a84098a943905292a14381a2515031215095a893a853a891a851a850a89184a94384a140a1a381a081
private theorem box17503_14_gram1937_checked : box17503_14_gram1937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1936_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1937_run (by decide +kernel)

private def box17503_14_gram1938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1936_right.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a0418490a94091304098905292a1a251215095a851a850a891849084a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1938_run0 : Option (Grid 11) := box17503_14_gram1938_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1938_run0_eq : (box17503_14_gram1936_right.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a0418490a94091304098905292a1a251215095a851a850a891849084a94384a140a1a381a081)) = box17503_14_gram1938_run0 := by decide +kernel

private def box17503_14_gram1938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1938_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a0418490a94091304098905292a1a251215095a851a8))).map Grid.toRows)
private def box17503_14_gram1938_run8 : Option (Grid 11) := box17503_14_gram1938_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1938_run8_eq : (box17503_14_gram1938_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a0418490a94091304098905292a1a251215095a851a8)) = box17503_14_gram1938_run8 := by decide +kernel

private def box17503_14_gram1938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1938_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a0418490a940))).map Grid.toRows)
private def box17503_14_gram1938_run16 : Option (Grid 11) := box17503_14_gram1938_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1938_run16_eq : (box17503_14_gram1938_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a0418490a940)) = box17503_14_gram1938_run16 := by decide +kernel

private theorem box17503_14_gram1938_run : box17503_14_gram1936_right.bind (run row17503Orientation.signs 24 0x8094905292a150a140a1a0418490a94091304098905292a1a251215095a851a850a891849084a94384a140a1a381a081) = box17503_14_gram1938_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905292a150a140a1a0418490a94091304098905292a1a251215095a851a850a891849084a94384a140a1a381a081 box17503_14_gram1938_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292a150a140a1a0418490a94091304098905292a1a251215095a851a8 box17503_14_gram1938_run8_eq (box17503_14_gram1938_run16_eq))

def box17503_14_gram1938 : Tree 11 := .close 24 0x8094905292a150a140a1a0418490a94091304098905292a1a251215095a851a850a891849084a94384a140a1a381a081
private theorem box17503_14_gram1938_checked : box17503_14_gram1938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1936_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1938_run (by decide +kernel)

def box17503_14_gram1936 : Tree 11 := .split 12 0x93a8a943954354a1438193a853a851a890a884a1a381a941 8 10 (-46561892958370) box17503_14_gram1937 box17503_14_gram1938
private theorem box17503_14_gram1936_checked : box17503_14_gram1936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1932_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1936_run box17503_14_gram1936_left_eq box17503_14_gram1936_right_eq box17503_14_gram1937_checked box17503_14_gram1938_checked

def box17503_14_gram1932 : Tree 11 := .split 6 0x938191a890a440a1a0818031 1 10 (120531725100087) box17503_14_gram1933 box17503_14_gram1936
private theorem box17503_14_gram1932_checked : box17503_14_gram1932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1926_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1932_run box17503_14_gram1932_left_eq box17503_14_gram1932_right_eq box17503_14_gram1933_checked box17503_14_gram1936_checked

def box17503_14_gram1926 : Tree 11 := .split 0 0x0 1 8 (188687280159868) box17503_14_gram1927 box17503_14_gram1932
private theorem box17503_14_gram1926_checked : box17503_14_gram1926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1925_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1926_run box17503_14_gram1926_left_eq box17503_14_gram1926_right_eq box17503_14_gram1927_checked box17503_14_gram1932_checked

private def box17503_14_gram1939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1925_right.bind (run row17503Orientation.signs 3 0x87a575a151a8))).map Grid.toRows)
private def box17503_14_gram1939_run0 : Option (Grid 11) := box17503_14_gram1939_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1939_run0_eq : (box17503_14_gram1925_right.bind (run row17503Orientation.signs 3 0x87a575a151a8)) = box17503_14_gram1939_run0 := by decide +kernel

private theorem box17503_14_gram1939_run : box17503_14_gram1925_right.bind (run row17503Orientation.signs 3 0x87a575a151a8) = box17503_14_gram1939_run0 :=
  box17503_14_gram1939_run0_eq

private def box17503_14_gram1939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1939_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1939_left : Option (Grid 11) := box17503_14_gram1939_leftRows.map Grid.ofRows
private theorem box17503_14_gram1939_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1939_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1939_left := by decide +kernel

private def box17503_14_gram1939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1939_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1939_right : Option (Grid 11) := box17503_14_gram1939_rightRows.map Grid.ofRows
private theorem box17503_14_gram1939_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1939_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1939_right := by decide +kernel

private def box17503_14_gram1940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1939_left.bind (run row17503Orientation.signs 7 0x938190319184918387a184a18031))).map Grid.toRows)
private def box17503_14_gram1940_run0 : Option (Grid 11) := box17503_14_gram1940_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1940_run0_eq : (box17503_14_gram1939_left.bind (run row17503Orientation.signs 7 0x938190319184918387a184a18031)) = box17503_14_gram1940_run0 := by decide +kernel

private theorem box17503_14_gram1940_run : box17503_14_gram1939_left.bind (run row17503Orientation.signs 7 0x938190319184918387a184a18031) = box17503_14_gram1940_run0 :=
  box17503_14_gram1940_run0_eq

private def box17503_14_gram1940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1940_run0 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1940_left : Option (Grid 11) := box17503_14_gram1940_leftRows.map Grid.ofRows
private theorem box17503_14_gram1940_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1940_run0 0 0 1 10 (120531725100087) false = box17503_14_gram1940_left := by decide +kernel

private def box17503_14_gram1940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1940_run0 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1940_right : Option (Grid 11) := box17503_14_gram1940_rightRows.map Grid.ofRows
private theorem box17503_14_gram1940_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1940_run0 0 0 1 10 (120531725100087) true = box17503_14_gram1940_right := by decide +kernel

private def box17503_14_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1940_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a854a14381a94151a89184918387a184a1a381))).map Grid.toRows)
private def box17503_14_gram1941_run0 : Option (Grid 11) := box17503_14_gram1941_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1941_run0_eq : (box17503_14_gram1940_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a854a14381a94151a89184918387a184a1a381)) = box17503_14_gram1941_run0 := by decide +kernel

private def box17503_14_gram1941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1941_run0.bind (run row17503Orientation.signs 6 0x918393a8a941918393a854a1))).map Grid.toRows)
private def box17503_14_gram1941_run8 : Option (Grid 11) := box17503_14_gram1941_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1941_run8_eq : (box17503_14_gram1941_run0.bind (run row17503Orientation.signs 6 0x918393a8a941918393a854a1)) = box17503_14_gram1941_run8 := by decide +kernel

private theorem box17503_14_gram1941_run : box17503_14_gram1940_left.bind (run row17503Orientation.signs 14 0x918393a8a941918393a854a14381a94151a89184918387a184a1a381) = box17503_14_gram1941_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x918393a8a941918393a854a14381a94151a89184918387a184a1a381 box17503_14_gram1941_run0_eq (box17503_14_gram1941_run8_eq)

private def box17503_14_gram1941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1941_run8 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram1941_left : Option (Grid 11) := box17503_14_gram1941_leftRows.map Grid.ofRows
private theorem box17503_14_gram1941_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1941_run8 0 0 8 10 (-34233587601417) false = box17503_14_gram1941_left := by decide +kernel

private def box17503_14_gram1941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1941_run8 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram1941_right : Option (Grid 11) := box17503_14_gram1941_rightRows.map Grid.ofRows
private theorem box17503_14_gram1941_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1941_run8 0 0 8 10 (-34233587601417) true = box17503_14_gram1941_right := by decide +kernel

private def box17503_14_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1941_left.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a89276954354a14381a2517251a941215097a895a875a893a853a851a850a8918484a1a081a941))).map Grid.toRows)
private def box17503_14_gram1942_run0 : Option (Grid 11) := box17503_14_gram1942_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1942_run0_eq : (box17503_14_gram1941_left.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a89276954354a14381a2517251a941215097a895a875a893a853a851a850a8918484a1a081a941)) = box17503_14_gram1942_run0 := by decide +kernel

private def box17503_14_gram1942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1942_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a89276954354a14381a2517251a941215097a895a875a8))).map Grid.toRows)
private def box17503_14_gram1942_run8 : Option (Grid 11) := box17503_14_gram1942_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1942_run8_eq : (box17503_14_gram1942_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a89276954354a14381a2517251a941215097a895a875a8)) = box17503_14_gram1942_run8 := by decide +kernel

private def box17503_14_gram1942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1942_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a89276954354a1))).map Grid.toRows)
private def box17503_14_gram1942_run16 : Option (Grid 11) := box17503_14_gram1942_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1942_run16_eq : (box17503_14_gram1942_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a89276954354a1)) = box17503_14_gram1942_run16 := by decide +kernel

private def box17503_14_gram1942_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1942_run16.bind (run row17503Orientation.signs 3 0x905292a1a291))).map Grid.toRows)
private def box17503_14_gram1942_run24 : Option (Grid 11) := box17503_14_gram1942_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1942_run24_eq : (box17503_14_gram1942_run16.bind (run row17503Orientation.signs 3 0x905292a1a291)) = box17503_14_gram1942_run24 := by decide +kernel

private theorem box17503_14_gram1942_run : box17503_14_gram1941_left.bind (run row17503Orientation.signs 27 0x905292a1a291a2512130321021a990a89276954354a14381a2517251a941215097a895a875a893a853a851a850a8918484a1a081a941) = box17503_14_gram1942_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292a1a291a2512130321021a990a89276954354a14381a2517251a941215097a895a875a893a853a851a850a8918484a1a081a941 box17503_14_gram1942_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a291a2512130321021a990a89276954354a14381a2517251a941215097a895a875a8 box17503_14_gram1942_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a291a2512130321021a990a89276954354a1 box17503_14_gram1942_run16_eq (box17503_14_gram1942_run24_eq)))

def box17503_14_gram1942 : Tree 11 := .close 27 0x905292a1a291a2512130321021a990a89276954354a14381a2517251a941215097a895a875a893a853a851a850a8918484a1a081a941
private theorem box17503_14_gram1942_checked : box17503_14_gram1942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1941_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1942_run (by decide +kernel)

private def box17503_14_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1941_right.bind (run row17503Orientation.signs 8 0x841040989052927692a1a2517251213097a83254954375a154a14251a94195a893a853a851a850a8918487a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1943_run0 : Option (Grid 11) := box17503_14_gram1943_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1943_run0_eq : (box17503_14_gram1941_right.bind (run row17503Orientation.signs 8 0x841040989052927692a1a2517251213097a83254954375a154a14251a94195a893a853a851a850a8918487a184a140a1a381a081)) = box17503_14_gram1943_run0 := by decide +kernel

private def box17503_14_gram1943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1943_run0.bind (run row17503Orientation.signs 8 0x841040989052927692a1a2517251213097a83254954375a154a14251a94195a893a853a8))).map Grid.toRows)
private def box17503_14_gram1943_run8 : Option (Grid 11) := box17503_14_gram1943_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1943_run8_eq : (box17503_14_gram1943_run0.bind (run row17503Orientation.signs 8 0x841040989052927692a1a2517251213097a83254954375a154a14251a94195a893a853a8)) = box17503_14_gram1943_run8 := by decide +kernel

private def box17503_14_gram1943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1943_run8.bind (run row17503Orientation.signs 8 0x841040989052927692a1a2517251213097a83254))).map Grid.toRows)
private def box17503_14_gram1943_run16 : Option (Grid 11) := box17503_14_gram1943_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1943_run16_eq : (box17503_14_gram1943_run8.bind (run row17503Orientation.signs 8 0x841040989052927692a1a2517251213097a83254)) = box17503_14_gram1943_run16 := by decide +kernel

private def box17503_14_gram1943_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1943_run16.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_14_gram1943_run24 : Option (Grid 11) := box17503_14_gram1943_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1943_run24_eq : (box17503_14_gram1943_run16.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_14_gram1943_run24 := by decide +kernel

private theorem box17503_14_gram1943_run : box17503_14_gram1941_right.bind (run row17503Orientation.signs 26 0x841040989052927692a1a2517251213097a83254954375a154a14251a94195a893a853a851a850a8918487a184a140a1a381a081) = box17503_14_gram1943_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x841040989052927692a1a2517251213097a83254954375a154a14251a94195a893a853a851a850a8918487a184a140a1a381a081 box17503_14_gram1943_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x841040989052927692a1a2517251213097a83254954375a154a14251a94195a893a853a8 box17503_14_gram1943_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x841040989052927692a1a2517251213097a83254 box17503_14_gram1943_run16_eq (box17503_14_gram1943_run24_eq)))

def box17503_14_gram1943 : Tree 11 := .close 26 0x841040989052927692a1a2517251213097a83254954375a154a14251a94195a893a853a851a850a8918487a184a140a1a381a081
private theorem box17503_14_gram1943_checked : box17503_14_gram1943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1941_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1943_run (by decide +kernel)

def box17503_14_gram1941 : Tree 11 := .split 14 0x918393a8a941918393a854a14381a94151a89184918387a184a1a381 8 10 (-34233587601417) box17503_14_gram1942 box17503_14_gram1943
private theorem box17503_14_gram1941_checked : box17503_14_gram1941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1940_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1941_run box17503_14_gram1941_left_eq box17503_14_gram1941_right_eq box17503_14_gram1942_checked box17503_14_gram1943_checked

private def box17503_14_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1940_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a84381a9419184918384a1a381))).map Grid.toRows)
private def box17503_14_gram1944_run0 : Option (Grid 11) := box17503_14_gram1944_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1944_run0_eq : (box17503_14_gram1940_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a84381a9419184918384a1a381)) = box17503_14_gram1944_run0 := by decide +kernel

private def box17503_14_gram1944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1944_run0.bind (run row17503Orientation.signs 6 0x918393a8a941918393a8a941))).map Grid.toRows)
private def box17503_14_gram1944_run8 : Option (Grid 11) := box17503_14_gram1944_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1944_run8_eq : (box17503_14_gram1944_run0.bind (run row17503Orientation.signs 6 0x918393a8a941918393a8a941)) = box17503_14_gram1944_run8 := by decide +kernel

private theorem box17503_14_gram1944_run : box17503_14_gram1940_right.bind (run row17503Orientation.signs 14 0x918393a8a941918393a8a941918393a84381a9419184918384a1a381) = box17503_14_gram1944_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x918393a8a941918393a8a941918393a84381a9419184918384a1a381 box17503_14_gram1944_run0_eq (box17503_14_gram1944_run8_eq)

private def box17503_14_gram1944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1944_run8 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram1944_left : Option (Grid 11) := box17503_14_gram1944_leftRows.map Grid.ofRows
private theorem box17503_14_gram1944_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1944_run8 0 0 8 10 (-34233587601417) false = box17503_14_gram1944_left := by decide +kernel

private def box17503_14_gram1944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1944_run8 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram1944_right : Option (Grid 11) := box17503_14_gram1944_rightRows.map Grid.ofRows
private theorem box17503_14_gram1944_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1944_run8 0 0 8 10 (-34233587601417) true = box17503_14_gram1944_right := by decide +kernel

private def box17503_14_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1944_left.bind (run row17503Orientation.signs 8 0x4098905295a89276954354a17251a9419231215097a875a853a851a850a8918484a140a1a081a941))).map Grid.toRows)
private def box17503_14_gram1945_run0 : Option (Grid 11) := box17503_14_gram1945_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1945_run0_eq : (box17503_14_gram1944_left.bind (run row17503Orientation.signs 8 0x4098905295a89276954354a17251a9419231215097a875a853a851a850a8918484a140a1a081a941)) = box17503_14_gram1945_run0 := by decide +kernel

private def box17503_14_gram1945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1945_run0.bind (run row17503Orientation.signs 8 0x4098905295a89276954354a17251a9419231215097a875a8))).map Grid.toRows)
private def box17503_14_gram1945_run8 : Option (Grid 11) := box17503_14_gram1945_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1945_run8_eq : (box17503_14_gram1945_run0.bind (run row17503Orientation.signs 8 0x4098905295a89276954354a17251a9419231215097a875a8)) = box17503_14_gram1945_run8 := by decide +kernel

private def box17503_14_gram1945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1945_run8.bind (run row17503Orientation.signs 4 0x4098905295a89276))).map Grid.toRows)
private def box17503_14_gram1945_run16 : Option (Grid 11) := box17503_14_gram1945_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1945_run16_eq : (box17503_14_gram1945_run8.bind (run row17503Orientation.signs 4 0x4098905295a89276)) = box17503_14_gram1945_run16 := by decide +kernel

private theorem box17503_14_gram1945_run : box17503_14_gram1944_left.bind (run row17503Orientation.signs 20 0x4098905295a89276954354a17251a9419231215097a875a853a851a850a8918484a140a1a081a941) = box17503_14_gram1945_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4098905295a89276954354a17251a9419231215097a875a853a851a850a8918484a140a1a081a941 box17503_14_gram1945_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4098905295a89276954354a17251a9419231215097a875a8 box17503_14_gram1945_run8_eq (box17503_14_gram1945_run16_eq))

def box17503_14_gram1945 : Tree 11 := .close 20 0x4098905295a89276954354a17251a9419231215097a875a853a851a850a8918484a140a1a081a941
private theorem box17503_14_gram1945_checked : box17503_14_gram1945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1944_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1945_run (by decide +kernel)

private def box17503_14_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1944_right.bind (run row17503Orientation.signs 8 0x80944093906240a19276607297a890a87296927692857251a94182a097a8954375a154a1a251215093a853a851a870a850a887a1a381a081))).map Grid.toRows)
private def box17503_14_gram1946_run0 : Option (Grid 11) := box17503_14_gram1946_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1946_run0_eq : (box17503_14_gram1944_right.bind (run row17503Orientation.signs 8 0x80944093906240a19276607297a890a87296927692857251a94182a097a8954375a154a1a251215093a853a851a870a850a887a1a381a081)) = box17503_14_gram1946_run0 := by decide +kernel

private def box17503_14_gram1946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1946_run0.bind (run row17503Orientation.signs 8 0x80944093906240a19276607297a890a87296927692857251a94182a097a8954375a154a1a2512150))).map Grid.toRows)
private def box17503_14_gram1946_run8 : Option (Grid 11) := box17503_14_gram1946_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1946_run8_eq : (box17503_14_gram1946_run0.bind (run row17503Orientation.signs 8 0x80944093906240a19276607297a890a87296927692857251a94182a097a8954375a154a1a2512150)) = box17503_14_gram1946_run8 := by decide +kernel

private def box17503_14_gram1946_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1946_run8.bind (run row17503Orientation.signs 8 0x80944093906240a19276607297a890a87296927692857251))).map Grid.toRows)
private def box17503_14_gram1946_run16 : Option (Grid 11) := box17503_14_gram1946_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1946_run16_eq : (box17503_14_gram1946_run8.bind (run row17503Orientation.signs 8 0x80944093906240a19276607297a890a87296927692857251)) = box17503_14_gram1946_run16 := by decide +kernel

private def box17503_14_gram1946_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1946_run16.bind (run row17503Orientation.signs 4 0x80944093906240a1))).map Grid.toRows)
private def box17503_14_gram1946_run24 : Option (Grid 11) := box17503_14_gram1946_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1946_run24_eq : (box17503_14_gram1946_run16.bind (run row17503Orientation.signs 4 0x80944093906240a1)) = box17503_14_gram1946_run24 := by decide +kernel

private theorem box17503_14_gram1946_run : box17503_14_gram1944_right.bind (run row17503Orientation.signs 28 0x80944093906240a19276607297a890a87296927692857251a94182a097a8954375a154a1a251215093a853a851a870a850a887a1a381a081) = box17503_14_gram1946_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x80944093906240a19276607297a890a87296927692857251a94182a097a8954375a154a1a251215093a853a851a870a850a887a1a381a081 box17503_14_gram1946_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x80944093906240a19276607297a890a87296927692857251a94182a097a8954375a154a1a2512150 box17503_14_gram1946_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x80944093906240a19276607297a890a87296927692857251 box17503_14_gram1946_run16_eq (box17503_14_gram1946_run24_eq)))

def box17503_14_gram1946 : Tree 11 := .close 28 0x80944093906240a19276607297a890a87296927692857251a94182a097a8954375a154a1a251215093a853a851a870a850a887a1a381a081
private theorem box17503_14_gram1946_checked : box17503_14_gram1946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1944_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1946_run (by decide +kernel)

def box17503_14_gram1944 : Tree 11 := .split 14 0x918393a8a941918393a8a941918393a84381a9419184918384a1a381 8 10 (-34233587601417) box17503_14_gram1945 box17503_14_gram1946
private theorem box17503_14_gram1944_checked : box17503_14_gram1944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1940_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1944_run box17503_14_gram1944_left_eq box17503_14_gram1944_right_eq box17503_14_gram1945_checked box17503_14_gram1946_checked

def box17503_14_gram1940 : Tree 11 := .split 7 0x938190319184918387a184a18031 1 10 (120531725100087) box17503_14_gram1941 box17503_14_gram1944
private theorem box17503_14_gram1940_checked : box17503_14_gram1940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1939_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1940_run box17503_14_gram1940_left_eq box17503_14_gram1940_right_eq box17503_14_gram1941_checked box17503_14_gram1944_checked

private def box17503_14_gram1947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1939_right.bind (run row17503Orientation.signs 4 0x9381904191a88031))).map Grid.toRows)
private def box17503_14_gram1947_run0 : Option (Grid 11) := box17503_14_gram1947_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1947_run0_eq : (box17503_14_gram1939_right.bind (run row17503Orientation.signs 4 0x9381904191a88031)) = box17503_14_gram1947_run0 := by decide +kernel

private theorem box17503_14_gram1947_run : box17503_14_gram1939_right.bind (run row17503Orientation.signs 4 0x9381904191a88031) = box17503_14_gram1947_run0 :=
  box17503_14_gram1947_run0_eq

private def box17503_14_gram1947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1947_run0 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1947_left : Option (Grid 11) := box17503_14_gram1947_leftRows.map Grid.ofRows
private theorem box17503_14_gram1947_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1947_run0 0 0 1 10 (120531725100087) false = box17503_14_gram1947_left := by decide +kernel

private def box17503_14_gram1947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1947_run0 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1947_right : Option (Grid 11) := box17503_14_gram1947_rightRows.map Grid.ofRows
private theorem box17503_14_gram1947_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1947_run0 0 0 1 10 (120531725100087) true = box17503_14_gram1947_right := by decide +kernel

private def box17503_14_gram1948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1947_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941918393a8a9419184918387a184a1a381))).map Grid.toRows)
private def box17503_14_gram1948_run0 : Option (Grid 11) := box17503_14_gram1948_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1948_run0_eq : (box17503_14_gram1947_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941918393a8a9419184918387a184a1a381)) = box17503_14_gram1948_run0 := by decide +kernel

private def box17503_14_gram1948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1948_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941))).map Grid.toRows)
private def box17503_14_gram1948_run8 : Option (Grid 11) := box17503_14_gram1948_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1948_run8_eq : (box17503_14_gram1948_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941)) = box17503_14_gram1948_run8 := by decide +kernel

private def box17503_14_gram1948_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1948_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_14_gram1948_run16 : Option (Grid 11) := box17503_14_gram1948_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1948_run16_eq : (box17503_14_gram1948_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_14_gram1948_run16 := by decide +kernel

private theorem box17503_14_gram1948_run : box17503_14_gram1947_left.bind (run row17503Orientation.signs 17 0x918393a8a941918393a8a941918393a8a941918393a8a9419184918387a184a1a381) = box17503_14_gram1948_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x918393a8a941918393a8a941918393a8a941918393a8a9419184918387a184a1a381 box17503_14_gram1948_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a8a941918393a8a941918393a8a941 box17503_14_gram1948_run8_eq (box17503_14_gram1948_run16_eq))

private def box17503_14_gram1948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1948_run16 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram1948_left : Option (Grid 11) := box17503_14_gram1948_leftRows.map Grid.ofRows
private theorem box17503_14_gram1948_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1948_run16 0 0 8 10 (-34233587601417) false = box17503_14_gram1948_left := by decide +kernel

private def box17503_14_gram1948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1948_run16 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram1948_right : Option (Grid 11) := box17503_14_gram1948_rightRows.map Grid.ofRows
private theorem box17503_14_gram1948_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1948_run16 0 0 8 10 (-34233587601417) true = box17503_14_gram1948_right := by decide +kernel

private def box17503_14_gram1949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1948_left.bind (run row17503Orientation.signs 8 0x84104098905295a89276954354a192a14381a2517251a941215097a875a853a851a890a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_14_gram1949_run0 : Option (Grid 11) := box17503_14_gram1949_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1949_run0_eq : (box17503_14_gram1948_left.bind (run row17503Orientation.signs 8 0x84104098905295a89276954354a192a14381a2517251a941215097a875a853a851a890a850a8918484a140a1a081)) = box17503_14_gram1949_run0 := by decide +kernel

private def box17503_14_gram1949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1949_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89276954354a192a14381a2517251a941215097a875a8))).map Grid.toRows)
private def box17503_14_gram1949_run8 : Option (Grid 11) := box17503_14_gram1949_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1949_run8_eq : (box17503_14_gram1949_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89276954354a192a14381a2517251a941215097a875a8)) = box17503_14_gram1949_run8 := by decide +kernel

private def box17503_14_gram1949_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1949_run8.bind (run row17503Orientation.signs 7 0x84104098905295a89276954354a1))).map Grid.toRows)
private def box17503_14_gram1949_run16 : Option (Grid 11) := box17503_14_gram1949_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1949_run16_eq : (box17503_14_gram1949_run8.bind (run row17503Orientation.signs 7 0x84104098905295a89276954354a1)) = box17503_14_gram1949_run16 := by decide +kernel

private theorem box17503_14_gram1949_run : box17503_14_gram1948_left.bind (run row17503Orientation.signs 23 0x84104098905295a89276954354a192a14381a2517251a941215097a875a853a851a890a850a8918484a140a1a081) = box17503_14_gram1949_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x84104098905295a89276954354a192a14381a2517251a941215097a875a853a851a890a850a8918484a140a1a081 box17503_14_gram1949_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x84104098905295a89276954354a192a14381a2517251a941215097a875a8 box17503_14_gram1949_run8_eq (box17503_14_gram1949_run16_eq))

def box17503_14_gram1949 : Tree 11 := .close 23 0x84104098905295a89276954354a192a14381a2517251a941215097a875a853a851a890a850a8918484a140a1a081
private theorem box17503_14_gram1949_checked : box17503_14_gram1949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1948_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1949_run (by decide +kernel)

private def box17503_14_gram1950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1948_right.bind (run row17503Orientation.signs 8 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a941954182a097a893a891a87296918375a154a192a1a251a941215097a893a851a870a850a8918487a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1950_run0 : Option (Grid 11) := box17503_14_gram1950_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1950_run0_eq : (box17503_14_gram1948_right.bind (run row17503Orientation.signs 8 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a941954182a097a893a891a87296918375a154a192a1a251a941215097a893a851a870a850a8918487a184a140a1a381a081a941)) = box17503_14_gram1950_run0 := by decide +kernel

private def box17503_14_gram1950_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1950_run0.bind (run row17503Orientation.signs 8 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a941954182a097a893a891a87296918375a154a192a1a251a941215097a893a851a870a8))).map Grid.toRows)
private def box17503_14_gram1950_run8 : Option (Grid 11) := box17503_14_gram1950_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1950_run8_eq : (box17503_14_gram1950_run0.bind (run row17503Orientation.signs 8 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a941954182a097a893a891a87296918375a154a192a1a251a941215097a893a851a870a8)) = box17503_14_gram1950_run8 := by decide +kernel

private def box17503_14_gram1950_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1950_run8.bind (run row17503Orientation.signs 8 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a941954182a097a893a891a87296918375a154a1))).map Grid.toRows)
private def box17503_14_gram1950_run16 : Option (Grid 11) := box17503_14_gram1950_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1950_run16_eq : (box17503_14_gram1950_run8.bind (run row17503Orientation.signs 8 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a941954182a097a893a891a87296918375a154a1)) = box17503_14_gram1950_run16 := by decide +kernel

private def box17503_14_gram1950_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1950_run16.bind (run row17503Orientation.signs 8 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a9419541))).map Grid.toRows)
private def box17503_14_gram1950_run24 : Option (Grid 11) := box17503_14_gram1950_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1950_run24_eq : (box17503_14_gram1950_run16.bind (run row17503Orientation.signs 8 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a9419541)) = box17503_14_gram1950_run24 := by decide +kernel

private def box17503_14_gram1950_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1950_run24.bind (run row17503Orientation.signs 8 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a8))).map Grid.toRows)
private def box17503_14_gram1950_run32 : Option (Grid 11) := box17503_14_gram1950_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1950_run32_eq : (box17503_14_gram1950_run24.bind (run row17503Orientation.signs 8 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a8)) = box17503_14_gram1950_run32 := by decide +kernel

private def box17503_14_gram1950_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1950_run32.bind (run row17503Orientation.signs 8 0x40988094906292a140a1a251a941a04184909180215091a850a8))).map Grid.toRows)
private def box17503_14_gram1950_run40 : Option (Grid 11) := box17503_14_gram1950_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1950_run40_eq : (box17503_14_gram1950_run32.bind (run row17503Orientation.signs 8 0x40988094906292a140a1a251a941a04184909180215091a850a8)) = box17503_14_gram1950_run40 := by decide +kernel

private def box17503_14_gram1950_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1950_run40.bind (run row17503Orientation.signs 5 0x40988094906292a140a1))).map Grid.toRows)
private def box17503_14_gram1950_run48 : Option (Grid 11) := box17503_14_gram1950_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1950_run48_eq : (box17503_14_gram1950_run40.bind (run row17503Orientation.signs 5 0x40988094906292a140a1)) = box17503_14_gram1950_run48 := by decide +kernel

private theorem box17503_14_gram1950_run : box17503_14_gram1948_right.bind (run row17503Orientation.signs 53 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a941954182a097a893a891a87296918375a154a192a1a251a941215097a893a851a870a850a8918487a184a140a1a381a081a941) = box17503_14_gram1950_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a941954182a097a893a891a87296918375a154a192a1a251a941215097a893a851a870a850a8918487a184a140a1a381a081a941 box17503_14_gram1950_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a941954182a097a893a891a87296918375a154a192a1a251a941215097a893a851a870a8 box17503_14_gram1950_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a941954182a097a893a891a87296918375a154a1 box17503_14_gram1950_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a9419541 box17503_14_gram1950_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a8 box17503_14_gram1950_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x40988094906292a140a1a251a941a04184909180215091a850a8 box17503_14_gram1950_run40_eq (box17503_14_gram1950_run48_eq))))))

def box17503_14_gram1950 : Tree 11 := .close 53 0x40988094906292a140a1a251a941a04184909180215091a850a8a09840986072906292a1a271a94191a890a872969285918360727251a941954182a097a893a891a87296918375a154a192a1a251a941215097a893a851a870a850a8918487a184a140a1a381a081a941
private theorem box17503_14_gram1950_checked : box17503_14_gram1950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1948_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1950_run (by decide +kernel)

def box17503_14_gram1948 : Tree 11 := .split 17 0x918393a8a941918393a8a941918393a8a941918393a8a9419184918387a184a1a381 8 10 (-34233587601417) box17503_14_gram1949 box17503_14_gram1950
private theorem box17503_14_gram1948_checked : box17503_14_gram1948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1947_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1948_run box17503_14_gram1948_left_eq box17503_14_gram1948_right_eq box17503_14_gram1949_checked box17503_14_gram1950_checked

private def box17503_14_gram1951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1947_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9414381918484a1a381))).map Grid.toRows)
private def box17503_14_gram1951_run0 : Option (Grid 11) := box17503_14_gram1951_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1951_run0_eq : (box17503_14_gram1947_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9414381918484a1a381)) = box17503_14_gram1951_run0 := by decide +kernel

private def box17503_14_gram1951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1951_run0.bind (run row17503Orientation.signs 4 0x93a8a941918393a8))).map Grid.toRows)
private def box17503_14_gram1951_run8 : Option (Grid 11) := box17503_14_gram1951_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1951_run8_eq : (box17503_14_gram1951_run0.bind (run row17503Orientation.signs 4 0x93a8a941918393a8)) = box17503_14_gram1951_run8 := by decide +kernel

private theorem box17503_14_gram1951_run : box17503_14_gram1947_right.bind (run row17503Orientation.signs 12 0x93a8a941918393a8a941918393a8a9414381918484a1a381) = box17503_14_gram1951_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a941918393a8a941918393a8a9414381918484a1a381 box17503_14_gram1951_run0_eq (box17503_14_gram1951_run8_eq)

private def box17503_14_gram1951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1951_run8 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram1951_left : Option (Grid 11) := box17503_14_gram1951_leftRows.map Grid.ofRows
private theorem box17503_14_gram1951_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1951_run8 0 0 8 10 (-34233587601417) false = box17503_14_gram1951_left := by decide +kernel

private def box17503_14_gram1951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1951_run8 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram1951_right : Option (Grid 11) := box17503_14_gram1951_rightRows.map Grid.ofRows
private theorem box17503_14_gram1951_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1951_run8 0 0 8 10 (-34233587601417) true = box17503_14_gram1951_right := by decide +kernel

private def box17503_14_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1951_left.bind (run row17503Orientation.signs 8 0x304143804098905295a8954354a192a1a251a94153a851a890a850a89184918384a140a1a081))).map Grid.toRows)
private def box17503_14_gram1952_run0 : Option (Grid 11) := box17503_14_gram1952_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1952_run0_eq : (box17503_14_gram1951_left.bind (run row17503Orientation.signs 8 0x304143804098905295a8954354a192a1a251a94153a851a890a850a89184918384a140a1a081)) = box17503_14_gram1952_run0 := by decide +kernel

private def box17503_14_gram1952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1952_run0.bind (run row17503Orientation.signs 8 0x304143804098905295a8954354a192a1a251a94153a8))).map Grid.toRows)
private def box17503_14_gram1952_run8 : Option (Grid 11) := box17503_14_gram1952_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1952_run8_eq : (box17503_14_gram1952_run0.bind (run row17503Orientation.signs 8 0x304143804098905295a8954354a192a1a251a94153a8)) = box17503_14_gram1952_run8 := by decide +kernel

private def box17503_14_gram1952_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1952_run8.bind (run row17503Orientation.signs 3 0x304143804098))).map Grid.toRows)
private def box17503_14_gram1952_run16 : Option (Grid 11) := box17503_14_gram1952_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1952_run16_eq : (box17503_14_gram1952_run8.bind (run row17503Orientation.signs 3 0x304143804098)) = box17503_14_gram1952_run16 := by decide +kernel

private theorem box17503_14_gram1952_run : box17503_14_gram1951_left.bind (run row17503Orientation.signs 19 0x304143804098905295a8954354a192a1a251a94153a851a890a850a89184918384a140a1a081) = box17503_14_gram1952_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x304143804098905295a8954354a192a1a251a94153a851a890a850a89184918384a140a1a081 box17503_14_gram1952_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x304143804098905295a8954354a192a1a251a94153a8 box17503_14_gram1952_run8_eq (box17503_14_gram1952_run16_eq))

def box17503_14_gram1952 : Tree 11 := .close 19 0x304143804098905295a8954354a192a1a251a94153a851a890a850a89184918384a140a1a081
private theorem box17503_14_gram1952_checked : box17503_14_gram1952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1951_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1952_run (by decide +kernel)

private def box17503_14_gram1953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1951_right.bind (run row17503Orientation.signs 8 0x905290a150a1a941a0419140913091a8409892859052a94182a095a890a89183954354a192a1a251a941215093a853a851a850a89184918384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1953_run0 : Option (Grid 11) := box17503_14_gram1953_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1953_run0_eq : (box17503_14_gram1951_right.bind (run row17503Orientation.signs 8 0x905290a150a1a941a0419140913091a8409892859052a94182a095a890a89183954354a192a1a251a941215093a853a851a850a89184918384a140a1a381a081)) = box17503_14_gram1953_run0 := by decide +kernel

private def box17503_14_gram1953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1953_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a941a0419140913091a8409892859052a94182a095a890a89183954354a192a1a251a941215093a853a8))).map Grid.toRows)
private def box17503_14_gram1953_run8 : Option (Grid 11) := box17503_14_gram1953_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1953_run8_eq : (box17503_14_gram1953_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a941a0419140913091a8409892859052a94182a095a890a89183954354a192a1a251a941215093a853a8)) = box17503_14_gram1953_run8 := by decide +kernel

private def box17503_14_gram1953_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1953_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a941a0419140913091a8409892859052a94182a095a890a89183))).map Grid.toRows)
private def box17503_14_gram1953_run16 : Option (Grid 11) := box17503_14_gram1953_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1953_run16_eq : (box17503_14_gram1953_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a941a0419140913091a8409892859052a94182a095a890a89183)) = box17503_14_gram1953_run16 := by decide +kernel

private def box17503_14_gram1953_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1953_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a941a0419140913091a8))).map Grid.toRows)
private def box17503_14_gram1953_run24 : Option (Grid 11) := box17503_14_gram1953_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1953_run24_eq : (box17503_14_gram1953_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a941a0419140913091a8)) = box17503_14_gram1953_run24 := by decide +kernel

private theorem box17503_14_gram1953_run : box17503_14_gram1951_right.bind (run row17503Orientation.signs 32 0x905290a150a1a941a0419140913091a8409892859052a94182a095a890a89183954354a192a1a251a941215093a853a851a850a89184918384a140a1a381a081) = box17503_14_gram1953_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x905290a150a1a941a0419140913091a8409892859052a94182a095a890a89183954354a192a1a251a941215093a853a851a850a89184918384a140a1a381a081 box17503_14_gram1953_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x905290a150a1a941a0419140913091a8409892859052a94182a095a890a89183954354a192a1a251a941215093a853a8 box17503_14_gram1953_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x905290a150a1a941a0419140913091a8409892859052a94182a095a890a89183 box17503_14_gram1953_run16_eq (box17503_14_gram1953_run24_eq)))

def box17503_14_gram1953 : Tree 11 := .close 32 0x905290a150a1a941a0419140913091a8409892859052a94182a095a890a89183954354a192a1a251a941215093a853a851a850a89184918384a140a1a381a081
private theorem box17503_14_gram1953_checked : box17503_14_gram1953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1951_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1953_run (by decide +kernel)

def box17503_14_gram1951 : Tree 11 := .split 12 0x93a8a941918393a8a941918393a8a9414381918484a1a381 8 10 (-34233587601417) box17503_14_gram1952 box17503_14_gram1953
private theorem box17503_14_gram1951_checked : box17503_14_gram1951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1947_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1951_run box17503_14_gram1951_left_eq box17503_14_gram1951_right_eq box17503_14_gram1952_checked box17503_14_gram1953_checked

def box17503_14_gram1947 : Tree 11 := .split 4 0x9381904191a88031 1 10 (120531725100087) box17503_14_gram1948 box17503_14_gram1951
private theorem box17503_14_gram1947_checked : box17503_14_gram1947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1939_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1947_run box17503_14_gram1947_left_eq box17503_14_gram1947_right_eq box17503_14_gram1948_checked box17503_14_gram1951_checked

def box17503_14_gram1939 : Tree 11 := .split 3 0x87a575a151a8 1 8 (188687280159868) box17503_14_gram1940 box17503_14_gram1947
private theorem box17503_14_gram1939_checked : box17503_14_gram1939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1925_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1939_run box17503_14_gram1939_left_eq box17503_14_gram1939_right_eq box17503_14_gram1940_checked box17503_14_gram1947_checked

def box17503_14_gram1925 : Tree 11 := .split 1 0x51a4 8 10 (-40397740279893) box17503_14_gram1926 box17503_14_gram1939
theorem box17503_14_gram1925_checked : box17503_14_gram1925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1899_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1925_run box17503_14_gram1925_left_eq box17503_14_gram1925_right_eq box17503_14_gram1926_checked box17503_14_gram1939_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
