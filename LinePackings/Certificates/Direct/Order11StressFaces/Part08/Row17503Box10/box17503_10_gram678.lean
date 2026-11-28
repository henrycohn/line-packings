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
private def box17503_10_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram652_right.bind (run row17503Orientation.signs 3 0xa371a041a031))).map Grid.toRows)
private def box17503_10_gram678_run0 : Option (Grid 11) := box17503_10_gram678_run0Rows.map Grid.ofRows
private theorem box17503_10_gram678_run0_eq : (box17503_10_gram652_right.bind (run row17503Orientation.signs 3 0xa371a041a031)) = box17503_10_gram678_run0 := by decide +kernel

private theorem box17503_10_gram678_run : box17503_10_gram652_right.bind (run row17503Orientation.signs 3 0xa371a041a031) = box17503_10_gram678_run0 :=
  box17503_10_gram678_run0_eq

private def box17503_10_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram678_run0 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram678_left : Option (Grid 11) := box17503_10_gram678_leftRows.map Grid.ofRows
private theorem box17503_10_gram678_left_eq : splitChild? row17503Orientation.signs box17503_10_gram678_run0 0 0 8 10 (-123794306852361) false = box17503_10_gram678_left := by decide +kernel

private def box17503_10_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram678_run0 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram678_right : Option (Grid 11) := box17503_10_gram678_rightRows.map Grid.ofRows
private theorem box17503_10_gram678_right_eq : splitChild? row17503Orientation.signs box17503_10_gram678_run0 0 0 8 10 (-123794306852361) true = box17503_10_gram678_right := by decide +kernel

private def box17503_10_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram678_left.bind (run row17503Orientation.signs 8 0x904191a4a981408153a891a882a5a28591a484a1a981))).map Grid.toRows)
private def box17503_10_gram679_run0 : Option (Grid 11) := box17503_10_gram679_run0Rows.map Grid.ofRows
private theorem box17503_10_gram679_run0_eq : (box17503_10_gram678_left.bind (run row17503Orientation.signs 8 0x904191a4a981408153a891a882a5a28591a484a1a981)) = box17503_10_gram679_run0 := by decide +kernel

private def box17503_10_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram679_run0.bind (run row17503Orientation.signs 3 0x904191a4a981))).map Grid.toRows)
private def box17503_10_gram679_run8 : Option (Grid 11) := box17503_10_gram679_run8Rows.map Grid.ofRows
private theorem box17503_10_gram679_run8_eq : (box17503_10_gram679_run0.bind (run row17503Orientation.signs 3 0x904191a4a981)) = box17503_10_gram679_run8 := by decide +kernel

private theorem box17503_10_gram679_run : box17503_10_gram678_left.bind (run row17503Orientation.signs 11 0x904191a4a981408153a891a882a5a28591a484a1a981) = box17503_10_gram679_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x904191a4a981408153a891a882a5a28591a484a1a981 box17503_10_gram679_run0_eq (box17503_10_gram679_run8_eq)

private def box17503_10_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram679_run8 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram679_left : Option (Grid 11) := box17503_10_gram679_leftRows.map Grid.ofRows
private theorem box17503_10_gram679_left_eq : splitChild? row17503Orientation.signs box17503_10_gram679_run8 0 0 1 8 (77426478609897) false = box17503_10_gram679_left := by decide +kernel

private def box17503_10_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram679_run8 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram679_right : Option (Grid 11) := box17503_10_gram679_rightRows.map Grid.ofRows
private theorem box17503_10_gram679_right_eq : splitChild? row17503Orientation.signs box17503_10_gram679_run8 0 0 1 8 (77426478609897) true = box17503_10_gram679_right := by decide +kernel

private def box17503_10_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram679_left.bind (run row17503Orientation.signs 8 0x421091a45083a9802180908140818031))).map Grid.toRows)
private def box17503_10_gram680_run0 : Option (Grid 11) := box17503_10_gram680_run0Rows.map Grid.ofRows
private theorem box17503_10_gram680_run0_eq : (box17503_10_gram679_left.bind (run row17503Orientation.signs 8 0x421091a45083a9802180908140818031)) = box17503_10_gram680_run0 := by decide +kernel

private theorem box17503_10_gram680_run : box17503_10_gram679_left.bind (run row17503Orientation.signs 8 0x421091a45083a9802180908140818031) = box17503_10_gram680_run0 :=
  box17503_10_gram680_run0_eq

private def box17503_10_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram680_run0 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram680_left : Option (Grid 11) := box17503_10_gram680_leftRows.map Grid.ofRows
private theorem box17503_10_gram680_left_eq : splitChild? row17503Orientation.signs box17503_10_gram680_run0 0 0 1 10 (186420925855643) false = box17503_10_gram680_left := by decide +kernel

private def box17503_10_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram680_run0 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram680_right : Option (Grid 11) := box17503_10_gram680_rightRows.map Grid.ofRows
private theorem box17503_10_gram680_right_eq : splitChild? row17503Orientation.signs box17503_10_gram680_run0 0 0 1 10 (186420925855643) true = box17503_10_gram680_right := by decide +kernel

private def box17503_10_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram680_left.bind (run row17503Orientation.signs 8 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a891a482a3a253a321a9802180321053a882a3a253a321218095a382a3a253605293819081321053a850a884a1a031a321))).map Grid.toRows)
private def box17503_10_gram681_run0 : Option (Grid 11) := box17503_10_gram681_run0Rows.map Grid.ofRows
private theorem box17503_10_gram681_run0_eq : (box17503_10_gram680_left.bind (run row17503Orientation.signs 8 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a891a482a3a253a321a9802180321053a882a3a253a321218095a382a3a253605293819081321053a850a884a1a031a321)) = box17503_10_gram681_run0 := by decide +kernel

private def box17503_10_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram681_run0.bind (run row17503Orientation.signs 8 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a891a482a3a253a321a9802180321053a882a3a253a321218095a382a3a2536052))).map Grid.toRows)
private def box17503_10_gram681_run8 : Option (Grid 11) := box17503_10_gram681_run8Rows.map Grid.ofRows
private theorem box17503_10_gram681_run8_eq : (box17503_10_gram681_run0.bind (run row17503Orientation.signs 8 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a891a482a3a253a321a9802180321053a882a3a253a321218095a382a3a2536052)) = box17503_10_gram681_run8 := by decide +kernel

private def box17503_10_gram681_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram681_run8.bind (run row17503Orientation.signs 8 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a891a482a3a253a321a9802180321053a8))).map Grid.toRows)
private def box17503_10_gram681_run16 : Option (Grid 11) := box17503_10_gram681_run16Rows.map Grid.ofRows
private theorem box17503_10_gram681_run16_eq : (box17503_10_gram681_run8.bind (run row17503Orientation.signs 8 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a891a482a3a253a321a9802180321053a8)) = box17503_10_gram681_run16 := by decide +kernel

private def box17503_10_gram681_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram681_run16.bind (run row17503Orientation.signs 8 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a8))).map Grid.toRows)
private def box17503_10_gram681_run24 : Option (Grid 11) := box17503_10_gram681_run24Rows.map Grid.ofRows
private theorem box17503_10_gram681_run24_eq : (box17503_10_gram681_run16.bind (run row17503Orientation.signs 8 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a8)) = box17503_10_gram681_run24 := by decide +kernel

private def box17503_10_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram681_run24.bind (run row17503Orientation.signs 8 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3))).map Grid.toRows)
private def box17503_10_gram681_run32 : Option (Grid 11) := box17503_10_gram681_run32Rows.map Grid.ofRows
private theorem box17503_10_gram681_run32_eq : (box17503_10_gram681_run24.bind (run row17503Orientation.signs 8 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3)) = box17503_10_gram681_run32 := by decide +kernel

private def box17503_10_gram681_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram681_run32.bind (run row17503Orientation.signs 8 0x82a3a253905292a190814081a32191802180321053a891a482a3a253))).map Grid.toRows)
private def box17503_10_gram681_run40 : Option (Grid 11) := box17503_10_gram681_run40Rows.map Grid.ofRows
private theorem box17503_10_gram681_run40_eq : (box17503_10_gram681_run32.bind (run row17503Orientation.signs 8 0x82a3a253905292a190814081a32191802180321053a891a482a3a253)) = box17503_10_gram681_run40 := by decide +kernel

private def box17503_10_gram681_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram681_run40.bind (run row17503Orientation.signs 6 0x82a3a253905292a190814081))).map Grid.toRows)
private def box17503_10_gram681_run48 : Option (Grid 11) := box17503_10_gram681_run48Rows.map Grid.ofRows
private theorem box17503_10_gram681_run48_eq : (box17503_10_gram681_run40.bind (run row17503Orientation.signs 6 0x82a3a253905292a190814081)) = box17503_10_gram681_run48 := by decide +kernel

private theorem box17503_10_gram681_run : box17503_10_gram680_left.bind (run row17503Orientation.signs 54 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a891a482a3a253a321a9802180321053a882a3a253a321218095a382a3a253605293819081321053a850a884a1a031a321) = box17503_10_gram681_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a891a482a3a253a321a9802180321053a882a3a253a321218095a382a3a253605293819081321053a850a884a1a031a321 box17503_10_gram681_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a891a482a3a253a321a9802180321053a882a3a253a321218095a382a3a2536052 box17503_10_gram681_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a891a482a3a253a321a9802180321053a8 box17503_10_gram681_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a8 box17503_10_gram681_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3 box17503_10_gram681_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x82a3a253905292a190814081a32191802180321053a891a482a3a253 box17503_10_gram681_run40_eq (box17503_10_gram681_run48_eq))))))

private def box17503_10_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram681_run48 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram681_left : Option (Grid 11) := box17503_10_gram681_leftRows.map Grid.ofRows
private theorem box17503_10_gram681_left_eq : splitChild? row17503Orientation.signs box17503_10_gram681_run48 0 0 8 10 (-136319630653018) false = box17503_10_gram681_left := by decide +kernel

private def box17503_10_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram681_run48 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram681_right : Option (Grid 11) := box17503_10_gram681_rightRows.map Grid.ofRows
private theorem box17503_10_gram681_right_eq : splitChild? row17503Orientation.signs box17503_10_gram681_run48 0 0 8 10 (-136319630653018) true = box17503_10_gram681_right := by decide +kernel

private def box17503_10_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram681_left.bind (run row17503Orientation.signs 8 0x86216180218082406120429661946094608491a29052605292a140818490a9806480218050a886a782a5a28591a4905287a184a192a140818490a9809180))).map Grid.toRows)
private def box17503_10_gram682_run0 : Option (Grid 11) := box17503_10_gram682_run0Rows.map Grid.ofRows
private theorem box17503_10_gram682_run0_eq : (box17503_10_gram681_left.bind (run row17503Orientation.signs 8 0x86216180218082406120429661946094608491a29052605292a140818490a9806480218050a886a782a5a28591a4905287a184a192a140818490a9809180)) = box17503_10_gram682_run0 := by decide +kernel

private def box17503_10_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram682_run0.bind (run row17503Orientation.signs 8 0x86216180218082406120429661946094608491a29052605292a140818490a9806480218050a886a782a5a28591a4))).map Grid.toRows)
private def box17503_10_gram682_run8 : Option (Grid 11) := box17503_10_gram682_run8Rows.map Grid.ofRows
private theorem box17503_10_gram682_run8_eq : (box17503_10_gram682_run0.bind (run row17503Orientation.signs 8 0x86216180218082406120429661946094608491a29052605292a140818490a9806480218050a886a782a5a28591a4)) = box17503_10_gram682_run8 := by decide +kernel

private def box17503_10_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram682_run8.bind (run row17503Orientation.signs 8 0x86216180218082406120429661946094608491a29052605292a140818490))).map Grid.toRows)
private def box17503_10_gram682_run16 : Option (Grid 11) := box17503_10_gram682_run16Rows.map Grid.ofRows
private theorem box17503_10_gram682_run16_eq : (box17503_10_gram682_run8.bind (run row17503Orientation.signs 8 0x86216180218082406120429661946094608491a29052605292a140818490)) = box17503_10_gram682_run16 := by decide +kernel

private def box17503_10_gram682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram682_run16.bind (run row17503Orientation.signs 7 0x8621618021808240612042966194))).map Grid.toRows)
private def box17503_10_gram682_run24 : Option (Grid 11) := box17503_10_gram682_run24Rows.map Grid.ofRows
private theorem box17503_10_gram682_run24_eq : (box17503_10_gram682_run16.bind (run row17503Orientation.signs 7 0x8621618021808240612042966194)) = box17503_10_gram682_run24 := by decide +kernel

private theorem box17503_10_gram682_run : box17503_10_gram681_left.bind (run row17503Orientation.signs 31 0x86216180218082406120429661946094608491a29052605292a140818490a9806480218050a886a782a5a28591a4905287a184a192a140818490a9809180) = box17503_10_gram682_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x86216180218082406120429661946094608491a29052605292a140818490a9806480218050a886a782a5a28591a4905287a184a192a140818490a9809180 box17503_10_gram682_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x86216180218082406120429661946094608491a29052605292a140818490a9806480218050a886a782a5a28591a4 box17503_10_gram682_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x86216180218082406120429661946094608491a29052605292a140818490 box17503_10_gram682_run16_eq (box17503_10_gram682_run24_eq)))

def box17503_10_gram682 : Tree 11 := .close 31 0x86216180218082406120429661946094608491a29052605292a140818490a9806480218050a886a782a5a28591a4905287a184a192a140818490a9809180
private theorem box17503_10_gram682_checked : box17503_10_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram681_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram682_run (by decide +kernel)

private def box17503_10_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram681_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a191802180a940a920a2859052928182a0a081))).map Grid.toRows)
private def box17503_10_gram683_run0 : Option (Grid 11) := box17503_10_gram683_run0Rows.map Grid.ofRows
private theorem box17503_10_gram683_run0_eq : (box17503_10_gram681_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a191802180a940a920a2859052928182a0a081)) = box17503_10_gram683_run0 := by decide +kernel

private def box17503_10_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram683_run0.bind (run row17503Orientation.signs 5 0x90a2a092905292a19180))).map Grid.toRows)
private def box17503_10_gram683_run8 : Option (Grid 11) := box17503_10_gram683_run8Rows.map Grid.ofRows
private theorem box17503_10_gram683_run8_eq : (box17503_10_gram683_run0.bind (run row17503Orientation.signs 5 0x90a2a092905292a19180)) = box17503_10_gram683_run8 := by decide +kernel

private theorem box17503_10_gram683_run : box17503_10_gram681_right.bind (run row17503Orientation.signs 13 0x90a2a092905292a191802180a940a920a2859052928182a0a081) = box17503_10_gram683_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90a2a092905292a191802180a940a920a2859052928182a0a081 box17503_10_gram683_run0_eq (box17503_10_gram683_run8_eq)

def box17503_10_gram683 : Tree 11 := .close 13 0x90a2a092905292a191802180a940a920a2859052928182a0a081
private theorem box17503_10_gram683_checked : box17503_10_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram681_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram683_run (by decide +kernel)

def box17503_10_gram681 : Tree 11 := .split 54 0x82a3a253905292a190814081a32191802180321053a891a482a3a253905292a1a321a98091802180321082a3a253905292a19081a3212180321053a891a482a3a253a321a9802180321053a882a3a253a321218095a382a3a253605293819081321053a850a884a1a031a321 8 10 (-136319630653018) box17503_10_gram682 box17503_10_gram683
private theorem box17503_10_gram681_checked : box17503_10_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram680_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram681_run box17503_10_gram681_left_eq box17503_10_gram681_right_eq box17503_10_gram682_checked box17503_10_gram683_checked

private def box17503_10_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram680_right.bind (run row17503Orientation.signs 8 0x7291728197617261618021808240429691a461946084605292a197814081a980648091a850a886a791a47183a25387a184a19081a041a031a32161203210))).map Grid.toRows)
private def box17503_10_gram684_run0 : Option (Grid 11) := box17503_10_gram684_run0Rows.map Grid.ofRows
private theorem box17503_10_gram684_run0_eq : (box17503_10_gram680_right.bind (run row17503Orientation.signs 8 0x7291728197617261618021808240429691a461946084605292a197814081a980648091a850a886a791a47183a25387a184a19081a041a031a32161203210)) = box17503_10_gram684_run0 := by decide +kernel

private def box17503_10_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram684_run0.bind (run row17503Orientation.signs 8 0x7291728197617261618021808240429691a461946084605292a197814081a980648091a850a886a791a47183a253))).map Grid.toRows)
private def box17503_10_gram684_run8 : Option (Grid 11) := box17503_10_gram684_run8Rows.map Grid.ofRows
private theorem box17503_10_gram684_run8_eq : (box17503_10_gram684_run0.bind (run row17503Orientation.signs 8 0x7291728197617261618021808240429691a461946084605292a197814081a980648091a850a886a791a47183a253)) = box17503_10_gram684_run8 := by decide +kernel

private def box17503_10_gram684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram684_run8.bind (run row17503Orientation.signs 8 0x7291728197617261618021808240429691a461946084605292a197814081))).map Grid.toRows)
private def box17503_10_gram684_run16 : Option (Grid 11) := box17503_10_gram684_run16Rows.map Grid.ofRows
private theorem box17503_10_gram684_run16_eq : (box17503_10_gram684_run8.bind (run row17503Orientation.signs 8 0x7291728197617261618021808240429691a461946084605292a197814081)) = box17503_10_gram684_run16 := by decide +kernel

private def box17503_10_gram684_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram684_run16.bind (run row17503Orientation.signs 7 0x7291728197617261618021808240))).map Grid.toRows)
private def box17503_10_gram684_run24 : Option (Grid 11) := box17503_10_gram684_run24Rows.map Grid.ofRows
private theorem box17503_10_gram684_run24_eq : (box17503_10_gram684_run16.bind (run row17503Orientation.signs 7 0x7291728197617261618021808240)) = box17503_10_gram684_run24 := by decide +kernel

private theorem box17503_10_gram684_run : box17503_10_gram680_right.bind (run row17503Orientation.signs 31 0x7291728197617261618021808240429691a461946084605292a197814081a980648091a850a886a791a47183a25387a184a19081a041a031a32161203210) = box17503_10_gram684_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x7291728197617261618021808240429691a461946084605292a197814081a980648091a850a886a791a47183a25387a184a19081a041a031a32161203210 box17503_10_gram684_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x7291728197617261618021808240429691a461946084605292a197814081a980648091a850a886a791a47183a253 box17503_10_gram684_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x7291728197617261618021808240429691a461946084605292a197814081 box17503_10_gram684_run16_eq (box17503_10_gram684_run24_eq)))

def box17503_10_gram684 : Tree 11 := .close 31 0x7291728197617261618021808240429691a461946084605292a197814081a980648091a850a886a791a47183a25387a184a19081a041a031a32161203210
private theorem box17503_10_gram684_checked : box17503_10_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram680_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram684_run (by decide +kernel)

def box17503_10_gram680 : Tree 11 := .split 8 0x421091a45083a9802180908140818031 1 10 (186420925855643) box17503_10_gram681 box17503_10_gram684
private theorem box17503_10_gram680_checked : box17503_10_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram679_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram680_run box17503_10_gram680_left_eq box17503_10_gram680_right_eq box17503_10_gram681_checked box17503_10_gram684_checked

private def box17503_10_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram679_right.bind (run row17503Orientation.signs 8 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8519891a4619495a36052938143819081a371a980648091a850a886a791a47183508387a184a1a981a081908140818031))).map Grid.toRows)
private def box17503_10_gram685_run0 : Option (Grid 11) := box17503_10_gram685_run0Rows.map Grid.ofRows
private theorem box17503_10_gram685_run0_eq : (box17503_10_gram679_right.bind (run row17503Orientation.signs 8 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8519891a4619495a36052938143819081a371a980648091a850a886a791a47183508387a184a1a981a081908140818031)) = box17503_10_gram685_run0 := by decide +kernel

private def box17503_10_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram685_run0.bind (run row17503Orientation.signs 8 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8519891a4619495a36052938143819081a371a980648091a850a886a791a47183))).map Grid.toRows)
private def box17503_10_gram685_run8 : Option (Grid 11) := box17503_10_gram685_run8Rows.map Grid.ofRows
private theorem box17503_10_gram685_run8_eq : (box17503_10_gram685_run0.bind (run row17503Orientation.signs 8 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8519891a4619495a36052938143819081a371a980648091a850a886a791a47183)) = box17503_10_gram685_run8 := by decide +kernel

private def box17503_10_gram685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram685_run8.bind (run row17503Orientation.signs 8 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8519891a4619495a36052938143819081))).map Grid.toRows)
private def box17503_10_gram685_run16 : Option (Grid 11) := box17503_10_gram685_run16Rows.map Grid.ofRows
private theorem box17503_10_gram685_run16_eq : (box17503_10_gram685_run8.bind (run row17503Orientation.signs 8 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8519891a4619495a36052938143819081)) = box17503_10_gram685_run16 := by decide +kernel

private def box17503_10_gram685_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram685_run16.bind (run row17503Orientation.signs 8 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8))).map Grid.toRows)
private def box17503_10_gram685_run24 : Option (Grid 11) := box17503_10_gram685_run24Rows.map Grid.ofRows
private theorem box17503_10_gram685_run24_eq : (box17503_10_gram685_run16.bind (run row17503Orientation.signs 8 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8)) = box17503_10_gram685_run24 := by decide +kernel

private def box17503_10_gram685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram685_run24.bind (run row17503Orientation.signs 8 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a1))).map Grid.toRows)
private def box17503_10_gram685_run32 : Option (Grid 11) := box17503_10_gram685_run32Rows.map Grid.ofRows
private theorem box17503_10_gram685_run32_eq : (box17503_10_gram685_run24.bind (run row17503Orientation.signs 8 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a1)) = box17503_10_gram685_run32 := by decide +kernel

private def box17503_10_gram685_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram685_run32.bind (run row17503Orientation.signs 8 0xa14242a0218021304296a28592a3a253824032404296))).map Grid.toRows)
private def box17503_10_gram685_run40 : Option (Grid 11) := box17503_10_gram685_run40Rows.map Grid.ofRows
private theorem box17503_10_gram685_run40_eq : (box17503_10_gram685_run32.bind (run row17503Orientation.signs 8 0xa14242a0218021304296a28592a3a253824032404296)) = box17503_10_gram685_run40 := by decide +kernel

private def box17503_10_gram685_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram685_run40.bind (run row17503Orientation.signs 3 0xa14242a02180))).map Grid.toRows)
private def box17503_10_gram685_run48 : Option (Grid 11) := box17503_10_gram685_run48Rows.map Grid.ofRows
private theorem box17503_10_gram685_run48_eq : (box17503_10_gram685_run40.bind (run row17503Orientation.signs 3 0xa14242a02180)) = box17503_10_gram685_run48 := by decide +kernel

private theorem box17503_10_gram685_run : box17503_10_gram679_right.bind (run row17503Orientation.signs 51 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8519891a4619495a36052938143819081a371a980648091a850a886a791a47183508387a184a1a981a081908140818031) = box17503_10_gram685_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8519891a4619495a36052938143819081a371a980648091a850a886a791a47183508387a184a1a981a081908140818031 box17503_10_gram685_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8519891a4619495a36052938143819081a371a980648091a850a886a791a47183 box17503_10_gram685_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8519891a4619495a36052938143819081 box17503_10_gram685_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8 box17503_10_gram685_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a1 box17503_10_gram685_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa14242a0218021304296a28592a3a253824032404296 box17503_10_gram685_run40_eq (box17503_10_gram685_run48_eq))))))

def box17503_10_gram685 : Tree 11 := .close 51 0xa14242a0218021304296a28592a3a253824032404296927142516480519891a495a354a354a197819381408186718490a980612053a8519891a4619495a36052938143819081a371a980648091a850a886a791a47183508387a184a1a981a081908140818031
private theorem box17503_10_gram685_checked : box17503_10_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram679_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram685_run (by decide +kernel)

def box17503_10_gram679 : Tree 11 := .split 11 0x904191a4a981408153a891a882a5a28591a484a1a981 1 8 (77426478609897) box17503_10_gram680 box17503_10_gram685
private theorem box17503_10_gram679_checked : box17503_10_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram678_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram679_run box17503_10_gram679_left_eq box17503_10_gram679_right_eq box17503_10_gram680_checked box17503_10_gram685_checked

private theorem box17503_10_gram686_run : box17503_10_gram678_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram678_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram678_right

private def box17503_10_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram678_right 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram686_left : Option (Grid 11) := box17503_10_gram686_leftRows.map Grid.ofRows
private theorem box17503_10_gram686_left_eq : splitChild? row17503Orientation.signs box17503_10_gram678_right 0 0 1 8 (77426478609897) false = box17503_10_gram686_left := by decide +kernel

private def box17503_10_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram678_right 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram686_right : Option (Grid 11) := box17503_10_gram686_rightRows.map Grid.ofRows
private theorem box17503_10_gram686_right_eq : splitChild? row17503Orientation.signs box17503_10_gram678_right 0 0 1 8 (77426478609897) true = box17503_10_gram686_right := by decide +kernel

private def box17503_10_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram686_left.bind (run row17503Orientation.signs 8 0x904191a4a981408191a484a1a981708187318031))).map Grid.toRows)
private def box17503_10_gram687_run0 : Option (Grid 11) := box17503_10_gram687_run0Rows.map Grid.ofRows
private theorem box17503_10_gram687_run0_eq : (box17503_10_gram686_left.bind (run row17503Orientation.signs 8 0x904191a4a981408191a484a1a981708187318031)) = box17503_10_gram687_run0 := by decide +kernel

private def box17503_10_gram687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram687_run0.bind (run row17503Orientation.signs 2 0x904191a4))).map Grid.toRows)
private def box17503_10_gram687_run8 : Option (Grid 11) := box17503_10_gram687_run8Rows.map Grid.ofRows
private theorem box17503_10_gram687_run8_eq : (box17503_10_gram687_run0.bind (run row17503Orientation.signs 2 0x904191a4)) = box17503_10_gram687_run8 := by decide +kernel

private theorem box17503_10_gram687_run : box17503_10_gram686_left.bind (run row17503Orientation.signs 10 0x904191a4a981408191a484a1a981708187318031) = box17503_10_gram687_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x904191a4a981408191a484a1a981708187318031 box17503_10_gram687_run0_eq (box17503_10_gram687_run8_eq)

private def box17503_10_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram687_run8 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram687_left : Option (Grid 11) := box17503_10_gram687_leftRows.map Grid.ofRows
private theorem box17503_10_gram687_left_eq : splitChild? row17503Orientation.signs box17503_10_gram687_run8 0 0 1 10 (186420925855643) false = box17503_10_gram687_left := by decide +kernel

private def box17503_10_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram687_run8 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram687_right : Option (Grid 11) := box17503_10_gram687_rightRows.map Grid.ofRows
private theorem box17503_10_gram687_right_eq : splitChild? row17503Orientation.signs box17503_10_gram687_run8 0 0 1 10 (186420925855643) true = box17503_10_gram687_right := by decide +kernel

private def box17503_10_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram687_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a940a920a28591a491a2905292a1908182a021a0a9409076a28591a470a46052408184a082a0a9809580a25050a840a19781a0819081))).map Grid.toRows)
private def box17503_10_gram688_run0 : Option (Grid 11) := box17503_10_gram688_run0Rows.map Grid.ofRows
private theorem box17503_10_gram688_run0_eq : (box17503_10_gram687_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a940a920a28591a491a2905292a1908182a021a0a9409076a28591a470a46052408184a082a0a9809580a25050a840a19781a0819081)) = box17503_10_gram688_run0 := by decide +kernel

private def box17503_10_gram688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram688_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a940a920a28591a491a2905292a1908182a021a0a9409076a28591a470a46052408184a082a0))).map Grid.toRows)
private def box17503_10_gram688_run8 : Option (Grid 11) := box17503_10_gram688_run8Rows.map Grid.ofRows
private theorem box17503_10_gram688_run8_eq : (box17503_10_gram688_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a940a920a28591a491a2905292a1908182a021a0a9409076a28591a470a46052408184a082a0)) = box17503_10_gram688_run8 := by decide +kernel

private def box17503_10_gram688_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram688_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a940a920a28591a491a2905292a1908182a021a0a940))).map Grid.toRows)
private def box17503_10_gram688_run16 : Option (Grid 11) := box17503_10_gram688_run16Rows.map Grid.ofRows
private theorem box17503_10_gram688_run16_eq : (box17503_10_gram688_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a940a920a28591a491a2905292a1908182a021a0a940)) = box17503_10_gram688_run16 := by decide +kernel

private def box17503_10_gram688_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram688_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a940a920a285))).map Grid.toRows)
private def box17503_10_gram688_run24 : Option (Grid 11) := box17503_10_gram688_run24Rows.map Grid.ofRows
private theorem box17503_10_gram688_run24_eq : (box17503_10_gram688_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a940a920a285)) = box17503_10_gram688_run24 := by decide +kernel

private def box17503_10_gram688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram688_run24.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_10_gram688_run32 : Option (Grid 11) := box17503_10_gram688_run32Rows.map Grid.ofRows
private theorem box17503_10_gram688_run32_eq : (box17503_10_gram688_run24.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_10_gram688_run32 := by decide +kernel

private theorem box17503_10_gram688_run : box17503_10_gram687_left.bind (run row17503Orientation.signs 33 0x90a2a092905292a1908121a0a940a920a28591a491a2905292a1908182a021a0a9409076a28591a470a46052408184a082a0a9809580a25050a840a19781a0819081) = box17503_10_gram688_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x90a2a092905292a1908121a0a940a920a28591a491a2905292a1908182a021a0a9409076a28591a470a46052408184a082a0a9809580a25050a840a19781a0819081 box17503_10_gram688_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x90a2a092905292a1908121a0a940a920a28591a491a2905292a1908182a021a0a9409076a28591a470a46052408184a082a0 box17503_10_gram688_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x90a2a092905292a1908121a0a940a920a28591a491a2905292a1908182a021a0a940 box17503_10_gram688_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x90a2a092905292a1908121a0a940a920a285 box17503_10_gram688_run24_eq (box17503_10_gram688_run32_eq))))

def box17503_10_gram688 : Tree 11 := .close 33 0x90a2a092905292a1908121a0a940a920a28591a491a2905292a1908182a021a0a9409076a28591a470a46052408184a082a0a9809580a25050a840a19781a0819081
private theorem box17503_10_gram688_checked : box17503_10_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram687_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram688_run (by decide +kernel)

private def box17503_10_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram687_right.bind (run row17503Orientation.signs 8 0xa042429692a1648086a791a4a67184a042a0a98061209081408184a021a0a28591a482a0a980a28560529081408182a050a887a184a1a081a041))).map Grid.toRows)
private def box17503_10_gram689_run0 : Option (Grid 11) := box17503_10_gram689_run0Rows.map Grid.ofRows
private theorem box17503_10_gram689_run0_eq : (box17503_10_gram687_right.bind (run row17503Orientation.signs 8 0xa042429692a1648086a791a4a67184a042a0a98061209081408184a021a0a28591a482a0a980a28560529081408182a050a887a184a1a081a041)) = box17503_10_gram689_run0 := by decide +kernel

private def box17503_10_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram689_run0.bind (run row17503Orientation.signs 8 0xa042429692a1648086a791a4a67184a042a0a98061209081408184a021a0a28591a482a0a980a2856052))).map Grid.toRows)
private def box17503_10_gram689_run8 : Option (Grid 11) := box17503_10_gram689_run8Rows.map Grid.ofRows
private theorem box17503_10_gram689_run8_eq : (box17503_10_gram689_run0.bind (run row17503Orientation.signs 8 0xa042429692a1648086a791a4a67184a042a0a98061209081408184a021a0a28591a482a0a980a2856052)) = box17503_10_gram689_run8 := by decide +kernel

private def box17503_10_gram689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram689_run8.bind (run row17503Orientation.signs 8 0xa042429692a1648086a791a4a67184a042a0a980612090814081))).map Grid.toRows)
private def box17503_10_gram689_run16 : Option (Grid 11) := box17503_10_gram689_run16Rows.map Grid.ofRows
private theorem box17503_10_gram689_run16_eq : (box17503_10_gram689_run8.bind (run row17503Orientation.signs 8 0xa042429692a1648086a791a4a67184a042a0a980612090814081)) = box17503_10_gram689_run16 := by decide +kernel

private def box17503_10_gram689_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram689_run16.bind (run row17503Orientation.signs 5 0xa042429692a1648086a7))).map Grid.toRows)
private def box17503_10_gram689_run24 : Option (Grid 11) := box17503_10_gram689_run24Rows.map Grid.ofRows
private theorem box17503_10_gram689_run24_eq : (box17503_10_gram689_run16.bind (run row17503Orientation.signs 5 0xa042429692a1648086a7)) = box17503_10_gram689_run24 := by decide +kernel

private theorem box17503_10_gram689_run : box17503_10_gram687_right.bind (run row17503Orientation.signs 29 0xa042429692a1648086a791a4a67184a042a0a98061209081408184a021a0a28591a482a0a980a28560529081408182a050a887a184a1a081a041) = box17503_10_gram689_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa042429692a1648086a791a4a67184a042a0a98061209081408184a021a0a28591a482a0a980a28560529081408182a050a887a184a1a081a041 box17503_10_gram689_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa042429692a1648086a791a4a67184a042a0a98061209081408184a021a0a28591a482a0a980a2856052 box17503_10_gram689_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa042429692a1648086a791a4a67184a042a0a980612090814081 box17503_10_gram689_run16_eq (box17503_10_gram689_run24_eq)))

def box17503_10_gram689 : Tree 11 := .close 29 0xa042429692a1648086a791a4a67184a042a0a98061209081408184a021a0a28591a482a0a980a28560529081408182a050a887a184a1a081a041
private theorem box17503_10_gram689_checked : box17503_10_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram687_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram689_run (by decide +kernel)

def box17503_10_gram687 : Tree 11 := .split 10 0x904191a4a981408191a484a1a981708187318031 1 10 (186420925855643) box17503_10_gram688 box17503_10_gram689
private theorem box17503_10_gram687_checked : box17503_10_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram686_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram687_run box17503_10_gram687_left_eq box17503_10_gram687_right_eq box17503_10_gram688_checked box17503_10_gram689_checked

private def box17503_10_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram686_right.bind (run row17503Orientation.signs 8 0x908191a4a9809081904191a4a981408191a484a1a9818031))).map Grid.toRows)
private def box17503_10_gram690_run0 : Option (Grid 11) := box17503_10_gram690_run0Rows.map Grid.ofRows
private theorem box17503_10_gram690_run0_eq : (box17503_10_gram686_right.bind (run row17503Orientation.signs 8 0x908191a4a9809081904191a4a981408191a484a1a9818031)) = box17503_10_gram690_run0 := by decide +kernel

private def box17503_10_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram690_run0.bind (run row17503Orientation.signs 4 0x908191a4a9809081))).map Grid.toRows)
private def box17503_10_gram690_run8 : Option (Grid 11) := box17503_10_gram690_run8Rows.map Grid.ofRows
private theorem box17503_10_gram690_run8_eq : (box17503_10_gram690_run0.bind (run row17503Orientation.signs 4 0x908191a4a9809081)) = box17503_10_gram690_run8 := by decide +kernel

private theorem box17503_10_gram690_run : box17503_10_gram686_right.bind (run row17503Orientation.signs 12 0x908191a4a9809081904191a4a981408191a484a1a9818031) = box17503_10_gram690_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x908191a4a9809081904191a4a981408191a484a1a9818031 box17503_10_gram690_run0_eq (box17503_10_gram690_run8_eq)

private def box17503_10_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram690_run8 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram690_left : Option (Grid 11) := box17503_10_gram690_leftRows.map Grid.ofRows
private theorem box17503_10_gram690_left_eq : splitChild? row17503Orientation.signs box17503_10_gram690_run8 0 0 1 10 (186420925855643) false = box17503_10_gram690_left := by decide +kernel

private def box17503_10_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram690_run8 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram690_right : Option (Grid 11) := box17503_10_gram690_rightRows.map Grid.ofRows
private theorem box17503_10_gram690_right_eq : splitChild? row17503Orientation.signs box17503_10_gram690_run8 0 0 1 10 (186420925855643) true = box17503_10_gram690_right := by decide +kernel

private def box17503_10_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram690_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
private def box17503_10_gram691_run0 : Option (Grid 11) := box17503_10_gram691_run0Rows.map Grid.ofRows
private theorem box17503_10_gram691_run0_eq : (box17503_10_gram690_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_10_gram691_run0 := by decide +kernel

private theorem box17503_10_gram691_run : box17503_10_gram690_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_10_gram691_run0 :=
  box17503_10_gram691_run0_eq

private def box17503_10_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram691_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram691_left : Option (Grid 11) := box17503_10_gram691_leftRows.map Grid.ofRows
private theorem box17503_10_gram691_left_eq : splitChild? row17503Orientation.signs box17503_10_gram691_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram691_left := by decide +kernel

private def box17503_10_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram691_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram691_right : Option (Grid 11) := box17503_10_gram691_rightRows.map Grid.ofRows
private theorem box17503_10_gram691_right_eq : splitChild? row17503Orientation.signs box17503_10_gram691_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram691_right := by decide +kernel

private def box17503_10_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram691_left.bind (run row17503Orientation.signs 8 0x61946480612091a4605253a891a850a886a782a5718387a184a1a980))).map Grid.toRows)
private def box17503_10_gram692_run0 : Option (Grid 11) := box17503_10_gram692_run0Rows.map Grid.ofRows
private theorem box17503_10_gram692_run0_eq : (box17503_10_gram691_left.bind (run row17503Orientation.signs 8 0x61946480612091a4605253a891a850a886a782a5718387a184a1a980)) = box17503_10_gram692_run0 := by decide +kernel

private def box17503_10_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram692_run0.bind (run row17503Orientation.signs 6 0x61946480612091a4605253a8))).map Grid.toRows)
private def box17503_10_gram692_run8 : Option (Grid 11) := box17503_10_gram692_run8Rows.map Grid.ofRows
private theorem box17503_10_gram692_run8_eq : (box17503_10_gram692_run0.bind (run row17503Orientation.signs 6 0x61946480612091a4605253a8)) = box17503_10_gram692_run8 := by decide +kernel

private theorem box17503_10_gram692_run : box17503_10_gram691_left.bind (run row17503Orientation.signs 14 0x61946480612091a4605253a891a850a886a782a5718387a184a1a980) = box17503_10_gram692_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x61946480612091a4605253a891a850a886a782a5718387a184a1a980 box17503_10_gram692_run0_eq (box17503_10_gram692_run8_eq)

private def box17503_10_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram692_run8 0 0 1 8 (89578455714537) false).map Grid.toRows)
private def box17503_10_gram692_left : Option (Grid 11) := box17503_10_gram692_leftRows.map Grid.ofRows
private theorem box17503_10_gram692_left_eq : splitChild? row17503Orientation.signs box17503_10_gram692_run8 0 0 1 8 (89578455714537) false = box17503_10_gram692_left := by decide +kernel

private def box17503_10_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram692_run8 0 0 1 8 (89578455714537) true).map Grid.toRows)
private def box17503_10_gram692_right : Option (Grid 11) := box17503_10_gram692_rightRows.map Grid.ofRows
private theorem box17503_10_gram692_right_eq : splitChild? row17503Orientation.signs box17503_10_gram692_run8 0 0 1 8 (89578455714537) true = box17503_10_gram692_right := by decide +kernel

private def box17503_10_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram692_left.bind (run row17503Orientation.signs 8 0x90626052927121802150652051a850a85198608495a384a197819381a0819081408186718031))).map Grid.toRows)
private def box17503_10_gram693_run0 : Option (Grid 11) := box17503_10_gram693_run0Rows.map Grid.ofRows
private theorem box17503_10_gram693_run0_eq : (box17503_10_gram692_left.bind (run row17503Orientation.signs 8 0x90626052927121802150652051a850a85198608495a384a197819381a0819081408186718031)) = box17503_10_gram693_run0 := by decide +kernel

private def box17503_10_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram693_run0.bind (run row17503Orientation.signs 8 0x90626052927121802150652051a850a85198608495a3))).map Grid.toRows)
private def box17503_10_gram693_run8 : Option (Grid 11) := box17503_10_gram693_run8Rows.map Grid.ofRows
private theorem box17503_10_gram693_run8_eq : (box17503_10_gram693_run0.bind (run row17503Orientation.signs 8 0x90626052927121802150652051a850a85198608495a3)) = box17503_10_gram693_run8 := by decide +kernel

private def box17503_10_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram693_run8.bind (run row17503Orientation.signs 3 0x906260529271))).map Grid.toRows)
private def box17503_10_gram693_run16 : Option (Grid 11) := box17503_10_gram693_run16Rows.map Grid.ofRows
private theorem box17503_10_gram693_run16_eq : (box17503_10_gram693_run8.bind (run row17503Orientation.signs 3 0x906260529271)) = box17503_10_gram693_run16 := by decide +kernel

private theorem box17503_10_gram693_run : box17503_10_gram692_left.bind (run row17503Orientation.signs 19 0x90626052927121802150652051a850a85198608495a384a197819381a0819081408186718031) = box17503_10_gram693_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90626052927121802150652051a850a85198608495a384a197819381a0819081408186718031 box17503_10_gram693_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90626052927121802150652051a850a85198608495a3 box17503_10_gram693_run8_eq (box17503_10_gram693_run16_eq))

def box17503_10_gram693 : Tree 11 := .close 19 0x90626052927121802150652051a850a85198608495a384a197819381a0819081408186718031
private theorem box17503_10_gram693_checked : box17503_10_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram692_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram693_run (by decide +kernel)

private def box17503_10_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram692_right.bind (run row17503Orientation.signs 8 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a9819781a3819381a081408186718031))).map Grid.toRows)
private def box17503_10_gram694_run0 : Option (Grid 11) := box17503_10_gram694_run0Rows.map Grid.ofRows
private theorem box17503_10_gram694_run0_eq : (box17503_10_gram692_right.bind (run row17503Orientation.signs 8 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a9819781a3819381a081408186718031)) = box17503_10_gram694_run0 := by decide +kernel

private def box17503_10_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram694_run0.bind (run row17503Orientation.signs 8 0x906260529081927121802150652050a8519891a4608495a3718387a184a1))).map Grid.toRows)
private def box17503_10_gram694_run8 : Option (Grid 11) := box17503_10_gram694_run8Rows.map Grid.ofRows
private theorem box17503_10_gram694_run8_eq : (box17503_10_gram694_run0.bind (run row17503Orientation.signs 8 0x906260529081927121802150652050a8519891a4608495a3718387a184a1)) = box17503_10_gram694_run8 := by decide +kernel

private def box17503_10_gram694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram694_run8.bind (run row17503Orientation.signs 7 0x9062605290819271218021506520))).map Grid.toRows)
private def box17503_10_gram694_run16 : Option (Grid 11) := box17503_10_gram694_run16Rows.map Grid.ofRows
private theorem box17503_10_gram694_run16_eq : (box17503_10_gram694_run8.bind (run row17503Orientation.signs 7 0x9062605290819271218021506520)) = box17503_10_gram694_run16 := by decide +kernel

private theorem box17503_10_gram694_run : box17503_10_gram692_right.bind (run row17503Orientation.signs 23 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a9819781a3819381a081408186718031) = box17503_10_gram694_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a9819781a3819381a081408186718031 box17503_10_gram694_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x906260529081927121802150652050a8519891a4608495a3718387a184a1 box17503_10_gram694_run8_eq (box17503_10_gram694_run16_eq))

def box17503_10_gram694 : Tree 11 := .close 23 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a9819781a3819381a081408186718031
private theorem box17503_10_gram694_checked : box17503_10_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram692_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram694_run (by decide +kernel)

def box17503_10_gram692 : Tree 11 := .split 14 0x61946480612091a4605253a891a850a886a782a5718387a184a1a980 1 8 (89578455714537) box17503_10_gram693 box17503_10_gram694
private theorem box17503_10_gram692_checked : box17503_10_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram691_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram692_run box17503_10_gram692_left_eq box17503_10_gram692_right_eq box17503_10_gram693_checked box17503_10_gram694_checked

private def box17503_10_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram691_right.bind (run row17503Orientation.signs 8 0x3210906292a121a0a28582a0a285605282a050a8a081))).map Grid.toRows)
private def box17503_10_gram695_run0 : Option (Grid 11) := box17503_10_gram695_run0Rows.map Grid.ofRows
private theorem box17503_10_gram695_run0_eq : (box17503_10_gram691_right.bind (run row17503Orientation.signs 8 0x3210906292a121a0a28582a0a285605282a050a8a081)) = box17503_10_gram695_run0 := by decide +kernel

private def box17503_10_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram695_run0.bind (run row17503Orientation.signs 3 0x3210906292a1))).map Grid.toRows)
private def box17503_10_gram695_run8 : Option (Grid 11) := box17503_10_gram695_run8Rows.map Grid.ofRows
private theorem box17503_10_gram695_run8_eq : (box17503_10_gram695_run0.bind (run row17503Orientation.signs 3 0x3210906292a1)) = box17503_10_gram695_run8 := by decide +kernel

private theorem box17503_10_gram695_run : box17503_10_gram691_right.bind (run row17503Orientation.signs 11 0x3210906292a121a0a28582a0a285605282a050a8a081) = box17503_10_gram695_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x3210906292a121a0a28582a0a285605282a050a8a081 box17503_10_gram695_run0_eq (box17503_10_gram695_run8_eq)

private def box17503_10_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram695_run8 0 0 1 8 (89578455714537) false).map Grid.toRows)
private def box17503_10_gram695_left : Option (Grid 11) := box17503_10_gram695_leftRows.map Grid.ofRows
private theorem box17503_10_gram695_left_eq : splitChild? row17503Orientation.signs box17503_10_gram695_run8 0 0 1 8 (89578455714537) false = box17503_10_gram695_left := by decide +kernel

private def box17503_10_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram695_run8 0 0 1 8 (89578455714537) true).map Grid.toRows)
private def box17503_10_gram695_right : Option (Grid 11) := box17503_10_gram695_rightRows.map Grid.ofRows
private theorem box17503_10_gram695_right_eq : splitChild? row17503Orientation.signs box17503_10_gram695_run8 0 0 1 8 (89578455714537) true = box17503_10_gram695_right := by decide +kernel

private def box17503_10_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram695_left.bind (run row17503Orientation.signs 8 0x90a2a09290529281908182a021a0a9809580a920918492a384a1a3819381a08190818031))).map Grid.toRows)
private def box17503_10_gram696_run0 : Option (Grid 11) := box17503_10_gram696_run0Rows.map Grid.ofRows
private theorem box17503_10_gram696_run0_eq : (box17503_10_gram695_left.bind (run row17503Orientation.signs 8 0x90a2a09290529281908182a021a0a9809580a920918492a384a1a3819381a08190818031)) = box17503_10_gram696_run0 := by decide +kernel

private def box17503_10_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram696_run0.bind (run row17503Orientation.signs 8 0x90a2a09290529281908182a021a0a9809580a920))).map Grid.toRows)
private def box17503_10_gram696_run8 : Option (Grid 11) := box17503_10_gram696_run8Rows.map Grid.ofRows
private theorem box17503_10_gram696_run8_eq : (box17503_10_gram696_run0.bind (run row17503Orientation.signs 8 0x90a2a09290529281908182a021a0a9809580a920)) = box17503_10_gram696_run8 := by decide +kernel

private def box17503_10_gram696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram696_run8.bind (run row17503Orientation.signs 2 0x90a2a092))).map Grid.toRows)
private def box17503_10_gram696_run16 : Option (Grid 11) := box17503_10_gram696_run16Rows.map Grid.ofRows
private theorem box17503_10_gram696_run16_eq : (box17503_10_gram696_run8.bind (run row17503Orientation.signs 2 0x90a2a092)) = box17503_10_gram696_run16 := by decide +kernel

private theorem box17503_10_gram696_run : box17503_10_gram695_left.bind (run row17503Orientation.signs 18 0x90a2a09290529281908182a021a0a9809580a920918492a384a1a3819381a08190818031) = box17503_10_gram696_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90a2a09290529281908182a021a0a9809580a920918492a384a1a3819381a08190818031 box17503_10_gram696_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2a09290529281908182a021a0a9809580a920 box17503_10_gram696_run8_eq (box17503_10_gram696_run16_eq))

def box17503_10_gram696 : Tree 11 := .close 18 0x90a2a09290529281908182a021a0a9809580a920918492a384a1a3819381a08190818031
private theorem box17503_10_gram696_checked : box17503_10_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram695_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram696_run (by decide +kernel)

private def box17503_10_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram695_right.bind (run row17503Orientation.signs 8 0xa19491a2a9802180a92092a3a981a3819381a08190818031))).map Grid.toRows)
private def box17503_10_gram697_run0 : Option (Grid 11) := box17503_10_gram697_run0Rows.map Grid.ofRows
private theorem box17503_10_gram697_run0_eq : (box17503_10_gram695_right.bind (run row17503Orientation.signs 8 0xa19491a2a9802180a92092a3a981a3819381a08190818031)) = box17503_10_gram697_run0 := by decide +kernel

private def box17503_10_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram697_run0.bind (run row17503Orientation.signs 4 0xa19491a2a9802180))).map Grid.toRows)
private def box17503_10_gram697_run8 : Option (Grid 11) := box17503_10_gram697_run8Rows.map Grid.ofRows
private theorem box17503_10_gram697_run8_eq : (box17503_10_gram697_run0.bind (run row17503Orientation.signs 4 0xa19491a2a9802180)) = box17503_10_gram697_run8 := by decide +kernel

private theorem box17503_10_gram697_run : box17503_10_gram695_right.bind (run row17503Orientation.signs 12 0xa19491a2a9802180a92092a3a981a3819381a08190818031) = box17503_10_gram697_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa19491a2a9802180a92092a3a981a3819381a08190818031 box17503_10_gram697_run0_eq (box17503_10_gram697_run8_eq)

def box17503_10_gram697 : Tree 11 := .close 12 0xa19491a2a9802180a92092a3a981a3819381a08190818031
private theorem box17503_10_gram697_checked : box17503_10_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram695_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram697_run (by decide +kernel)

def box17503_10_gram695 : Tree 11 := .split 11 0x3210906292a121a0a28582a0a285605282a050a8a081 1 8 (89578455714537) box17503_10_gram696 box17503_10_gram697
private theorem box17503_10_gram695_checked : box17503_10_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram691_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram695_run box17503_10_gram695_left_eq box17503_10_gram695_right_eq box17503_10_gram696_checked box17503_10_gram697_checked

def box17503_10_gram691 : Tree 11 := .split 1 0xa031 8 10 (-111268983051704) box17503_10_gram692 box17503_10_gram695
private theorem box17503_10_gram691_checked : box17503_10_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram690_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram691_run box17503_10_gram691_left_eq box17503_10_gram691_right_eq box17503_10_gram692_checked box17503_10_gram695_checked

private def box17503_10_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram690_right.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a3605254a19781438190814081a3718490a980648053a891a851a890a850a886a791a451a4718387a184a1a381a041a031a980))).map Grid.toRows)
private def box17503_10_gram698_run0 : Option (Grid 11) := box17503_10_gram698_run0Rows.map Grid.ofRows
private theorem box17503_10_gram698_run0_eq : (box17503_10_gram690_right.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a3605254a19781438190814081a3718490a980648053a891a851a890a850a886a791a451a4718387a184a1a381a041a031a980)) = box17503_10_gram698_run0 := by decide +kernel

private def box17503_10_gram698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram698_run0.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a3605254a19781438190814081a3718490a980648053a891a851a890a850a886a791a4))).map Grid.toRows)
private def box17503_10_gram698_run8 : Option (Grid 11) := box17503_10_gram698_run8Rows.map Grid.ofRows
private theorem box17503_10_gram698_run8_eq : (box17503_10_gram698_run0.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a3605254a19781438190814081a3718490a980648053a891a851a890a850a886a791a4)) = box17503_10_gram698_run8 := by decide +kernel

private def box17503_10_gram698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram698_run8.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a3605254a19781438190814081a3718490a980))).map Grid.toRows)
private def box17503_10_gram698_run16 : Option (Grid 11) := box17503_10_gram698_run16Rows.map Grid.ofRows
private theorem box17503_10_gram698_run16_eq : (box17503_10_gram698_run8.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a3605254a19781438190814081a3718490a980)) = box17503_10_gram698_run16 := by decide +kernel

private def box17503_10_gram698_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram698_run16.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a36052))).map Grid.toRows)
private def box17503_10_gram698_run24 : Option (Grid 11) := box17503_10_gram698_run24Rows.map Grid.ofRows
private theorem box17503_10_gram698_run24_eq : (box17503_10_gram698_run16.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a36052)) = box17503_10_gram698_run24 := by decide +kernel

private def box17503_10_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram698_run24.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a46194609490629081408192714251))).map Grid.toRows)
private def box17503_10_gram698_run32 : Option (Grid 11) := box17503_10_gram698_run32Rows.map Grid.ofRows
private theorem box17503_10_gram698_run32_eq : (box17503_10_gram698_run24.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a46194609490629081408192714251)) = box17503_10_gram698_run32 := by decide +kernel

private def box17503_10_gram698_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram698_run32.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a94186908490918061808260824061304296))).map Grid.toRows)
private def box17503_10_gram698_run40 : Option (Grid 11) := box17503_10_gram698_run40Rows.map Grid.ofRows
private theorem box17503_10_gram698_run40_eq : (box17503_10_gram698_run32.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a94186908490918061808260824061304296)) = box17503_10_gram698_run40 := by decide +kernel

private def box17503_10_gram698_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram698_run40.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a941))).map Grid.toRows)
private def box17503_10_gram698_run48 : Option (Grid 11) := box17503_10_gram698_run48Rows.map Grid.ofRows
private theorem box17503_10_gram698_run48_eq : (box17503_10_gram698_run40.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a941)) = box17503_10_gram698_run48 := by decide +kernel

private def box17503_10_gram698_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram698_run48.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a3))).map Grid.toRows)
private def box17503_10_gram698_run56 : Option (Grid 11) := box17503_10_gram698_run56Rows.map Grid.ofRows
private theorem box17503_10_gram698_run56_eq : (box17503_10_gram698_run48.bind (run row17503Orientation.signs 8 0xa041a0212130a210321032a921964096a285928591a46194609495a3)) = box17503_10_gram698_run56 := by decide +kernel

private def box17503_10_gram698_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram698_run56.bind (run row17503Orientation.signs 6 0xa041a0212130a210321032a9))).map Grid.toRows)
private def box17503_10_gram698_run64 : Option (Grid 11) := box17503_10_gram698_run64Rows.map Grid.ofRows
private theorem box17503_10_gram698_run64_eq : (box17503_10_gram698_run56.bind (run row17503Orientation.signs 6 0xa041a0212130a210321032a9)) = box17503_10_gram698_run64 := by decide +kernel

private theorem box17503_10_gram698_run : box17503_10_gram690_right.bind (run row17503Orientation.signs 70 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a3605254a19781438190814081a3718490a980648053a891a851a890a850a886a791a451a4718387a184a1a381a041a031a980) = box17503_10_gram698_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a3605254a19781438190814081a3718490a980648053a891a851a890a850a886a791a451a4718387a184a1a381a041a031a980 box17503_10_gram698_run0_eq (run_from_eq row17503Orientation.signs 8 54 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a3605254a19781438190814081a3718490a980648053a891a851a890a850a886a791a4 box17503_10_gram698_run8_eq (run_from_eq row17503Orientation.signs 8 46 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a3605254a19781438190814081a3718490a980 box17503_10_gram698_run16_eq (run_from_eq row17503Orientation.signs 8 38 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a36052 box17503_10_gram698_run24_eq (run_from_eq row17503Orientation.signs 8 30 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a46194609490629081408192714251 box17503_10_gram698_run32_eq (run_from_eq row17503Orientation.signs 8 22 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a94186908490918061808260824061304296 box17503_10_gram698_run40_eq (run_from_eq row17503Orientation.signs 8 14 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a941 box17503_10_gram698_run48_eq (run_from_eq row17503Orientation.signs 8 6 0xa041a0212130a210321032a921964096a285928591a46194609495a3 box17503_10_gram698_run56_eq (box17503_10_gram698_run64_eq))))))))

def box17503_10_gram698 : Tree 11 := .close 70 0xa041a0212130a210321032a921964096a285928591a46194609495a39062938190816081408192719761a9418690849091806180826082406130429691a461946094906290814081927142518490a980648091a451a4608454a3605254a19781438190814081a3718490a980648053a891a851a890a850a886a791a451a4718387a184a1a381a041a031a980
private theorem box17503_10_gram698_checked : box17503_10_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram690_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram698_run (by decide +kernel)

def box17503_10_gram690 : Tree 11 := .split 12 0x908191a4a9809081904191a4a981408191a484a1a9818031 1 10 (186420925855643) box17503_10_gram691 box17503_10_gram698
private theorem box17503_10_gram690_checked : box17503_10_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram686_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram690_run box17503_10_gram690_left_eq box17503_10_gram690_right_eq box17503_10_gram691_checked box17503_10_gram698_checked

def box17503_10_gram686 : Tree 11 := .split 0 0x0 1 8 (77426478609897) box17503_10_gram687 box17503_10_gram690
private theorem box17503_10_gram686_checked : box17503_10_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram678_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram686_run box17503_10_gram686_left_eq box17503_10_gram686_right_eq box17503_10_gram687_checked box17503_10_gram690_checked

def box17503_10_gram678 : Tree 11 := .split 3 0xa371a041a031 8 10 (-123794306852361) box17503_10_gram679 box17503_10_gram686
theorem box17503_10_gram678_checked : box17503_10_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram652_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram678_run box17503_10_gram678_left_eq box17503_10_gram678_right_eq box17503_10_gram679_checked box17503_10_gram686_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
