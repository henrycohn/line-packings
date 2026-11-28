module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram571_run : box17503_9_gram570_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram570_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram570_left

private def box17503_9_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram570_left 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram571_left : Option (Grid 11) := box17503_9_gram571_leftRows.map Grid.ofRows
private theorem box17503_9_gram571_left_eq : splitChild? row17503Orientation.signs box17503_9_gram570_left 0 0 8 10 (-123071375937893) false = box17503_9_gram571_left := by decide +kernel

private def box17503_9_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram570_left 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram571_right : Option (Grid 11) := box17503_9_gram571_rightRows.map Grid.ofRows
private theorem box17503_9_gram571_right_eq : splitChild? row17503Orientation.signs box17503_9_gram570_left 0 0 8 10 (-123071375937893) true = box17503_9_gram571_right := by decide +kernel

private def box17503_9_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram571_left.bind (run row17503Orientation.signs 6 0x91a4a981408182a5a28584a1))).map Grid.toRows)
private def box17503_9_gram572_run0 : Option (Grid 11) := box17503_9_gram572_run0Rows.map Grid.ofRows
private theorem box17503_9_gram572_run0_eq : (box17503_9_gram571_left.bind (run row17503Orientation.signs 6 0x91a4a981408182a5a28584a1)) = box17503_9_gram572_run0 := by decide +kernel

private theorem box17503_9_gram572_run : box17503_9_gram571_left.bind (run row17503Orientation.signs 6 0x91a4a981408182a5a28584a1) = box17503_9_gram572_run0 :=
  box17503_9_gram572_run0_eq

private def box17503_9_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram572_run0 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram572_left : Option (Grid 11) := box17503_9_gram572_leftRows.map Grid.ofRows
private theorem box17503_9_gram572_left_eq : splitChild? row17503Orientation.signs box17503_9_gram572_run0 0 0 1 8 (76568496231627) false = box17503_9_gram572_left := by decide +kernel

private def box17503_9_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram572_run0 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram572_right : Option (Grid 11) := box17503_9_gram572_rightRows.map Grid.ofRows
private theorem box17503_9_gram572_right_eq : splitChild? row17503Orientation.signs box17503_9_gram572_run0 0 0 1 8 (76568496231627) true = box17503_9_gram572_right := by decide +kernel

private def box17503_9_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram572_left.bind (run row17503Orientation.signs 8 0x9081428092a491a44281a98042a19081421091a451834081a980218053a884a1a38190418031))).map Grid.toRows)
private def box17503_9_gram573_run0 : Option (Grid 11) := box17503_9_gram573_run0Rows.map Grid.ofRows
private theorem box17503_9_gram573_run0_eq : (box17503_9_gram572_left.bind (run row17503Orientation.signs 8 0x9081428092a491a44281a98042a19081421091a451834081a980218053a884a1a38190418031)) = box17503_9_gram573_run0 := by decide +kernel

private def box17503_9_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram573_run0.bind (run row17503Orientation.signs 8 0x9081428092a491a44281a98042a19081421091a45183))).map Grid.toRows)
private def box17503_9_gram573_run8 : Option (Grid 11) := box17503_9_gram573_run8Rows.map Grid.ofRows
private theorem box17503_9_gram573_run8_eq : (box17503_9_gram573_run0.bind (run row17503Orientation.signs 8 0x9081428092a491a44281a98042a19081421091a45183)) = box17503_9_gram573_run8 := by decide +kernel

private def box17503_9_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram573_run8.bind (run row17503Orientation.signs 3 0x9081428092a4))).map Grid.toRows)
private def box17503_9_gram573_run16 : Option (Grid 11) := box17503_9_gram573_run16Rows.map Grid.ofRows
private theorem box17503_9_gram573_run16_eq : (box17503_9_gram573_run8.bind (run row17503Orientation.signs 3 0x9081428092a4)) = box17503_9_gram573_run16 := by decide +kernel

private theorem box17503_9_gram573_run : box17503_9_gram572_left.bind (run row17503Orientation.signs 19 0x9081428092a491a44281a98042a19081421091a451834081a980218053a884a1a38190418031) = box17503_9_gram573_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9081428092a491a44281a98042a19081421091a451834081a980218053a884a1a38190418031 box17503_9_gram573_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9081428092a491a44281a98042a19081421091a45183 box17503_9_gram573_run8_eq (box17503_9_gram573_run16_eq))

private def box17503_9_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram573_run16 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram573_left : Option (Grid 11) := box17503_9_gram573_leftRows.map Grid.ofRows
private theorem box17503_9_gram573_left_eq : splitChild? row17503Orientation.signs box17503_9_gram573_run16 0 0 1 10 (160793880264098) false = box17503_9_gram573_left := by decide +kernel

private def box17503_9_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram573_run16 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram573_right : Option (Grid 11) := box17503_9_gram573_rightRows.map Grid.ofRows
private theorem box17503_9_gram573_right_eq : splitChild? row17503Orientation.signs box17503_9_gram573_run16 0 0 1 10 (160793880264098) true = box17503_9_gram573_right := by decide +kernel

private def box17503_9_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram573_left.bind (run row17503Orientation.signs 8 0xa940a920a28590529281408184a082a0958050a8a285825484a1a081a041))).map Grid.toRows)
private def box17503_9_gram574_run0 : Option (Grid 11) := box17503_9_gram574_run0Rows.map Grid.ofRows
private theorem box17503_9_gram574_run0_eq : (box17503_9_gram573_left.bind (run row17503Orientation.signs 8 0xa940a920a28590529281408184a082a0958050a8a285825484a1a081a041)) = box17503_9_gram574_run0 := by decide +kernel

private def box17503_9_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram574_run0.bind (run row17503Orientation.signs 7 0xa940a920a28590529281408184a0))).map Grid.toRows)
private def box17503_9_gram574_run8 : Option (Grid 11) := box17503_9_gram574_run8Rows.map Grid.ofRows
private theorem box17503_9_gram574_run8_eq : (box17503_9_gram574_run0.bind (run row17503Orientation.signs 7 0xa940a920a28590529281408184a0)) = box17503_9_gram574_run8 := by decide +kernel

private theorem box17503_9_gram574_run : box17503_9_gram573_left.bind (run row17503Orientation.signs 15 0xa940a920a28590529281408184a082a0958050a8a285825484a1a081a041) = box17503_9_gram574_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa940a920a28590529281408184a082a0958050a8a285825484a1a081a041 box17503_9_gram574_run0_eq (box17503_9_gram574_run8_eq)

def box17503_9_gram574 : Tree 11 := .close 15 0xa940a920a28590529281408184a082a0958050a8a285825484a1a081a041
private theorem box17503_9_gram574_checked : box17503_9_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram573_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram574_run (by decide +kernel)

private def box17503_9_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram573_right.bind (run row17503Orientation.signs 8 0xa09490a2a940a920a285905292819081408182a0958050a8a28591a4825484a154a1a081a041))).map Grid.toRows)
private def box17503_9_gram575_run0 : Option (Grid 11) := box17503_9_gram575_run0Rows.map Grid.ofRows
private theorem box17503_9_gram575_run0_eq : (box17503_9_gram573_right.bind (run row17503Orientation.signs 8 0xa09490a2a940a920a285905292819081408182a0958050a8a28591a4825484a154a1a081a041)) = box17503_9_gram575_run0 := by decide +kernel

private def box17503_9_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram575_run0.bind (run row17503Orientation.signs 8 0xa09490a2a940a920a285905292819081408182a09580))).map Grid.toRows)
private def box17503_9_gram575_run8 : Option (Grid 11) := box17503_9_gram575_run8Rows.map Grid.ofRows
private theorem box17503_9_gram575_run8_eq : (box17503_9_gram575_run0.bind (run row17503Orientation.signs 8 0xa09490a2a940a920a285905292819081408182a09580)) = box17503_9_gram575_run8 := by decide +kernel

private def box17503_9_gram575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram575_run8.bind (run row17503Orientation.signs 3 0xa09490a2a940))).map Grid.toRows)
private def box17503_9_gram575_run16 : Option (Grid 11) := box17503_9_gram575_run16Rows.map Grid.ofRows
private theorem box17503_9_gram575_run16_eq : (box17503_9_gram575_run8.bind (run row17503Orientation.signs 3 0xa09490a2a940)) = box17503_9_gram575_run16 := by decide +kernel

private theorem box17503_9_gram575_run : box17503_9_gram573_right.bind (run row17503Orientation.signs 19 0xa09490a2a940a920a285905292819081408182a0958050a8a28591a4825484a154a1a081a041) = box17503_9_gram575_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa09490a2a940a920a285905292819081408182a0958050a8a28591a4825484a154a1a081a041 box17503_9_gram575_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa09490a2a940a920a285905292819081408182a09580 box17503_9_gram575_run8_eq (box17503_9_gram575_run16_eq))

def box17503_9_gram575 : Tree 11 := .close 19 0xa09490a2a940a920a285905292819081408182a0958050a8a28591a4825484a154a1a081a041
private theorem box17503_9_gram575_checked : box17503_9_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram573_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram575_run (by decide +kernel)

def box17503_9_gram573 : Tree 11 := .split 19 0x9081428092a491a44281a98042a19081421091a451834081a980218053a884a1a38190418031 1 10 (160793880264098) box17503_9_gram574 box17503_9_gram575
private theorem box17503_9_gram573_checked : box17503_9_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram572_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram573_run box17503_9_gram573_left_eq box17503_9_gram573_right_eq box17503_9_gram574_checked box17503_9_gram575_checked

private def box17503_9_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram572_right.bind (run row17503Orientation.signs 8 0x908192a44280428142a1421040819041218091a891a484a1a9818031))).map Grid.toRows)
private def box17503_9_gram576_run0 : Option (Grid 11) := box17503_9_gram576_run0Rows.map Grid.ofRows
private theorem box17503_9_gram576_run0_eq : (box17503_9_gram572_right.bind (run row17503Orientation.signs 8 0x908192a44280428142a1421040819041218091a891a484a1a9818031)) = box17503_9_gram576_run0 := by decide +kernel

private def box17503_9_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram576_run0.bind (run row17503Orientation.signs 6 0x908192a44280428142a14210))).map Grid.toRows)
private def box17503_9_gram576_run8 : Option (Grid 11) := box17503_9_gram576_run8Rows.map Grid.ofRows
private theorem box17503_9_gram576_run8_eq : (box17503_9_gram576_run0.bind (run row17503Orientation.signs 6 0x908192a44280428142a14210)) = box17503_9_gram576_run8 := by decide +kernel

private theorem box17503_9_gram576_run : box17503_9_gram572_right.bind (run row17503Orientation.signs 14 0x908192a44280428142a1421040819041218091a891a484a1a9818031) = box17503_9_gram576_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x908192a44280428142a1421040819041218091a891a484a1a9818031 box17503_9_gram576_run0_eq (box17503_9_gram576_run8_eq)

private def box17503_9_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram576_run8 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram576_left : Option (Grid 11) := box17503_9_gram576_leftRows.map Grid.ofRows
private theorem box17503_9_gram576_left_eq : splitChild? row17503Orientation.signs box17503_9_gram576_run8 0 0 1 10 (160793880264098) false = box17503_9_gram576_left := by decide +kernel

private def box17503_9_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram576_run8 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram576_right : Option (Grid 11) := box17503_9_gram576_rightRows.map Grid.ofRows
private theorem box17503_9_gram576_right_eq : splitChild? row17503Orientation.signs box17503_9_gram576_run8 0 0 1 10 (160793880264098) true = box17503_9_gram576_right := by decide +kernel

private def box17503_9_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram576_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_9_gram577_run0 : Option (Grid 11) := box17503_9_gram577_run0Rows.map Grid.ofRows
private theorem box17503_9_gram577_run0_eq : (box17503_9_gram576_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_9_gram577_run0 := by decide +kernel

private theorem box17503_9_gram577_run : box17503_9_gram576_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_9_gram577_run0 :=
  box17503_9_gram577_run0_eq

private def box17503_9_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram577_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram577_left : Option (Grid 11) := box17503_9_gram577_leftRows.map Grid.ofRows
private theorem box17503_9_gram577_left_eq : splitChild? row17503Orientation.signs box17503_9_gram577_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram577_left := by decide +kernel

private def box17503_9_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram577_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram577_right : Option (Grid 11) := box17503_9_gram577_rightRows.map Grid.ofRows
private theorem box17503_9_gram577_right_eq : splitChild? row17503Orientation.signs box17503_9_gram577_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram577_right := by decide +kernel

private def box17503_9_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram577_left.bind (run row17503Orientation.signs 8 0xa241218082404296a28582a064806420a2856052928182a0428050a882a5a28584a1a081))).map Grid.toRows)
private def box17503_9_gram578_run0 : Option (Grid 11) := box17503_9_gram578_run0Rows.map Grid.ofRows
private theorem box17503_9_gram578_run0_eq : (box17503_9_gram577_left.bind (run row17503Orientation.signs 8 0xa241218082404296a28582a064806420a2856052928182a0428050a882a5a28584a1a081)) = box17503_9_gram578_run0 := by decide +kernel

private def box17503_9_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram578_run0.bind (run row17503Orientation.signs 8 0xa241218082404296a28582a064806420a2856052))).map Grid.toRows)
private def box17503_9_gram578_run8 : Option (Grid 11) := box17503_9_gram578_run8Rows.map Grid.ofRows
private theorem box17503_9_gram578_run8_eq : (box17503_9_gram578_run0.bind (run row17503Orientation.signs 8 0xa241218082404296a28582a064806420a2856052)) = box17503_9_gram578_run8 := by decide +kernel

private def box17503_9_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram578_run8.bind (run row17503Orientation.signs 2 0xa2412180))).map Grid.toRows)
private def box17503_9_gram578_run16 : Option (Grid 11) := box17503_9_gram578_run16Rows.map Grid.ofRows
private theorem box17503_9_gram578_run16_eq : (box17503_9_gram578_run8.bind (run row17503Orientation.signs 2 0xa2412180)) = box17503_9_gram578_run16 := by decide +kernel

private theorem box17503_9_gram578_run : box17503_9_gram577_left.bind (run row17503Orientation.signs 18 0xa241218082404296a28582a064806420a2856052928182a0428050a882a5a28584a1a081) = box17503_9_gram578_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa241218082404296a28582a064806420a2856052928182a0428050a882a5a28584a1a081 box17503_9_gram578_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa241218082404296a28582a064806420a2856052 box17503_9_gram578_run8_eq (box17503_9_gram578_run16_eq))

def box17503_9_gram578 : Tree 11 := .close 18 0xa241218082404296a28582a064806420a2856052928182a0428050a882a5a28584a1a081
private theorem box17503_9_gram578_checked : box17503_9_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram577_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram578_run (by decide +kernel)

private def box17503_9_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram577_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a940a920a28591a490529281408184a082a0a9809580218050a8a285825484a1a081))).map Grid.toRows)
private def box17503_9_gram579_run0 : Option (Grid 11) := box17503_9_gram579_run0Rows.map Grid.ofRows
private theorem box17503_9_gram579_run0_eq : (box17503_9_gram577_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a940a920a28591a490529281408184a082a0a9809580218050a8a285825484a1a081)) = box17503_9_gram579_run0 := by decide +kernel

private def box17503_9_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram579_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a940a920a28591a490529281408184a082a0))).map Grid.toRows)
private def box17503_9_gram579_run8 : Option (Grid 11) := box17503_9_gram579_run8Rows.map Grid.ofRows
private theorem box17503_9_gram579_run8_eq : (box17503_9_gram579_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a940a920a28591a490529281408184a082a0)) = box17503_9_gram579_run8 := by decide +kernel

private def box17503_9_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram579_run8.bind (run row17503Orientation.signs 6 0x90a2a092905292a19081a940))).map Grid.toRows)
private def box17503_9_gram579_run16 : Option (Grid 11) := box17503_9_gram579_run16Rows.map Grid.ofRows
private theorem box17503_9_gram579_run16_eq : (box17503_9_gram579_run8.bind (run row17503Orientation.signs 6 0x90a2a092905292a19081a940)) = box17503_9_gram579_run16 := by decide +kernel

private theorem box17503_9_gram579_run : box17503_9_gram577_right.bind (run row17503Orientation.signs 22 0x90a2a092905292a19081a940a920a28591a490529281408184a082a0a9809580218050a8a285825484a1a081) = box17503_9_gram579_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90a2a092905292a19081a940a920a28591a490529281408184a082a0a9809580218050a8a285825484a1a081 box17503_9_gram579_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90a2a092905292a19081a940a920a28591a490529281408184a082a0 box17503_9_gram579_run8_eq (box17503_9_gram579_run16_eq))

def box17503_9_gram579 : Tree 11 := .close 22 0x90a2a092905292a19081a940a920a28591a490529281408184a082a0a9809580218050a8a285825484a1a081
private theorem box17503_9_gram579_checked : box17503_9_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram577_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram579_run (by decide +kernel)

def box17503_9_gram577 : Tree 11 := .split 3 0xa041408184a1 8 10 (-135645544046629) box17503_9_gram578 box17503_9_gram579
private theorem box17503_9_gram577_checked : box17503_9_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram576_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram577_run box17503_9_gram577_left_eq box17503_9_gram577_right_eq box17503_9_gram578_checked box17503_9_gram579_checked

private def box17503_9_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram576_right.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a482544081a04184909081a980428091a4504354a19381438190814081a98053a891a851a890a891a451a484a1a381a041))).map Grid.toRows)
private def box17503_9_gram580_run0 : Option (Grid 11) := box17503_9_gram580_run0Rows.map Grid.ofRows
private theorem box17503_9_gram580_run0_eq : (box17503_9_gram576_right.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a482544081a04184909081a980428091a4504354a19381438190814081a98053a891a851a890a891a451a484a1a381a041)) = box17503_9_gram580_run0 := by decide +kernel

private def box17503_9_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run0.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a482544081a04184909081a980428091a4504354a19381438190814081a98053a8))).map Grid.toRows)
private def box17503_9_gram580_run8 : Option (Grid 11) := box17503_9_gram580_run8Rows.map Grid.ofRows
private theorem box17503_9_gram580_run8_eq : (box17503_9_gram580_run0.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a482544081a04184909081a980428091a4504354a19381438190814081a98053a8)) = box17503_9_gram580_run8 := by decide +kernel

private def box17503_9_gram580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run8.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a482544081a04184909081a980428091a4))).map Grid.toRows)
private def box17503_9_gram580_run16 : Option (Grid 11) := box17503_9_gram580_run16Rows.map Grid.ofRows
private theorem box17503_9_gram580_run16_eq : (box17503_9_gram580_run8.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a482544081a04184909081a980428091a4)) = box17503_9_gram580_run16 := by decide +kernel

private def box17503_9_gram580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run16.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a4))).map Grid.toRows)
private def box17503_9_gram580_run24 : Option (Grid 11) := box17503_9_gram580_run24Rows.map Grid.ofRows
private theorem box17503_9_gram580_run24_eq : (box17503_9_gram580_run16.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a4)) = box17503_9_gram580_run24 := by decide +kernel

private def box17503_9_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run24.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a321))).map Grid.toRows)
private def box17503_9_gram580_run32 : Option (Grid 11) := box17503_9_gram580_run32Rows.map Grid.ofRows
private theorem box17503_9_gram580_run32_eq : (box17503_9_gram580_run24.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a321)) = box17503_9_gram580_run32 := by decide +kernel

private def box17503_9_gram580_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run32.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a321))).map Grid.toRows)
private def box17503_9_gram580_run40 : Option (Grid 11) := box17503_9_gram580_run40Rows.map Grid.ofRows
private theorem box17503_9_gram580_run40_eq : (box17503_9_gram580_run32.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a321)) = box17503_9_gram580_run40 := by decide +kernel

private def box17503_9_gram580_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run40.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041))).map Grid.toRows)
private def box17503_9_gram580_run48 : Option (Grid 11) := box17503_9_gram580_run48Rows.map Grid.ofRows
private theorem box17503_9_gram580_run48_eq : (box17503_9_gram580_run40.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041)) = box17503_9_gram580_run48 := by decide +kernel

private def box17503_9_gram580_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run48.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a8))).map Grid.toRows)
private def box17503_9_gram580_run56 : Option (Grid 11) := box17503_9_gram580_run56Rows.map Grid.ofRows
private theorem box17503_9_gram580_run56_eq : (box17503_9_gram580_run48.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a8)) = box17503_9_gram580_run56 := by decide +kernel

private def box17503_9_gram580_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run56.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a1))).map Grid.toRows)
private def box17503_9_gram580_run64 : Option (Grid 11) := box17503_9_gram580_run64Rows.map Grid.ofRows
private theorem box17503_9_gram580_run64_eq : (box17503_9_gram580_run56.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a1)) = box17503_9_gram580_run64 := by decide +kernel

private def box17503_9_gram580_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run64.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180))).map Grid.toRows)
private def box17503_9_gram580_run72 : Option (Grid 11) := box17503_9_gram580_run72Rows.map Grid.ofRows
private theorem box17503_9_gram580_run72_eq : (box17503_9_gram580_run64.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180)) = box17503_9_gram580_run72 := by decide +kernel

private def box17503_9_gram580_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run72.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a1))).map Grid.toRows)
private def box17503_9_gram580_run80 : Option (Grid 11) := box17503_9_gram580_run80Rows.map Grid.ofRows
private theorem box17503_9_gram580_run80_eq : (box17503_9_gram580_run72.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a1)) = box17503_9_gram580_run80 := by decide +kernel

private def box17503_9_gram580_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run80.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a9809180))).map Grid.toRows)
private def box17503_9_gram580_run88 : Option (Grid 11) := box17503_9_gram580_run88Rows.map Grid.ofRows
private theorem box17503_9_gram580_run88_eq : (box17503_9_gram580_run80.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a9809180)) = box17503_9_gram580_run88 := by decide +kernel

private def box17503_9_gram580_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run88.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a4))).map Grid.toRows)
private def box17503_9_gram580_run96 : Option (Grid 11) := box17503_9_gram580_run96Rows.map Grid.ofRows
private theorem box17503_9_gram580_run96_eq : (box17503_9_gram580_run88.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a4)) = box17503_9_gram580_run96 := by decide +kernel

private def box17503_9_gram580_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run96.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a321))).map Grid.toRows)
private def box17503_9_gram580_run104 : Option (Grid 11) := box17503_9_gram580_run104Rows.map Grid.ofRows
private theorem box17503_9_gram580_run104_eq : (box17503_9_gram580_run96.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a321)) = box17503_9_gram580_run104 := by decide +kernel

private def box17503_9_gram580_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run104.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a3219180))).map Grid.toRows)
private def box17503_9_gram580_run112 : Option (Grid 11) := box17503_9_gram580_run112Rows.map Grid.ofRows
private theorem box17503_9_gram580_run112_eq : (box17503_9_gram580_run104.bind (run row17503Orientation.signs 8 0x53a850a891a482a3a253905292a1a941a041a3219180)) = box17503_9_gram580_run112 := by decide +kernel

private def box17503_9_gram580_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_run112.bind (run row17503Orientation.signs 3 0x53a850a891a4))).map Grid.toRows)
private def box17503_9_gram580_run120 : Option (Grid 11) := box17503_9_gram580_run120Rows.map Grid.ofRows
private theorem box17503_9_gram580_run120_eq : (box17503_9_gram580_run112.bind (run row17503Orientation.signs 3 0x53a850a891a4)) = box17503_9_gram580_run120 := by decide +kernel

private theorem box17503_9_gram580_run : box17503_9_gram576_right.bind (run row17503Orientation.signs 123 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a482544081a04184909081a980428091a4504354a19381438190814081a98053a891a851a890a891a451a484a1a381a041) = box17503_9_gram580_run120 :=
  run_from_eq row17503Orientation.signs 8 115 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a482544081a04184909081a980428091a4504354a19381438190814081a98053a891a851a890a891a451a484a1a381a041 box17503_9_gram580_run0_eq (run_from_eq row17503Orientation.signs 8 107 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a482544081a04184909081a980428091a4504354a19381438190814081a98053a8 box17503_9_gram580_run8_eq (run_from_eq row17503Orientation.signs 8 99 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a482544081a04184909081a980428091a4 box17503_9_gram580_run16_eq (run_from_eq row17503Orientation.signs 8 91 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a4 box17503_9_gram580_run24_eq (run_from_eq row17503Orientation.signs 8 83 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a321 box17503_9_gram580_run32_eq (run_from_eq row17503Orientation.signs 8 75 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a321 box17503_9_gram580_run40_eq (run_from_eq row17503Orientation.signs 8 67 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041 box17503_9_gram580_run48_eq (run_from_eq row17503Orientation.signs 8 59 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a8 box17503_9_gram580_run56_eq (run_from_eq row17503Orientation.signs 8 51 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a1 box17503_9_gram580_run64_eq (run_from_eq row17503Orientation.signs 8 43 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180 box17503_9_gram580_run72_eq (run_from_eq row17503Orientation.signs 8 35 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a1 box17503_9_gram580_run80_eq (run_from_eq row17503Orientation.signs 8 27 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a9809180 box17503_9_gram580_run88_eq (run_from_eq row17503Orientation.signs 8 19 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a4 box17503_9_gram580_run96_eq (run_from_eq row17503Orientation.signs 8 11 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a321 box17503_9_gram580_run104_eq (run_from_eq row17503Orientation.signs 8 3 0x53a850a891a482a3a253905292a1a941a041a3219180 box17503_9_gram580_run112_eq (box17503_9_gram580_run120_eq)))))))))))))))

private def box17503_9_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram580_run120 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram580_left : Option (Grid 11) := box17503_9_gram580_leftRows.map Grid.ofRows
private theorem box17503_9_gram580_left_eq : splitChild? row17503Orientation.signs box17503_9_gram580_run120 0 0 8 10 (-135645544046629) false = box17503_9_gram580_left := by decide +kernel

private def box17503_9_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram580_run120 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram580_right : Option (Grid 11) := box17503_9_gram580_rightRows.map Grid.ofRows
private theorem box17503_9_gram580_right_eq : splitChild? row17503Orientation.signs box17503_9_gram580_run120 0 0 8 10 (-135645544046629) true = box17503_9_gram580_right := by decide +kernel

private def box17503_9_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_left.bind (run row17503Orientation.signs 8 0x93219180213081208210321032a921a991a482a3a2539381a9419180321053a8905292a1a941a3219180218082a591a495a3905292a1a980))).map Grid.toRows)
private def box17503_9_gram581_run0 : Option (Grid 11) := box17503_9_gram581_run0Rows.map Grid.ofRows
private theorem box17503_9_gram581_run0_eq : (box17503_9_gram580_left.bind (run row17503Orientation.signs 8 0x93219180213081208210321032a921a991a482a3a2539381a9419180321053a8905292a1a941a3219180218082a591a495a3905292a1a980)) = box17503_9_gram581_run0 := by decide +kernel

private def box17503_9_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram581_run0.bind (run row17503Orientation.signs 8 0x93219180213081208210321032a921a991a482a3a2539381a9419180321053a8905292a1a941a321))).map Grid.toRows)
private def box17503_9_gram581_run8 : Option (Grid 11) := box17503_9_gram581_run8Rows.map Grid.ofRows
private theorem box17503_9_gram581_run8_eq : (box17503_9_gram581_run0.bind (run row17503Orientation.signs 8 0x93219180213081208210321032a921a991a482a3a2539381a9419180321053a8905292a1a941a321)) = box17503_9_gram581_run8 := by decide +kernel

private def box17503_9_gram581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram581_run8.bind (run row17503Orientation.signs 8 0x93219180213081208210321032a921a991a482a3a2539381))).map Grid.toRows)
private def box17503_9_gram581_run16 : Option (Grid 11) := box17503_9_gram581_run16Rows.map Grid.ofRows
private theorem box17503_9_gram581_run16_eq : (box17503_9_gram581_run8.bind (run row17503Orientation.signs 8 0x93219180213081208210321032a921a991a482a3a2539381)) = box17503_9_gram581_run16 := by decide +kernel

private def box17503_9_gram581_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram581_run16.bind (run row17503Orientation.signs 4 0x9321918021308120))).map Grid.toRows)
private def box17503_9_gram581_run24 : Option (Grid 11) := box17503_9_gram581_run24Rows.map Grid.ofRows
private theorem box17503_9_gram581_run24_eq : (box17503_9_gram581_run16.bind (run row17503Orientation.signs 4 0x9321918021308120)) = box17503_9_gram581_run24 := by decide +kernel

private theorem box17503_9_gram581_run : box17503_9_gram580_left.bind (run row17503Orientation.signs 28 0x93219180213081208210321032a921a991a482a3a2539381a9419180321053a8905292a1a941a3219180218082a591a495a3905292a1a980) = box17503_9_gram581_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93219180213081208210321032a921a991a482a3a2539381a9419180321053a8905292a1a941a3219180218082a591a495a3905292a1a980 box17503_9_gram581_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93219180213081208210321032a921a991a482a3a2539381a9419180321053a8905292a1a941a321 box17503_9_gram581_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93219180213081208210321032a921a991a482a3a2539381 box17503_9_gram581_run16_eq (box17503_9_gram581_run24_eq)))

def box17503_9_gram581 : Tree 11 := .close 28 0x93219180213081208210321032a921a991a482a3a2539381a9419180321053a8905292a1a941a3219180218082a591a495a3905292a1a980
private theorem box17503_9_gram581_checked : box17503_9_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram580_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram581_run (by decide +kernel)

private def box17503_9_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram580_right.bind (run row17503Orientation.signs 8 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a28591a482a3a253905292a1a941a32191802180321053a850a8a28591a495a382a3a253905292a1a941a321918021803210))).map Grid.toRows)
private def box17503_9_gram582_run0 : Option (Grid 11) := box17503_9_gram582_run0Rows.map Grid.ofRows
private theorem box17503_9_gram582_run0_eq : (box17503_9_gram580_right.bind (run row17503Orientation.signs 8 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a28591a482a3a253905292a1a941a32191802180321053a850a8a28591a495a382a3a253905292a1a941a321918021803210)) = box17503_9_gram582_run0 := by decide +kernel

private def box17503_9_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram582_run0.bind (run row17503Orientation.signs 8 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a28591a482a3a253905292a1a941a32191802180321053a850a8a28591a495a382a3))).map Grid.toRows)
private def box17503_9_gram582_run8 : Option (Grid 11) := box17503_9_gram582_run8Rows.map Grid.ofRows
private theorem box17503_9_gram582_run8_eq : (box17503_9_gram582_run0.bind (run row17503Orientation.signs 8 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a28591a482a3a253905292a1a941a32191802180321053a850a8a28591a495a382a3)) = box17503_9_gram582_run8 := by decide +kernel

private def box17503_9_gram582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram582_run8.bind (run row17503Orientation.signs 8 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a28591a482a3a253905292a1a941a3219180))).map Grid.toRows)
private def box17503_9_gram582_run16 : Option (Grid 11) := box17503_9_gram582_run16Rows.map Grid.ofRows
private theorem box17503_9_gram582_run16_eq : (box17503_9_gram582_run8.bind (run row17503Orientation.signs 8 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a28591a482a3a253905292a1a941a3219180)) = box17503_9_gram582_run16 := by decide +kernel

private def box17503_9_gram582_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram582_run16.bind (run row17503Orientation.signs 8 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a285))).map Grid.toRows)
private def box17503_9_gram582_run24 : Option (Grid 11) := box17503_9_gram582_run24Rows.map Grid.ofRows
private theorem box17503_9_gram582_run24_eq : (box17503_9_gram582_run16.bind (run row17503Orientation.signs 8 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a285)) = box17503_9_gram582_run24 := by decide +kernel

private def box17503_9_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram582_run24.bind (run row17503Orientation.signs 8 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a1))).map Grid.toRows)
private def box17503_9_gram582_run32 : Option (Grid 11) := box17503_9_gram582_run32Rows.map Grid.ofRows
private theorem box17503_9_gram582_run32_eq : (box17503_9_gram582_run24.bind (run row17503Orientation.signs 8 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a1)) = box17503_9_gram582_run32 := by decide +kernel

private def box17503_9_gram582_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram582_run32.bind (run row17503Orientation.signs 8 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a8))).map Grid.toRows)
private def box17503_9_gram582_run40 : Option (Grid 11) := box17503_9_gram582_run40Rows.map Grid.ofRows
private theorem box17503_9_gram582_run40_eq : (box17503_9_gram582_run32.bind (run row17503Orientation.signs 8 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a8)) = box17503_9_gram582_run40 := by decide +kernel

private def box17503_9_gram582_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram582_run40.bind (run row17503Orientation.signs 7 0x32a882a582a3a293a25393529381))).map Grid.toRows)
private def box17503_9_gram582_run48 : Option (Grid 11) := box17503_9_gram582_run48Rows.map Grid.ofRows
private theorem box17503_9_gram582_run48_eq : (box17503_9_gram582_run40.bind (run row17503Orientation.signs 7 0x32a882a582a3a293a25393529381)) = box17503_9_gram582_run48 := by decide +kernel

private theorem box17503_9_gram582_run : box17503_9_gram580_right.bind (run row17503Orientation.signs 55 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a28591a482a3a253905292a1a941a32191802180321053a850a8a28591a495a382a3a253905292a1a941a321918021803210) = box17503_9_gram582_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a28591a482a3a253905292a1a941a32191802180321053a850a8a28591a495a382a3a253905292a1a941a321918021803210 box17503_9_gram582_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a28591a482a3a253905292a1a941a32191802180321053a850a8a28591a495a382a3 box17503_9_gram582_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a28591a482a3a253905292a1a941a3219180 box17503_9_gram582_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a285 box17503_9_gram582_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a1 box17503_9_gram582_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a8 box17503_9_gram582_run40_eq (box17503_9_gram582_run48_eq))))))

def box17503_9_gram582 : Tree 11 := .close 55 0x32a882a582a3a293a25393529381a9419231a3219180321032a921a995a853a8a28591a495a382a3a253905292a19381a941a32191802180321053a8a28591a482a3a253905292a1a941a32191802180321053a850a8a28591a495a382a3a253905292a1a941a321918021803210
private theorem box17503_9_gram582_checked : box17503_9_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram580_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram582_run (by decide +kernel)

def box17503_9_gram580 : Tree 11 := .split 123 0x53a850a891a482a3a253905292a1a941a041a32191802180321082a3a253905292a14081a3218490a98091802180321053a850a891a482a3a253905292a1a041a321a98091802180321053a850a882a3a253905292a190814081a041a3218490a98091802180321053a850a891a482a3a253905292a190814081a041a3218490a980218053a850a891a48254a253905292a14081a041a3218490321053a8a253905292a1a3212180321053a8825495a3a2539081a3218490a98042802180321050a8a28591a482544081a04184909081a980428091a4504354a19381438190814081a98053a891a851a890a891a451a484a1a381a041 8 10 (-135645544046629) box17503_9_gram581 box17503_9_gram582
private theorem box17503_9_gram580_checked : box17503_9_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram576_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram580_run box17503_9_gram580_left_eq box17503_9_gram580_right_eq box17503_9_gram581_checked box17503_9_gram582_checked

def box17503_9_gram576 : Tree 11 := .split 14 0x908192a44280428142a1421040819041218091a891a484a1a9818031 1 10 (160793880264098) box17503_9_gram577 box17503_9_gram580
private theorem box17503_9_gram576_checked : box17503_9_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram572_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram576_run box17503_9_gram576_left_eq box17503_9_gram576_right_eq box17503_9_gram577_checked box17503_9_gram580_checked

def box17503_9_gram572 : Tree 11 := .split 6 0x91a4a981408182a5a28584a1 1 8 (76568496231627) box17503_9_gram573 box17503_9_gram576
private theorem box17503_9_gram572_checked : box17503_9_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram571_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram572_run box17503_9_gram572_left_eq box17503_9_gram572_right_eq box17503_9_gram573_checked box17503_9_gram576_checked

private theorem box17503_9_gram583_run : box17503_9_gram571_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram571_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram571_right

private def box17503_9_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram571_right 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram583_left : Option (Grid 11) := box17503_9_gram583_leftRows.map Grid.ofRows
private theorem box17503_9_gram583_left_eq : splitChild? row17503Orientation.signs box17503_9_gram571_right 0 0 1 8 (76568496231627) false = box17503_9_gram583_left := by decide +kernel

private def box17503_9_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram571_right 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram583_right : Option (Grid 11) := box17503_9_gram583_rightRows.map Grid.ofRows
private theorem box17503_9_gram583_right_eq : splitChild? row17503Orientation.signs box17503_9_gram571_right 0 0 1 8 (76568496231627) true = box17503_9_gram583_right := by decide +kernel

private def box17503_9_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram583_left.bind (run row17503Orientation.signs 8 0x978193814381908140814310918484a0907660529781408184a0a98050a891a4a981a0814081a071904191a484a17081408187318031))).map Grid.toRows)
private def box17503_9_gram584_run0 : Option (Grid 11) := box17503_9_gram584_run0Rows.map Grid.ofRows
private theorem box17503_9_gram584_run0_eq : (box17503_9_gram583_left.bind (run row17503Orientation.signs 8 0x978193814381908140814310918484a0907660529781408184a0a98050a891a4a981a0814081a071904191a484a17081408187318031)) = box17503_9_gram584_run0 := by decide +kernel

private def box17503_9_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram584_run0.bind (run row17503Orientation.signs 8 0x978193814381908140814310918484a0907660529781408184a0a98050a891a4a981a0814081))).map Grid.toRows)
private def box17503_9_gram584_run8 : Option (Grid 11) := box17503_9_gram584_run8Rows.map Grid.ofRows
private theorem box17503_9_gram584_run8_eq : (box17503_9_gram584_run0.bind (run row17503Orientation.signs 8 0x978193814381908140814310918484a0907660529781408184a0a98050a891a4a981a0814081)) = box17503_9_gram584_run8 := by decide +kernel

private def box17503_9_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram584_run8.bind (run row17503Orientation.signs 8 0x978193814381908140814310918484a0907660529781))).map Grid.toRows)
private def box17503_9_gram584_run16 : Option (Grid 11) := box17503_9_gram584_run16Rows.map Grid.ofRows
private theorem box17503_9_gram584_run16_eq : (box17503_9_gram584_run8.bind (run row17503Orientation.signs 8 0x978193814381908140814310918484a0907660529781)) = box17503_9_gram584_run16 := by decide +kernel

private def box17503_9_gram584_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram584_run16.bind (run row17503Orientation.signs 3 0x978193814381))).map Grid.toRows)
private def box17503_9_gram584_run24 : Option (Grid 11) := box17503_9_gram584_run24Rows.map Grid.ofRows
private theorem box17503_9_gram584_run24_eq : (box17503_9_gram584_run16.bind (run row17503Orientation.signs 3 0x978193814381)) = box17503_9_gram584_run24 := by decide +kernel

private theorem box17503_9_gram584_run : box17503_9_gram583_left.bind (run row17503Orientation.signs 27 0x978193814381908140814310918484a0907660529781408184a0a98050a891a4a981a0814081a071904191a484a17081408187318031) = box17503_9_gram584_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x978193814381908140814310918484a0907660529781408184a0a98050a891a4a981a0814081a071904191a484a17081408187318031 box17503_9_gram584_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x978193814381908140814310918484a0907660529781408184a0a98050a891a4a981a0814081 box17503_9_gram584_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x978193814381908140814310918484a0907660529781 box17503_9_gram584_run16_eq (box17503_9_gram584_run24_eq)))

private def box17503_9_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram584_run24 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram584_left : Option (Grid 11) := box17503_9_gram584_leftRows.map Grid.ofRows
private theorem box17503_9_gram584_left_eq : splitChild? row17503Orientation.signs box17503_9_gram584_run24 0 0 1 10 (160793880264098) false = box17503_9_gram584_left := by decide +kernel

private def box17503_9_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram584_run24 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram584_right : Option (Grid 11) := box17503_9_gram584_rightRows.map Grid.ofRows
private theorem box17503_9_gram584_right_eq : splitChild? row17503Orientation.signs box17503_9_gram584_run24 0 0 1 10 (160793880264098) true = box17503_9_gram584_right := by decide +kernel

private def box17503_9_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram584_left.bind (run row17503Orientation.signs 8 0xa92121a0a94021a99076a28591846052408184a082a0a250a94050a8a081))).map Grid.toRows)
private def box17503_9_gram585_run0 : Option (Grid 11) := box17503_9_gram585_run0Rows.map Grid.ofRows
private theorem box17503_9_gram585_run0_eq : (box17503_9_gram584_left.bind (run row17503Orientation.signs 8 0xa92121a0a94021a99076a28591846052408184a082a0a250a94050a8a081)) = box17503_9_gram585_run0 := by decide +kernel

private def box17503_9_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram585_run0.bind (run row17503Orientation.signs 7 0xa92121a0a94021a99076a2859184))).map Grid.toRows)
private def box17503_9_gram585_run8 : Option (Grid 11) := box17503_9_gram585_run8Rows.map Grid.ofRows
private theorem box17503_9_gram585_run8_eq : (box17503_9_gram585_run0.bind (run row17503Orientation.signs 7 0xa92121a0a94021a99076a2859184)) = box17503_9_gram585_run8 := by decide +kernel

private theorem box17503_9_gram585_run : box17503_9_gram584_left.bind (run row17503Orientation.signs 15 0xa92121a0a94021a99076a28591846052408184a082a0a250a94050a8a081) = box17503_9_gram585_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa92121a0a94021a99076a28591846052408184a082a0a250a94050a8a081 box17503_9_gram585_run0_eq (box17503_9_gram585_run8_eq)

def box17503_9_gram585 : Tree 11 := .close 15 0xa92121a0a94021a99076a28591846052408184a082a0a250a94050a8a081
private theorem box17503_9_gram585_checked : box17503_9_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram584_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram585_run (by decide +kernel)

private def box17503_9_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram584_right.bind (run row17503Orientation.signs 8 0xa940a9209076a28570a492a3a2536052408184a082a032a0a250a940743053a850a8a341a041))).map Grid.toRows)
private def box17503_9_gram586_run0 : Option (Grid 11) := box17503_9_gram586_run0Rows.map Grid.ofRows
private theorem box17503_9_gram586_run0_eq : (box17503_9_gram584_right.bind (run row17503Orientation.signs 8 0xa940a9209076a28570a492a3a2536052408184a082a032a0a250a940743053a850a8a341a041)) = box17503_9_gram586_run0 := by decide +kernel

private def box17503_9_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram586_run0.bind (run row17503Orientation.signs 8 0xa940a9209076a28570a492a3a2536052408184a082a0))).map Grid.toRows)
private def box17503_9_gram586_run8 : Option (Grid 11) := box17503_9_gram586_run8Rows.map Grid.ofRows
private theorem box17503_9_gram586_run8_eq : (box17503_9_gram586_run0.bind (run row17503Orientation.signs 8 0xa940a9209076a28570a492a3a2536052408184a082a0)) = box17503_9_gram586_run8 := by decide +kernel

private def box17503_9_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram586_run8.bind (run row17503Orientation.signs 3 0xa940a9209076))).map Grid.toRows)
private def box17503_9_gram586_run16 : Option (Grid 11) := box17503_9_gram586_run16Rows.map Grid.ofRows
private theorem box17503_9_gram586_run16_eq : (box17503_9_gram586_run8.bind (run row17503Orientation.signs 3 0xa940a9209076)) = box17503_9_gram586_run16 := by decide +kernel

private theorem box17503_9_gram586_run : box17503_9_gram584_right.bind (run row17503Orientation.signs 19 0xa940a9209076a28570a492a3a2536052408184a082a032a0a250a940743053a850a8a341a041) = box17503_9_gram586_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa940a9209076a28570a492a3a2536052408184a082a032a0a250a940743053a850a8a341a041 box17503_9_gram586_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa940a9209076a28570a492a3a2536052408184a082a0 box17503_9_gram586_run8_eq (box17503_9_gram586_run16_eq))

def box17503_9_gram586 : Tree 11 := .close 19 0xa940a9209076a28570a492a3a2536052408184a082a032a0a250a940743053a850a8a341a041
private theorem box17503_9_gram586_checked : box17503_9_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram584_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram586_run (by decide +kernel)

def box17503_9_gram584 : Tree 11 := .split 27 0x978193814381908140814310918484a0907660529781408184a0a98050a891a4a981a0814081a071904191a484a17081408187318031 1 10 (160793880264098) box17503_9_gram585 box17503_9_gram586
private theorem box17503_9_gram584_checked : box17503_9_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram583_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram584_run box17503_9_gram584_left_eq box17503_9_gram584_right_eq box17503_9_gram585_checked box17503_9_gram586_checked

private def box17503_9_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram583_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031))).map Grid.toRows)
private def box17503_9_gram587_run0 : Option (Grid 11) := box17503_9_gram587_run0Rows.map Grid.ofRows
private theorem box17503_9_gram587_run0_eq : (box17503_9_gram583_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031)) = box17503_9_gram587_run0 := by decide +kernel

private theorem box17503_9_gram587_run : box17503_9_gram583_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031) = box17503_9_gram587_run0 :=
  box17503_9_gram587_run0_eq

private def box17503_9_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram587_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram587_left : Option (Grid 11) := box17503_9_gram587_leftRows.map Grid.ofRows
private theorem box17503_9_gram587_left_eq : splitChild? row17503Orientation.signs box17503_9_gram587_run0 0 0 1 10 (160793880264098) false = box17503_9_gram587_left := by decide +kernel

private def box17503_9_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram587_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram587_right : Option (Grid 11) := box17503_9_gram587_rightRows.map Grid.ofRows
private theorem box17503_9_gram587_right_eq : splitChild? row17503Orientation.signs box17503_9_gram587_run0 0 0 1 10 (160793880264098) true = box17503_9_gram587_right := by decide +kernel

private def box17503_9_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram587_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_9_gram588_run0 : Option (Grid 11) := box17503_9_gram588_run0Rows.map Grid.ofRows
private theorem box17503_9_gram588_run0_eq : (box17503_9_gram587_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_9_gram588_run0 := by decide +kernel

private theorem box17503_9_gram588_run : box17503_9_gram587_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_9_gram588_run0 :=
  box17503_9_gram588_run0_eq

private def box17503_9_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram588_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram588_left : Option (Grid 11) := box17503_9_gram588_leftRows.map Grid.ofRows
private theorem box17503_9_gram588_left_eq : splitChild? row17503Orientation.signs box17503_9_gram588_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram588_left := by decide +kernel

private def box17503_9_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram588_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram588_right : Option (Grid 11) := box17503_9_gram588_rightRows.map Grid.ofRows
private theorem box17503_9_gram588_right_eq : splitChild? row17503Orientation.signs box17503_9_gram588_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram588_right := by decide +kernel

private def box17503_9_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram588_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a9809580a2859081408182a050a882a5a285918484a0))).map Grid.toRows)
private def box17503_9_gram589_run0 : Option (Grid 11) := box17503_9_gram589_run0Rows.map Grid.ofRows
private theorem box17503_9_gram589_run0_eq : (box17503_9_gram588_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a9809580a2859081408182a050a882a5a285918484a0)) = box17503_9_gram589_run0 := by decide +kernel

private def box17503_9_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram589_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a9809580a285))).map Grid.toRows)
private def box17503_9_gram589_run8 : Option (Grid 11) := box17503_9_gram589_run8Rows.map Grid.ofRows
private theorem box17503_9_gram589_run8_eq : (box17503_9_gram589_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a9809580a285)) = box17503_9_gram589_run8 := by decide +kernel

private def box17503_9_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram589_run8.bind (run row17503Orientation.signs 2 0xa940a920))).map Grid.toRows)
private def box17503_9_gram589_run16 : Option (Grid 11) := box17503_9_gram589_run16Rows.map Grid.ofRows
private theorem box17503_9_gram589_run16_eq : (box17503_9_gram589_run8.bind (run row17503Orientation.signs 2 0xa940a920)) = box17503_9_gram589_run16 := by decide +kernel

private theorem box17503_9_gram589_run : box17503_9_gram588_left.bind (run row17503Orientation.signs 18 0xa940a920a285905292a182a021a0a9809580a2859081408182a050a882a5a285918484a0) = box17503_9_gram589_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa940a920a285905292a182a021a0a9809580a2859081408182a050a882a5a285918484a0 box17503_9_gram589_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa940a920a285905292a182a021a0a9809580a285 box17503_9_gram589_run8_eq (box17503_9_gram589_run16_eq))

def box17503_9_gram589 : Tree 11 := .close 18 0xa940a920a285905292a182a021a0a9809580a2859081408182a050a882a5a285918484a0
private theorem box17503_9_gram589_checked : box17503_9_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram588_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram589_run (by decide +kernel)

private def box17503_9_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram588_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a2859184908484a082a0a25050a8a081408184a0))).map Grid.toRows)
private def box17503_9_gram590_run0 : Option (Grid 11) := box17503_9_gram590_run0Rows.map Grid.ofRows
private theorem box17503_9_gram590_run0_eq : (box17503_9_gram588_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a2859184908484a082a0a25050a8a081408184a0)) = box17503_9_gram590_run0 := by decide +kernel

private def box17503_9_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram590_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a2859184))).map Grid.toRows)
private def box17503_9_gram590_run8 : Option (Grid 11) := box17503_9_gram590_run8Rows.map Grid.ofRows
private theorem box17503_9_gram590_run8_eq : (box17503_9_gram590_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a2859184)) = box17503_9_gram590_run8 := by decide +kernel

private def box17503_9_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram590_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram590_run16 : Option (Grid 11) := box17503_9_gram590_run16Rows.map Grid.ofRows
private theorem box17503_9_gram590_run16_eq : (box17503_9_gram590_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram590_run16 := by decide +kernel

private theorem box17503_9_gram590_run : box17503_9_gram588_right.bind (run row17503Orientation.signs 17 0x809490a2905292a121a0a9809580a2859184908484a082a0a25050a8a081408184a0) = box17503_9_gram590_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a121a0a9809580a2859184908484a082a0a25050a8a081408184a0 box17503_9_gram590_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a121a0a9809580a2859184 box17503_9_gram590_run8_eq (box17503_9_gram590_run16_eq))

def box17503_9_gram590 : Tree 11 := .close 17 0x809490a2905292a121a0a9809580a2859184908484a082a0a25050a8a081408184a0
private theorem box17503_9_gram590_checked : box17503_9_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram588_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram590_run (by decide +kernel)

def box17503_9_gram588 : Tree 11 := .split 1 0xa081 8 10 (-110497207829158) box17503_9_gram589 box17503_9_gram590
private theorem box17503_9_gram588_checked : box17503_9_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram587_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram588_run box17503_9_gram588_left_eq box17503_9_gram588_right_eq box17503_9_gram589_checked box17503_9_gram590_checked

private def box17503_9_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram587_right.bind (run row17503Orientation.signs 3 0xa081a041a031))).map Grid.toRows)
private def box17503_9_gram591_run0 : Option (Grid 11) := box17503_9_gram591_run0Rows.map Grid.ofRows
private theorem box17503_9_gram591_run0_eq : (box17503_9_gram587_right.bind (run row17503Orientation.signs 3 0xa081a041a031)) = box17503_9_gram591_run0 := by decide +kernel

private theorem box17503_9_gram591_run : box17503_9_gram587_right.bind (run row17503Orientation.signs 3 0xa081a041a031) = box17503_9_gram591_run0 :=
  box17503_9_gram591_run0_eq

private def box17503_9_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram591_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram591_left : Option (Grid 11) := box17503_9_gram591_leftRows.map Grid.ofRows
private theorem box17503_9_gram591_left_eq : splitChild? row17503Orientation.signs box17503_9_gram591_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram591_left := by decide +kernel

private def box17503_9_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram591_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram591_right : Option (Grid 11) := box17503_9_gram591_rightRows.map Grid.ofRows
private theorem box17503_9_gram591_right_eq : splitChild? row17503Orientation.signs box17503_9_gram591_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram591_right := by decide +kernel

private def box17503_9_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram591_left.bind (run row17503Orientation.signs 8 0x809490a2905292a195802180a28591a4408184a082a021a0a980a285908182a050a882a5a285))).map Grid.toRows)
private def box17503_9_gram592_run0 : Option (Grid 11) := box17503_9_gram592_run0Rows.map Grid.ofRows
private theorem box17503_9_gram592_run0_eq : (box17503_9_gram591_left.bind (run row17503Orientation.signs 8 0x809490a2905292a195802180a28591a4408184a082a021a0a980a285908182a050a882a5a285)) = box17503_9_gram592_run0 := by decide +kernel

private def box17503_9_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram592_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a195802180a28591a4408184a082a0))).map Grid.toRows)
private def box17503_9_gram592_run8 : Option (Grid 11) := box17503_9_gram592_run8Rows.map Grid.ofRows
private theorem box17503_9_gram592_run8_eq : (box17503_9_gram592_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a195802180a28591a4408184a082a0)) = box17503_9_gram592_run8 := by decide +kernel

private def box17503_9_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram592_run8.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_9_gram592_run16 : Option (Grid 11) := box17503_9_gram592_run16Rows.map Grid.ofRows
private theorem box17503_9_gram592_run16_eq : (box17503_9_gram592_run8.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_9_gram592_run16 := by decide +kernel

private theorem box17503_9_gram592_run : box17503_9_gram591_left.bind (run row17503Orientation.signs 19 0x809490a2905292a195802180a28591a4408184a082a021a0a980a285908182a050a882a5a285) = box17503_9_gram592_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a195802180a28591a4408184a082a021a0a980a285908182a050a882a5a285 box17503_9_gram592_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a195802180a28591a4408184a082a0 box17503_9_gram592_run8_eq (box17503_9_gram592_run16_eq))

def box17503_9_gram592 : Tree 11 := .close 19 0x809490a2905292a195802180a28591a4408184a082a021a0a980a285908182a050a882a5a285
private theorem box17503_9_gram592_checked : box17503_9_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram591_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram592_run (by decide +kernel)

private def box17503_9_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram591_right.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a9809580a28591849084408184a082a0a25050a8a081408184a0))).map Grid.toRows)
private def box17503_9_gram593_run0 : Option (Grid 11) := box17503_9_gram593_run0Rows.map Grid.ofRows
private theorem box17503_9_gram593_run0_eq : (box17503_9_gram591_right.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a9809580a28591849084408184a082a0a25050a8a081408184a0)) = box17503_9_gram593_run0 := by decide +kernel

private def box17503_9_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram593_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a9809580a28591849084))).map Grid.toRows)
private def box17503_9_gram593_run8 : Option (Grid 11) := box17503_9_gram593_run8Rows.map Grid.ofRows
private theorem box17503_9_gram593_run8_eq : (box17503_9_gram593_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a9809580a28591849084)) = box17503_9_gram593_run8 := by decide +kernel

private def box17503_9_gram593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram593_run8.bind (run row17503Orientation.signs 5 0xa940a920a285905292a1))).map Grid.toRows)
private def box17503_9_gram593_run16 : Option (Grid 11) := box17503_9_gram593_run16Rows.map Grid.ofRows
private theorem box17503_9_gram593_run16_eq : (box17503_9_gram593_run8.bind (run row17503Orientation.signs 5 0xa940a920a285905292a1)) = box17503_9_gram593_run16 := by decide +kernel

private theorem box17503_9_gram593_run : box17503_9_gram591_right.bind (run row17503Orientation.signs 21 0xa940a920a285905292a1908182a021a0a9809580a28591849084408184a082a0a25050a8a081408184a0) = box17503_9_gram593_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa940a920a285905292a1908182a021a0a9809580a28591849084408184a082a0a25050a8a081408184a0 box17503_9_gram593_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa940a920a285905292a1908182a021a0a9809580a28591849084 box17503_9_gram593_run8_eq (box17503_9_gram593_run16_eq))

def box17503_9_gram593 : Tree 11 := .close 21 0xa940a920a285905292a1908182a021a0a9809580a28591849084408184a082a0a25050a8a081408184a0
private theorem box17503_9_gram593_checked : box17503_9_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram591_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram593_run (by decide +kernel)

def box17503_9_gram591 : Tree 11 := .split 3 0xa081a041a031 8 10 (-110497207829158) box17503_9_gram592 box17503_9_gram593
private theorem box17503_9_gram591_checked : box17503_9_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram587_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram591_run box17503_9_gram591_left_eq box17503_9_gram591_right_eq box17503_9_gram592_checked box17503_9_gram593_checked

def box17503_9_gram587 : Tree 11 := .split 7 0x904191a4a981408191a484a18031 1 10 (160793880264098) box17503_9_gram588 box17503_9_gram591
private theorem box17503_9_gram587_checked : box17503_9_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram583_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram587_run box17503_9_gram587_left_eq box17503_9_gram587_right_eq box17503_9_gram588_checked box17503_9_gram591_checked

def box17503_9_gram583 : Tree 11 := .split 0 0x0 1 8 (76568496231627) box17503_9_gram584 box17503_9_gram587
private theorem box17503_9_gram583_checked : box17503_9_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram571_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram583_run box17503_9_gram583_left_eq box17503_9_gram583_right_eq box17503_9_gram584_checked box17503_9_gram587_checked

def box17503_9_gram571 : Tree 11 := .split 0 0x0 8 10 (-123071375937893) box17503_9_gram572 box17503_9_gram583
theorem box17503_9_gram571_checked : box17503_9_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram570_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram571_run box17503_9_gram571_left_eq box17503_9_gram571_right_eq box17503_9_gram572_checked box17503_9_gram583_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
