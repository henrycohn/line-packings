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
private theorem box17503_15_gram879_run : box17503_15_gram869_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram869_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram869_right

private def box17503_15_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram869_right 0 0 1 10 (127423732327198) false).map Grid.toRows)
private def box17503_15_gram879_left : Option (Grid 11) := box17503_15_gram879_leftRows.map Grid.ofRows
private theorem box17503_15_gram879_left_eq : splitChild? row17503Orientation.signs box17503_15_gram869_right 0 0 1 10 (127423732327198) false = box17503_15_gram879_left := by decide +kernel

private def box17503_15_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram869_right 0 0 1 10 (127423732327198) true).map Grid.toRows)
private def box17503_15_gram879_right : Option (Grid 11) := box17503_15_gram879_rightRows.map Grid.ofRows
private theorem box17503_15_gram879_right_eq : splitChild? row17503Orientation.signs box17503_15_gram869_right 0 0 1 10 (127423732327198) true = box17503_15_gram879_right := by decide +kernel

private def box17503_15_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram879_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_15_gram880_run0 : Option (Grid 11) := box17503_15_gram880_run0Rows.map Grid.ofRows
private theorem box17503_15_gram880_run0_eq : (box17503_15_gram879_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_15_gram880_run0 := by decide +kernel

private theorem box17503_15_gram880_run : box17503_15_gram879_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_15_gram880_run0 :=
  box17503_15_gram880_run0_eq

private def box17503_15_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram880_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram880_left : Option (Grid 11) := box17503_15_gram880_leftRows.map Grid.ofRows
private theorem box17503_15_gram880_left_eq : splitChild? row17503Orientation.signs box17503_15_gram880_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram880_left := by decide +kernel

private def box17503_15_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram880_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram880_right : Option (Grid 11) := box17503_15_gram880_rightRows.map Grid.ofRows
private theorem box17503_15_gram880_right_eq : splitChild? row17503Orientation.signs box17503_15_gram880_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram880_right := by decide +kernel

private def box17503_15_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram880_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_15_gram881_run0 : Option (Grid 11) := box17503_15_gram881_run0Rows.map Grid.ofRows
private theorem box17503_15_gram881_run0_eq : (box17503_15_gram880_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_15_gram881_run0 := by decide +kernel

private theorem box17503_15_gram881_run : box17503_15_gram880_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_15_gram881_run0 :=
  box17503_15_gram881_run0_eq

private def box17503_15_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram881_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram881_left : Option (Grid 11) := box17503_15_gram881_leftRows.map Grid.ofRows
private theorem box17503_15_gram881_left_eq : splitChild? row17503Orientation.signs box17503_15_gram881_run0 0 0 1 8 (81750876334516) false = box17503_15_gram881_left := by decide +kernel

private def box17503_15_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram881_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram881_right : Option (Grid 11) := box17503_15_gram881_rightRows.map Grid.ofRows
private theorem box17503_15_gram881_right_eq : splitChild? row17503Orientation.signs box17503_15_gram881_run0 0 0 1 8 (81750876334516) true = box17503_15_gram881_right := by decide +kernel

private def box17503_15_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram881_left.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a2a082928192a082a0a9802180a2859184908492a1904184a082a02130321021a8a2859184408184a0a9808240421090844081904184a042a0a08140818031))).map Grid.toRows)
private def box17503_15_gram882_run0 : Option (Grid 11) := box17503_15_gram882_run0Rows.map Grid.ofRows
private theorem box17503_15_gram882_run0_eq : (box17503_15_gram881_left.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a2a082928192a082a0a9802180a2859184908492a1904184a082a02130321021a8a2859184408184a0a9808240421090844081904184a042a0a08140818031)) = box17503_15_gram882_run0 := by decide +kernel

private def box17503_15_gram882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram882_run0.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a2a082928192a082a0a9802180a2859184908492a1904184a082a02130321021a8a2859184408184a0a98082404210))).map Grid.toRows)
private def box17503_15_gram882_run8 : Option (Grid 11) := box17503_15_gram882_run8Rows.map Grid.ofRows
private theorem box17503_15_gram882_run8_eq : (box17503_15_gram882_run0.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a2a082928192a082a0a9802180a2859184908492a1904184a082a02130321021a8a2859184408184a0a98082404210)) = box17503_15_gram882_run8 := by decide +kernel

private def box17503_15_gram882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram882_run8.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a2a082928192a082a0a9802180a2859184908492a1904184a082a021303210))).map Grid.toRows)
private def box17503_15_gram882_run16 : Option (Grid 11) := box17503_15_gram882_run16Rows.map Grid.ofRows
private theorem box17503_15_gram882_run16_eq : (box17503_15_gram882_run8.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a2a082928192a082a0a9802180a2859184908492a1904184a082a021303210)) = box17503_15_gram882_run16 := by decide +kernel

private def box17503_15_gram882_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram882_run16.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a2a082928192a082a0a9802180a285))).map Grid.toRows)
private def box17503_15_gram882_run24 : Option (Grid 11) := box17503_15_gram882_run24Rows.map Grid.ofRows
private theorem box17503_15_gram882_run24_eq : (box17503_15_gram882_run16.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a2a082928192a082a0a9802180a285)) = box17503_15_gram882_run24 := by decide +kernel

private def box17503_15_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram882_run24.bind (run row17503Orientation.signs 5 0x908490a28490a940a285))).map Grid.toRows)
private def box17503_15_gram882_run32 : Option (Grid 11) := box17503_15_gram882_run32Rows.map Grid.ofRows
private theorem box17503_15_gram882_run32_eq : (box17503_15_gram882_run24.bind (run row17503Orientation.signs 5 0x908490a28490a940a285)) = box17503_15_gram882_run32 := by decide +kernel

private theorem box17503_15_gram882_run : box17503_15_gram881_left.bind (run row17503Orientation.signs 37 0x908490a28490a940a28590a2a082928192a082a0a9802180a2859184908492a1904184a082a02130321021a8a2859184408184a0a9808240421090844081904184a042a0a08140818031) = box17503_15_gram882_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x908490a28490a940a28590a2a082928192a082a0a9802180a2859184908492a1904184a082a02130321021a8a2859184408184a0a9808240421090844081904184a042a0a08140818031 box17503_15_gram882_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x908490a28490a940a28590a2a082928192a082a0a9802180a2859184908492a1904184a082a02130321021a8a2859184408184a0a98082404210 box17503_15_gram882_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x908490a28490a940a28590a2a082928192a082a0a9802180a2859184908492a1904184a082a021303210 box17503_15_gram882_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x908490a28490a940a28590a2a082928192a082a0a9802180a285 box17503_15_gram882_run24_eq (box17503_15_gram882_run32_eq))))

def box17503_15_gram882 : Tree 11 := .close 37 0x908490a28490a940a28590a2a082928192a082a0a9802180a2859184908492a1904184a082a02130321021a8a2859184408184a0a9808240421090844081904184a042a0a08140818031
private theorem box17503_15_gram882_checked : box17503_15_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram881_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram882_run (by decide +kernel)

private def box17503_15_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram881_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram883_run0 : Option (Grid 11) := box17503_15_gram883_run0Rows.map Grid.ofRows
private theorem box17503_15_gram883_run0_eq : (box17503_15_gram881_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram883_run0 := by decide +kernel

private theorem box17503_15_gram883_run : box17503_15_gram881_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram883_run0 :=
  box17503_15_gram883_run0_eq

private def box17503_15_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram883_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram883_left : Option (Grid 11) := box17503_15_gram883_leftRows.map Grid.ofRows
private theorem box17503_15_gram883_left_eq : splitChild? row17503Orientation.signs box17503_15_gram883_run0 0 0 1 10 (115145091884018) false = box17503_15_gram883_left := by decide +kernel

private def box17503_15_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram883_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram883_right : Option (Grid 11) := box17503_15_gram883_rightRows.map Grid.ofRows
private theorem box17503_15_gram883_right_eq : splitChild? row17503Orientation.signs box17503_15_gram883_run0 0 0 1 10 (115145091884018) true = box17503_15_gram883_right := by decide +kernel

private def box17503_15_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram883_left.bind (run row17503Orientation.signs 3 0x408184a1a081))).map Grid.toRows)
private def box17503_15_gram884_run0 : Option (Grid 11) := box17503_15_gram884_run0Rows.map Grid.ofRows
private theorem box17503_15_gram884_run0_eq : (box17503_15_gram883_left.bind (run row17503Orientation.signs 3 0x408184a1a081)) = box17503_15_gram884_run0 := by decide +kernel

private theorem box17503_15_gram884_run : box17503_15_gram883_left.bind (run row17503Orientation.signs 3 0x408184a1a081) = box17503_15_gram884_run0 :=
  box17503_15_gram884_run0_eq

private def box17503_15_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram884_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram884_left : Option (Grid 11) := box17503_15_gram884_leftRows.map Grid.ofRows
private theorem box17503_15_gram884_left_eq : splitChild? row17503Orientation.signs box17503_15_gram884_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram884_left := by decide +kernel

private def box17503_15_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram884_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram884_right : Option (Grid 11) := box17503_15_gram884_rightRows.map Grid.ofRows
private theorem box17503_15_gram884_right_eq : splitChild? row17503Orientation.signs box17503_15_gram884_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram884_right := by decide +kernel

private def box17503_15_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram884_left.bind (run row17503Orientation.signs 8 0xa940a9209276a285908490a2a08292a172a190814081904182a0a9802180a2859184908482a1904184a0218082a5a285a081))).map Grid.toRows)
private def box17503_15_gram885_run0 : Option (Grid 11) := box17503_15_gram885_run0Rows.map Grid.ofRows
private theorem box17503_15_gram885_run0_eq : (box17503_15_gram884_left.bind (run row17503Orientation.signs 8 0xa940a9209276a285908490a2a08292a172a190814081904182a0a9802180a2859184908482a1904184a0218082a5a285a081)) = box17503_15_gram885_run0 := by decide +kernel

private def box17503_15_gram885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram885_run0.bind (run row17503Orientation.signs 8 0xa940a9209276a285908490a2a08292a172a190814081904182a0a9802180a2859184))).map Grid.toRows)
private def box17503_15_gram885_run8 : Option (Grid 11) := box17503_15_gram885_run8Rows.map Grid.ofRows
private theorem box17503_15_gram885_run8_eq : (box17503_15_gram885_run0.bind (run row17503Orientation.signs 8 0xa940a9209276a285908490a2a08292a172a190814081904182a0a9802180a2859184)) = box17503_15_gram885_run8 := by decide +kernel

private def box17503_15_gram885_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram885_run8.bind (run row17503Orientation.signs 8 0xa940a9209276a285908490a2a08292a172a1))).map Grid.toRows)
private def box17503_15_gram885_run16 : Option (Grid 11) := box17503_15_gram885_run16Rows.map Grid.ofRows
private theorem box17503_15_gram885_run16_eq : (box17503_15_gram885_run8.bind (run row17503Orientation.signs 8 0xa940a9209276a285908490a2a08292a172a1)) = box17503_15_gram885_run16 := by decide +kernel

private def box17503_15_gram885_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram885_run16.bind (run row17503Orientation.signs 1 0xa940))).map Grid.toRows)
private def box17503_15_gram885_run24 : Option (Grid 11) := box17503_15_gram885_run24Rows.map Grid.ofRows
private theorem box17503_15_gram885_run24_eq : (box17503_15_gram885_run16.bind (run row17503Orientation.signs 1 0xa940)) = box17503_15_gram885_run24 := by decide +kernel

private theorem box17503_15_gram885_run : box17503_15_gram884_left.bind (run row17503Orientation.signs 25 0xa940a9209276a285908490a2a08292a172a190814081904182a0a9802180a2859184908482a1904184a0218082a5a285a081) = box17503_15_gram885_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa940a9209276a285908490a2a08292a172a190814081904182a0a9802180a2859184908482a1904184a0218082a5a285a081 box17503_15_gram885_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa940a9209276a285908490a2a08292a172a190814081904182a0a9802180a2859184 box17503_15_gram885_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa940a9209276a285908490a2a08292a172a1 box17503_15_gram885_run16_eq (box17503_15_gram885_run24_eq)))

def box17503_15_gram885 : Tree 11 := .close 25 0xa940a9209276a285908490a2a08292a172a190814081904182a0a9802180a2859184908482a1904184a0218082a5a285a081
private theorem box17503_15_gram885_checked : box17503_15_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram884_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram885_run (by decide +kernel)

private def box17503_15_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram884_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a981978182a0a285918484a08240421075a84081a371873184a042a0718387a1a381a081408184a0))).map Grid.toRows)
private def box17503_15_gram886_run0 : Option (Grid 11) := box17503_15_gram886_run0Rows.map Grid.ofRows
private theorem box17503_15_gram886_run0_eq : (box17503_15_gram884_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a981978182a0a285918484a08240421075a84081a371873184a042a0718387a1a381a081408184a0)) = box17503_15_gram886_run0 := by decide +kernel

private def box17503_15_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram886_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a981978182a0a285918484a08240421075a84081a3718731))).map Grid.toRows)
private def box17503_15_gram886_run8 : Option (Grid 11) := box17503_15_gram886_run8Rows.map Grid.ofRows
private theorem box17503_15_gram886_run8_eq : (box17503_15_gram886_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a981978182a0a285918484a08240421075a84081a3718731)) = box17503_15_gram886_run8 := by decide +kernel

private def box17503_15_gram886_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram886_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a981978182a0a285))).map Grid.toRows)
private def box17503_15_gram886_run16 : Option (Grid 11) := box17503_15_gram886_run16Rows.map Grid.ofRows
private theorem box17503_15_gram886_run16_eq : (box17503_15_gram886_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285a981978182a0a285)) = box17503_15_gram886_run16 := by decide +kernel

private def box17503_15_gram886_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram886_run16.bind (run row17503Orientation.signs 2 0x312021a9))).map Grid.toRows)
private def box17503_15_gram886_run24 : Option (Grid 11) := box17503_15_gram886_run24Rows.map Grid.ofRows
private theorem box17503_15_gram886_run24_eq : (box17503_15_gram886_run16.bind (run row17503Orientation.signs 2 0x312021a9)) = box17503_15_gram886_run24 := by decide +kernel

private theorem box17503_15_gram886_run : box17503_15_gram884_right.bind (run row17503Orientation.signs 26 0x312021a932a89276a2857285a981978182a0a285918484a08240421075a84081a371873184a042a0718387a1a381a081408184a0) = box17503_15_gram886_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312021a932a89276a2857285a981978182a0a285918484a08240421075a84081a371873184a042a0718387a1a381a081408184a0 box17503_15_gram886_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312021a932a89276a2857285a981978182a0a285918484a08240421075a84081a3718731 box17503_15_gram886_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312021a932a89276a2857285a981978182a0a285 box17503_15_gram886_run16_eq (box17503_15_gram886_run24_eq)))

def box17503_15_gram886 : Tree 11 := .close 26 0x312021a932a89276a2857285a981978182a0a285918484a08240421075a84081a371873184a042a0718387a1a381a081408184a0
private theorem box17503_15_gram886_checked : box17503_15_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram884_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram886_run (by decide +kernel)

def box17503_15_gram884 : Tree 11 := .split 3 0x408184a1a081 8 10 (-139702372770378) box17503_15_gram885 box17503_15_gram886
private theorem box17503_15_gram884_checked : box17503_15_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram883_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram884_run box17503_15_gram884_left_eq box17503_15_gram884_right_eq box17503_15_gram885_checked box17503_15_gram886_checked

private def box17503_15_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram883_right.bind (run row17503Orientation.signs 8 0x90415183408153a891a484a1a381a081))).map Grid.toRows)
private def box17503_15_gram887_run0 : Option (Grid 11) := box17503_15_gram887_run0Rows.map Grid.ofRows
private theorem box17503_15_gram887_run0_eq : (box17503_15_gram883_right.bind (run row17503Orientation.signs 8 0x90415183408153a891a484a1a381a081)) = box17503_15_gram887_run0 := by decide +kernel

private theorem box17503_15_gram887_run : box17503_15_gram883_right.bind (run row17503Orientation.signs 8 0x90415183408153a891a484a1a381a081) = box17503_15_gram887_run0 :=
  box17503_15_gram887_run0_eq

private def box17503_15_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram887_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram887_left : Option (Grid 11) := box17503_15_gram887_leftRows.map Grid.ofRows
private theorem box17503_15_gram887_left_eq : splitChild? row17503Orientation.signs box17503_15_gram887_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram887_left := by decide +kernel

private def box17503_15_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram887_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram887_right : Option (Grid 11) := box17503_15_gram887_rightRows.map Grid.ofRows
private theorem box17503_15_gram887_right_eq : splitChild? row17503Orientation.signs box17503_15_gram887_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram887_right := by decide +kernel

private def box17503_15_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram887_left.bind (run row17503Orientation.signs 8 0x809490a2408184a092a0a980a2859084a082a28182a02180a28582544281908184a042a0218082a5a2859184a08184a0))).map Grid.toRows)
private def box17503_15_gram888_run0 : Option (Grid 11) := box17503_15_gram888_run0Rows.map Grid.ofRows
private theorem box17503_15_gram888_run0_eq : (box17503_15_gram887_left.bind (run row17503Orientation.signs 8 0x809490a2408184a092a0a980a2859084a082a28182a02180a28582544281908184a042a0218082a5a2859184a08184a0)) = box17503_15_gram888_run0 := by decide +kernel

private def box17503_15_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram888_run0.bind (run row17503Orientation.signs 8 0x809490a2408184a092a0a980a2859084a082a28182a02180a285825442819081))).map Grid.toRows)
private def box17503_15_gram888_run8 : Option (Grid 11) := box17503_15_gram888_run8Rows.map Grid.ofRows
private theorem box17503_15_gram888_run8_eq : (box17503_15_gram888_run0.bind (run row17503Orientation.signs 8 0x809490a2408184a092a0a980a2859084a082a28182a02180a285825442819081)) = box17503_15_gram888_run8 := by decide +kernel

private def box17503_15_gram888_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram888_run8.bind (run row17503Orientation.signs 8 0x809490a2408184a092a0a980a2859084))).map Grid.toRows)
private def box17503_15_gram888_run16 : Option (Grid 11) := box17503_15_gram888_run16Rows.map Grid.ofRows
private theorem box17503_15_gram888_run16_eq : (box17503_15_gram888_run8.bind (run row17503Orientation.signs 8 0x809490a2408184a092a0a980a2859084)) = box17503_15_gram888_run16 := by decide +kernel

private theorem box17503_15_gram888_run : box17503_15_gram887_left.bind (run row17503Orientation.signs 24 0x809490a2408184a092a0a980a2859084a082a28182a02180a28582544281908184a042a0218082a5a2859184a08184a0) = box17503_15_gram888_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2408184a092a0a980a2859084a082a28182a02180a28582544281908184a042a0218082a5a2859184a08184a0 box17503_15_gram888_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2408184a092a0a980a2859084a082a28182a02180a285825442819081 box17503_15_gram888_run8_eq (box17503_15_gram888_run16_eq))

def box17503_15_gram888 : Tree 11 := .close 24 0x809490a2408184a092a0a980a2859084a082a28182a02180a28582544281908184a042a0218082a5a2859184a08184a0
private theorem box17503_15_gram888_checked : box17503_15_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram887_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram888_run (by decide +kernel)

private def box17503_15_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram887_right.bind (run row17503Orientation.signs 6 0xa25184a051a8a081408184a0))).map Grid.toRows)
private def box17503_15_gram889_run0 : Option (Grid 11) := box17503_15_gram889_run0Rows.map Grid.ofRows
private theorem box17503_15_gram889_run0_eq : (box17503_15_gram887_right.bind (run row17503Orientation.signs 6 0xa25184a051a8a081408184a0)) = box17503_15_gram889_run0 := by decide +kernel

private theorem box17503_15_gram889_run : box17503_15_gram887_right.bind (run row17503Orientation.signs 6 0xa25184a051a8a081408184a0) = box17503_15_gram889_run0 :=
  box17503_15_gram889_run0_eq

private def box17503_15_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram889_run0 0 0 1 8 (93685346199692) false).map Grid.toRows)
private def box17503_15_gram889_left : Option (Grid 11) := box17503_15_gram889_leftRows.map Grid.ofRows
private theorem box17503_15_gram889_left_eq : splitChild? row17503Orientation.signs box17503_15_gram889_run0 0 0 1 8 (93685346199692) false = box17503_15_gram889_left := by decide +kernel

private def box17503_15_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram889_run0 0 0 1 8 (93685346199692) true).map Grid.toRows)
private def box17503_15_gram889_right : Option (Grid 11) := box17503_15_gram889_rightRows.map Grid.ofRows
private theorem box17503_15_gram889_right_eq : splitChild? row17503Orientation.signs box17503_15_gram889_run0 0 0 1 8 (93685346199692) true = box17503_15_gram889_right := by decide +kernel

private def box17503_15_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram889_left.bind (run row17503Orientation.signs 8 0x9084905292a1a2814081a25184a082a0a98095802180a25050a89184908450a2a08140818031))).map Grid.toRows)
private def box17503_15_gram890_run0 : Option (Grid 11) := box17503_15_gram890_run0Rows.map Grid.ofRows
private theorem box17503_15_gram890_run0_eq : (box17503_15_gram889_left.bind (run row17503Orientation.signs 8 0x9084905292a1a2814081a25184a082a0a98095802180a25050a89184908450a2a08140818031)) = box17503_15_gram890_run0 := by decide +kernel

private def box17503_15_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram890_run0.bind (run row17503Orientation.signs 8 0x9084905292a1a2814081a25184a082a0a98095802180))).map Grid.toRows)
private def box17503_15_gram890_run8 : Option (Grid 11) := box17503_15_gram890_run8Rows.map Grid.ofRows
private theorem box17503_15_gram890_run8_eq : (box17503_15_gram890_run0.bind (run row17503Orientation.signs 8 0x9084905292a1a2814081a25184a082a0a98095802180)) = box17503_15_gram890_run8 := by decide +kernel

private def box17503_15_gram890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram890_run8.bind (run row17503Orientation.signs 3 0x9084905292a1))).map Grid.toRows)
private def box17503_15_gram890_run16 : Option (Grid 11) := box17503_15_gram890_run16Rows.map Grid.ofRows
private theorem box17503_15_gram890_run16_eq : (box17503_15_gram890_run8.bind (run row17503Orientation.signs 3 0x9084905292a1)) = box17503_15_gram890_run16 := by decide +kernel

private theorem box17503_15_gram890_run : box17503_15_gram889_left.bind (run row17503Orientation.signs 19 0x9084905292a1a2814081a25184a082a0a98095802180a25050a89184908450a2a08140818031) = box17503_15_gram890_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9084905292a1a2814081a25184a082a0a98095802180a25050a89184908450a2a08140818031 box17503_15_gram890_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9084905292a1a2814081a25184a082a0a98095802180 box17503_15_gram890_run8_eq (box17503_15_gram890_run16_eq))

def box17503_15_gram890 : Tree 11 := .close 19 0x9084905292a1a2814081a25184a082a0a98095802180a25050a89184908450a2a08140818031
private theorem box17503_15_gram890_checked : box17503_15_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram889_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram890_run (by decide +kernel)

private def box17503_15_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram889_right.bind (run row17503Orientation.signs 8 0xa920a2859084a082905292a182a1a2814081a25184a082a0a98095802180215051a850a89184908450a2a0818031))).map Grid.toRows)
private def box17503_15_gram891_run0 : Option (Grid 11) := box17503_15_gram891_run0Rows.map Grid.ofRows
private theorem box17503_15_gram891_run0_eq : (box17503_15_gram889_right.bind (run row17503Orientation.signs 8 0xa920a2859084a082905292a182a1a2814081a25184a082a0a98095802180215051a850a89184908450a2a0818031)) = box17503_15_gram891_run0 := by decide +kernel

private def box17503_15_gram891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram891_run0.bind (run row17503Orientation.signs 8 0xa920a2859084a082905292a182a1a2814081a25184a082a0a98095802180))).map Grid.toRows)
private def box17503_15_gram891_run8 : Option (Grid 11) := box17503_15_gram891_run8Rows.map Grid.ofRows
private theorem box17503_15_gram891_run8_eq : (box17503_15_gram891_run0.bind (run row17503Orientation.signs 8 0xa920a2859084a082905292a182a1a2814081a25184a082a0a98095802180)) = box17503_15_gram891_run8 := by decide +kernel

private def box17503_15_gram891_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram891_run8.bind (run row17503Orientation.signs 7 0xa920a2859084a082905292a182a1))).map Grid.toRows)
private def box17503_15_gram891_run16 : Option (Grid 11) := box17503_15_gram891_run16Rows.map Grid.ofRows
private theorem box17503_15_gram891_run16_eq : (box17503_15_gram891_run8.bind (run row17503Orientation.signs 7 0xa920a2859084a082905292a182a1)) = box17503_15_gram891_run16 := by decide +kernel

private theorem box17503_15_gram891_run : box17503_15_gram889_right.bind (run row17503Orientation.signs 23 0xa920a2859084a082905292a182a1a2814081a25184a082a0a98095802180215051a850a89184908450a2a0818031) = box17503_15_gram891_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa920a2859084a082905292a182a1a2814081a25184a082a0a98095802180215051a850a89184908450a2a0818031 box17503_15_gram891_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa920a2859084a082905292a182a1a2814081a25184a082a0a98095802180 box17503_15_gram891_run8_eq (box17503_15_gram891_run16_eq))

def box17503_15_gram891 : Tree 11 := .close 23 0xa920a2859084a082905292a182a1a2814081a25184a082a0a98095802180215051a850a89184908450a2a0818031
private theorem box17503_15_gram891_checked : box17503_15_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram889_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram891_run (by decide +kernel)

def box17503_15_gram889 : Tree 11 := .split 6 0xa25184a051a8a081408184a0 1 8 (93685346199692) box17503_15_gram890 box17503_15_gram891
private theorem box17503_15_gram889_checked : box17503_15_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram887_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram889_run box17503_15_gram889_left_eq box17503_15_gram889_right_eq box17503_15_gram890_checked box17503_15_gram891_checked

def box17503_15_gram887 : Tree 11 := .split 8 0x90415183408153a891a484a1a381a081 8 10 (-139702372770378) box17503_15_gram888 box17503_15_gram889
private theorem box17503_15_gram887_checked : box17503_15_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram883_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram887_run box17503_15_gram887_left_eq box17503_15_gram887_right_eq box17503_15_gram888_checked box17503_15_gram889_checked

def box17503_15_gram883 : Tree 11 := .split 1 0x8031 1 10 (115145091884018) box17503_15_gram884 box17503_15_gram887
private theorem box17503_15_gram883_checked : box17503_15_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram881_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram883_run box17503_15_gram883_left_eq box17503_15_gram883_right_eq box17503_15_gram884_checked box17503_15_gram887_checked

def box17503_15_gram881 : Tree 11 := .split 1 0x82a5 1 8 (81750876334516) box17503_15_gram882 box17503_15_gram883
private theorem box17503_15_gram881_checked : box17503_15_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram880_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram881_run box17503_15_gram881_left_eq box17503_15_gram881_right_eq box17503_15_gram882_checked box17503_15_gram883_checked

private def box17503_15_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram880_right.bind (run row17503Orientation.signs 5 0x408184a0408184a0a081))).map Grid.toRows)
private def box17503_15_gram892_run0 : Option (Grid 11) := box17503_15_gram892_run0Rows.map Grid.ofRows
private theorem box17503_15_gram892_run0_eq : (box17503_15_gram880_right.bind (run row17503Orientation.signs 5 0x408184a0408184a0a081)) = box17503_15_gram892_run0 := by decide +kernel

private theorem box17503_15_gram892_run : box17503_15_gram880_right.bind (run row17503Orientation.signs 5 0x408184a0408184a0a081) = box17503_15_gram892_run0 :=
  box17503_15_gram892_run0_eq

private def box17503_15_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram892_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram892_left : Option (Grid 11) := box17503_15_gram892_leftRows.map Grid.ofRows
private theorem box17503_15_gram892_left_eq : splitChild? row17503Orientation.signs box17503_15_gram892_run0 0 0 1 8 (81750876334516) false = box17503_15_gram892_left := by decide +kernel

private def box17503_15_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram892_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram892_right : Option (Grid 11) := box17503_15_gram892_rightRows.map Grid.ofRows
private theorem box17503_15_gram892_right_eq : splitChild? row17503Orientation.signs box17503_15_gram892_run0 0 0 1 8 (81750876334516) true = box17503_15_gram892_right := by decide +kernel

private def box17503_15_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram892_left.bind (run row17503Orientation.signs 8 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a032a021303210a28591a49184a98184a082a0a285918482a14081904184a021a0a25050a850a2a381a0814081803184a0))).map Grid.toRows)
private def box17503_15_gram893_run0 : Option (Grid 11) := box17503_15_gram893_run0Rows.map Grid.ofRows
private theorem box17503_15_gram893_run0_eq : (box17503_15_gram892_left.bind (run row17503Orientation.signs 8 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a032a021303210a28591a49184a98184a082a0a285918482a14081904184a021a0a25050a850a2a381a0814081803184a0)) = box17503_15_gram893_run0 := by decide +kernel

private def box17503_15_gram893_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram893_run0.bind (run row17503Orientation.signs 8 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a032a021303210a28591a49184a98184a082a0a285918482a14081904184a021a0))).map Grid.toRows)
private def box17503_15_gram893_run8 : Option (Grid 11) := box17503_15_gram893_run8Rows.map Grid.ofRows
private theorem box17503_15_gram893_run8_eq : (box17503_15_gram893_run0.bind (run row17503Orientation.signs 8 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a032a021303210a28591a49184a98184a082a0a285918482a14081904184a021a0)) = box17503_15_gram893_run8 := by decide +kernel

private def box17503_15_gram893_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram893_run8.bind (run row17503Orientation.signs 8 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a032a021303210a28591a49184a98184a0))).map Grid.toRows)
private def box17503_15_gram893_run16 : Option (Grid 11) := box17503_15_gram893_run16Rows.map Grid.ofRows
private theorem box17503_15_gram893_run16_eq : (box17503_15_gram893_run8.bind (run row17503Orientation.signs 8 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a032a021303210a28591a49184a98184a0)) = box17503_15_gram893_run16 := by decide +kernel

private def box17503_15_gram893_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram893_run16.bind (run row17503Orientation.signs 8 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a0))).map Grid.toRows)
private def box17503_15_gram893_run24 : Option (Grid 11) := box17503_15_gram893_run24Rows.map Grid.ofRows
private theorem box17503_15_gram893_run24_eq : (box17503_15_gram893_run16.bind (run row17503Orientation.signs 8 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a0)) = box17503_15_gram893_run24 := by decide +kernel

private def box17503_15_gram893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram893_run24.bind (run row17503Orientation.signs 8 0x421021a94098a28592a491a490a282a042a0a940))).map Grid.toRows)
private def box17503_15_gram893_run32 : Option (Grid 11) := box17503_15_gram893_run32Rows.map Grid.ofRows
private theorem box17503_15_gram893_run32_eq : (box17503_15_gram893_run24.bind (run row17503Orientation.signs 8 0x421021a94098a28592a491a490a282a042a0a940)) = box17503_15_gram893_run32 := by decide +kernel

private def box17503_15_gram893_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram893_run32.bind (run row17503Orientation.signs 2 0x421021a9))).map Grid.toRows)
private def box17503_15_gram893_run40 : Option (Grid 11) := box17503_15_gram893_run40Rows.map Grid.ofRows
private theorem box17503_15_gram893_run40_eq : (box17503_15_gram893_run32.bind (run row17503Orientation.signs 2 0x421021a9)) = box17503_15_gram893_run40 := by decide +kernel

private theorem box17503_15_gram893_run : box17503_15_gram892_left.bind (run row17503Orientation.signs 42 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a032a021303210a28591a49184a98184a082a0a285918482a14081904184a021a0a25050a850a2a381a0814081803184a0) = box17503_15_gram893_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a032a021303210a28591a49184a98184a082a0a285918482a14081904184a021a0a25050a850a2a381a0814081803184a0 box17503_15_gram893_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a032a021303210a28591a49184a98184a082a0a285918482a14081904184a021a0 box17503_15_gram893_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a032a021303210a28591a49184a98184a0 box17503_15_gram893_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a0 box17503_15_gram893_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x421021a94098a28592a491a490a282a042a0a940 box17503_15_gram893_run32_eq (box17503_15_gram893_run40_eq)))))

def box17503_15_gram893 : Tree 11 := .close 42 0x421021a94098a28592a491a490a282a042a0a940a920a2859062603292a1a981908182a032a021303210a28591a49184a98184a082a0a285918482a14081904184a021a0a25050a850a2a381a0814081803184a0
private theorem box17503_15_gram893_checked : box17503_15_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram892_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram893_run (by decide +kernel)

private def box17503_15_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram892_right.bind (run row17503Orientation.signs 8 0x408184a0408184a051a050a8a081904187318031))).map Grid.toRows)
private def box17503_15_gram894_run0 : Option (Grid 11) := box17503_15_gram894_run0Rows.map Grid.ofRows
private theorem box17503_15_gram894_run0_eq : (box17503_15_gram892_right.bind (run row17503Orientation.signs 8 0x408184a0408184a051a050a8a081904187318031)) = box17503_15_gram894_run0 := by decide +kernel

private def box17503_15_gram894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram894_run0.bind (run row17503Orientation.signs 2 0x408184a0))).map Grid.toRows)
private def box17503_15_gram894_run8 : Option (Grid 11) := box17503_15_gram894_run8Rows.map Grid.ofRows
private theorem box17503_15_gram894_run8_eq : (box17503_15_gram894_run0.bind (run row17503Orientation.signs 2 0x408184a0)) = box17503_15_gram894_run8 := by decide +kernel

private theorem box17503_15_gram894_run : box17503_15_gram892_right.bind (run row17503Orientation.signs 10 0x408184a0408184a051a050a8a081904187318031) = box17503_15_gram894_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x408184a0408184a051a050a8a081904187318031 box17503_15_gram894_run0_eq (box17503_15_gram894_run8_eq)

private def box17503_15_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram894_run8 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram894_left : Option (Grid 11) := box17503_15_gram894_leftRows.map Grid.ofRows
private theorem box17503_15_gram894_left_eq : splitChild? row17503Orientation.signs box17503_15_gram894_run8 0 0 1 10 (115145091884018) false = box17503_15_gram894_left := by decide +kernel

private def box17503_15_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram894_run8 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram894_right : Option (Grid 11) := box17503_15_gram894_rightRows.map Grid.ofRows
private theorem box17503_15_gram894_right_eq : splitChild? row17503Orientation.signs box17503_15_gram894_run8 0 0 1 10 (115145091884018) true = box17503_15_gram894_right := by decide +kernel

private def box17503_15_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram894_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a075a8a087a285918482a1a251873184a021a082402130421032105187a08775837183708387a1408184a042a021a053a851a887a3a381a081))).map Grid.toRows)
private def box17503_15_gram895_run0 : Option (Grid 11) := box17503_15_gram895_run0Rows.map Grid.ofRows
private theorem box17503_15_gram895_run0_eq : (box17503_15_gram894_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a075a8a087a285918482a1a251873184a021a082402130421032105187a08775837183708387a1408184a042a021a053a851a887a3a381a081)) = box17503_15_gram895_run0 := by decide +kernel

private def box17503_15_gram895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram895_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a075a8a087a285918482a1a251873184a021a082402130421032105187a08775837183708387a14081))).map Grid.toRows)
private def box17503_15_gram895_run8 : Option (Grid 11) := box17503_15_gram895_run8Rows.map Grid.ofRows
private theorem box17503_15_gram895_run8_eq : (box17503_15_gram895_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a075a8a087a285918482a1a251873184a021a082402130421032105187a08775837183708387a14081)) = box17503_15_gram895_run8 := by decide +kernel

private def box17503_15_gram895_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram895_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a075a8a087a285918482a1a251873184a021a0824021304210))).map Grid.toRows)
private def box17503_15_gram895_run16 : Option (Grid 11) := box17503_15_gram895_run16Rows.map Grid.ofRows
private theorem box17503_15_gram895_run16_eq : (box17503_15_gram895_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a075a8a087a285918482a1a251873184a021a0824021304210)) = box17503_15_gram895_run16 := by decide +kernel

private def box17503_15_gram895_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram895_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a075a8a087a2859184))).map Grid.toRows)
private def box17503_15_gram895_run24 : Option (Grid 11) := box17503_15_gram895_run24Rows.map Grid.ofRows
private theorem box17503_15_gram895_run24_eq : (box17503_15_gram895_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a075a8a087a2859184)) = box17503_15_gram895_run24 := by decide +kernel

private def box17503_15_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram895_run24.bind (run row17503Orientation.signs 4 0xa21021a99276a285))).map Grid.toRows)
private def box17503_15_gram895_run32 : Option (Grid 11) := box17503_15_gram895_run32Rows.map Grid.ofRows
private theorem box17503_15_gram895_run32_eq : (box17503_15_gram895_run24.bind (run row17503Orientation.signs 4 0xa21021a99276a285)) = box17503_15_gram895_run32 := by decide +kernel

private theorem box17503_15_gram895_run : box17503_15_gram894_left.bind (run row17503Orientation.signs 36 0xa21021a99276a2857285a981978182a075a8a087a285918482a1a251873184a021a082402130421032105187a08775837183708387a1408184a042a021a053a851a887a3a381a081) = box17503_15_gram895_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa21021a99276a2857285a981978182a075a8a087a285918482a1a251873184a021a082402130421032105187a08775837183708387a1408184a042a021a053a851a887a3a381a081 box17503_15_gram895_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa21021a99276a2857285a981978182a075a8a087a285918482a1a251873184a021a082402130421032105187a08775837183708387a14081 box17503_15_gram895_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa21021a99276a2857285a981978182a075a8a087a285918482a1a251873184a021a0824021304210 box17503_15_gram895_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a2857285a981978182a075a8a087a2859184 box17503_15_gram895_run24_eq (box17503_15_gram895_run32_eq))))

def box17503_15_gram895 : Tree 11 := .close 36 0xa21021a99276a2857285a981978182a075a8a087a285918482a1a251873184a021a082402130421032105187a08775837183708387a1408184a042a021a053a851a887a3a381a081
private theorem box17503_15_gram895_checked : box17503_15_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram894_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram895_run (by decide +kernel)

private def box17503_15_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram894_right.bind (run row17503Orientation.signs 4 0x408184a042a0a041))).map Grid.toRows)
private def box17503_15_gram896_run0 : Option (Grid 11) := box17503_15_gram896_run0Rows.map Grid.ofRows
private theorem box17503_15_gram896_run0_eq : (box17503_15_gram894_right.bind (run row17503Orientation.signs 4 0x408184a042a0a041)) = box17503_15_gram896_run0 := by decide +kernel

private theorem box17503_15_gram896_run : box17503_15_gram894_right.bind (run row17503Orientation.signs 4 0x408184a042a0a041) = box17503_15_gram896_run0 :=
  box17503_15_gram896_run0_eq

private def box17503_15_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram896_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram896_left : Option (Grid 11) := box17503_15_gram896_leftRows.map Grid.ofRows
private theorem box17503_15_gram896_left_eq : splitChild? row17503Orientation.signs box17503_15_gram896_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram896_left := by decide +kernel

private def box17503_15_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram896_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram896_right : Option (Grid 11) := box17503_15_gram896_rightRows.map Grid.ofRows
private theorem box17503_15_gram896_right_eq : splitChild? row17503Orientation.signs box17503_15_gram896_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram896_right := by decide +kernel

private def box17503_15_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram896_left.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285978182a042a0958075a8a28591849084718387a154a184a08240421051a850a882a587a3a381408184a0))).map Grid.toRows)
private def box17503_15_gram897_run0 : Option (Grid 11) := box17503_15_gram897_run0Rows.map Grid.ofRows
private theorem box17503_15_gram897_run0_eq : (box17503_15_gram896_left.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285978182a042a0958075a8a28591849084718387a154a184a08240421051a850a882a587a3a381408184a0)) = box17503_15_gram897_run0 := by decide +kernel

private def box17503_15_gram897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram897_run0.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285978182a042a0958075a8a28591849084718387a154a184a08240))).map Grid.toRows)
private def box17503_15_gram897_run8 : Option (Grid 11) := box17503_15_gram897_run8Rows.map Grid.ofRows
private theorem box17503_15_gram897_run8_eq : (box17503_15_gram897_run0.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285978182a042a0958075a8a28591849084718387a154a184a08240)) = box17503_15_gram897_run8 := by decide +kernel

private def box17503_15_gram897_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram897_run8.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285978182a042a0958075a8))).map Grid.toRows)
private def box17503_15_gram897_run16 : Option (Grid 11) := box17503_15_gram897_run16Rows.map Grid.ofRows
private theorem box17503_15_gram897_run16_eq : (box17503_15_gram897_run8.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285978182a042a0958075a8)) = box17503_15_gram897_run16 := by decide +kernel

private def box17503_15_gram897_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram897_run16.bind (run row17503Orientation.signs 5 0x5420429882a772969276))).map Grid.toRows)
private def box17503_15_gram897_run24 : Option (Grid 11) := box17503_15_gram897_run24Rows.map Grid.ofRows
private theorem box17503_15_gram897_run24_eq : (box17503_15_gram897_run16.bind (run row17503Orientation.signs 5 0x5420429882a772969276)) = box17503_15_gram897_run24 := by decide +kernel

private theorem box17503_15_gram897_run : box17503_15_gram896_left.bind (run row17503Orientation.signs 29 0x5420429882a772969276a28592857285978182a042a0958075a8a28591849084718387a154a184a08240421051a850a882a587a3a381408184a0) = box17503_15_gram897_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x5420429882a772969276a28592857285978182a042a0958075a8a28591849084718387a154a184a08240421051a850a882a587a3a381408184a0 box17503_15_gram897_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x5420429882a772969276a28592857285978182a042a0958075a8a28591849084718387a154a184a08240 box17503_15_gram897_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x5420429882a772969276a28592857285978182a042a0958075a8 box17503_15_gram897_run16_eq (box17503_15_gram897_run24_eq)))

def box17503_15_gram897 : Tree 11 := .close 29 0x5420429882a772969276a28592857285978182a042a0958075a8a28591849084718387a154a184a08240421051a850a882a587a3a381408184a0
private theorem box17503_15_gram897_checked : box17503_15_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram896_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram897_run (by decide +kernel)

private def box17503_15_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram896_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285978182a0958075a8a28591849084718387a182a1a25184a051a850a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_15_gram898_run0 : Option (Grid 11) := box17503_15_gram898_run0Rows.map Grid.ofRows
private theorem box17503_15_gram898_run0_eq : (box17503_15_gram896_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285978182a0958075a8a28591849084718387a182a1a25184a051a850a887a3a381a081408184a0)) = box17503_15_gram898_run0 := by decide +kernel

private def box17503_15_gram898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram898_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285978182a0958075a8a28591849084718387a182a1a251))).map Grid.toRows)
private def box17503_15_gram898_run8 : Option (Grid 11) := box17503_15_gram898_run8Rows.map Grid.ofRows
private theorem box17503_15_gram898_run8_eq : (box17503_15_gram898_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285978182a0958075a8a28591849084718387a182a1a251)) = box17503_15_gram898_run8 := by decide +kernel

private def box17503_15_gram898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram898_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285978182a09580))).map Grid.toRows)
private def box17503_15_gram898_run16 : Option (Grid 11) := box17503_15_gram898_run16Rows.map Grid.ofRows
private theorem box17503_15_gram898_run16_eq : (box17503_15_gram898_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285978182a09580)) = box17503_15_gram898_run16 := by decide +kernel

private def box17503_15_gram898_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram898_run16.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_15_gram898_run24 : Option (Grid 11) := box17503_15_gram898_run24Rows.map Grid.ofRows
private theorem box17503_15_gram898_run24_eq : (box17503_15_gram898_run16.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_15_gram898_run24 := by decide +kernel

private theorem box17503_15_gram898_run : box17503_15_gram896_right.bind (run row17503Orientation.signs 26 0x21a7219772969276a28592857285978182a0958075a8a28591849084718387a182a1a25184a051a850a887a3a381a081408184a0) = box17503_15_gram898_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a28592857285978182a0958075a8a28591849084718387a182a1a25184a051a850a887a3a381a081408184a0 box17503_15_gram898_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a28592857285978182a0958075a8a28591849084718387a182a1a251 box17503_15_gram898_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a28592857285978182a09580 box17503_15_gram898_run16_eq (box17503_15_gram898_run24_eq)))

def box17503_15_gram898 : Tree 11 := .close 26 0x21a7219772969276a28592857285978182a0958075a8a28591849084718387a182a1a25184a051a850a887a3a381a081408184a0
private theorem box17503_15_gram898_checked : box17503_15_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram896_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram898_run (by decide +kernel)

def box17503_15_gram896 : Tree 11 := .split 4 0x408184a042a0a041 8 10 (-115145091884018) box17503_15_gram897 box17503_15_gram898
private theorem box17503_15_gram896_checked : box17503_15_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram894_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram896_run box17503_15_gram896_left_eq box17503_15_gram896_right_eq box17503_15_gram897_checked box17503_15_gram898_checked

def box17503_15_gram894 : Tree 11 := .split 10 0x408184a0408184a051a050a8a081904187318031 1 10 (115145091884018) box17503_15_gram895 box17503_15_gram896
private theorem box17503_15_gram894_checked : box17503_15_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram892_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram894_run box17503_15_gram894_left_eq box17503_15_gram894_right_eq box17503_15_gram895_checked box17503_15_gram896_checked

def box17503_15_gram892 : Tree 11 := .split 5 0x408184a0408184a0a081 1 8 (81750876334516) box17503_15_gram893 box17503_15_gram894
private theorem box17503_15_gram892_checked : box17503_15_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram880_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram892_run box17503_15_gram892_left_eq box17503_15_gram892_right_eq box17503_15_gram893_checked box17503_15_gram894_checked

def box17503_15_gram880 : Tree 11 := .split 3 0xa041408184a1 8 10 (-127423732327198) box17503_15_gram881 box17503_15_gram892
private theorem box17503_15_gram880_checked : box17503_15_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram879_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram880_run box17503_15_gram880_left_eq box17503_15_gram880_right_eq box17503_15_gram881_checked box17503_15_gram892_checked

private def box17503_15_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram879_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_15_gram899_run0 : Option (Grid 11) := box17503_15_gram899_run0Rows.map Grid.ofRows
private theorem box17503_15_gram899_run0_eq : (box17503_15_gram879_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_15_gram899_run0 := by decide +kernel

private theorem box17503_15_gram899_run : box17503_15_gram879_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_15_gram899_run0 :=
  box17503_15_gram899_run0_eq

private def box17503_15_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram899_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram899_left : Option (Grid 11) := box17503_15_gram899_leftRows.map Grid.ofRows
private theorem box17503_15_gram899_left_eq : splitChild? row17503Orientation.signs box17503_15_gram899_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram899_left := by decide +kernel

private def box17503_15_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram899_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram899_right : Option (Grid 11) := box17503_15_gram899_rightRows.map Grid.ofRows
private theorem box17503_15_gram899_right_eq : splitChild? row17503Orientation.signs box17503_15_gram899_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram899_right := by decide +kernel

private def box17503_15_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram899_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1))).map Grid.toRows)
private def box17503_15_gram900_run0 : Option (Grid 11) := box17503_15_gram900_run0Rows.map Grid.ofRows
private theorem box17503_15_gram900_run0_eq : (box17503_15_gram899_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1)) = box17503_15_gram900_run0 := by decide +kernel

private theorem box17503_15_gram900_run : box17503_15_gram899_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1) = box17503_15_gram900_run0 :=
  box17503_15_gram900_run0_eq

private def box17503_15_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram900_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram900_left : Option (Grid 11) := box17503_15_gram900_leftRows.map Grid.ofRows
private theorem box17503_15_gram900_left_eq : splitChild? row17503Orientation.signs box17503_15_gram900_run0 0 0 1 8 (81750876334516) false = box17503_15_gram900_left := by decide +kernel

private def box17503_15_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram900_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram900_right : Option (Grid 11) := box17503_15_gram900_rightRows.map Grid.ofRows
private theorem box17503_15_gram900_right_eq : splitChild? row17503Orientation.signs box17503_15_gram900_run0 0 0 1 8 (81750876334516) true = box17503_15_gram900_right := by decide +kernel

private def box17503_15_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram900_left.bind (run row17503Orientation.signs 7 0x408184a0a081a041904140818031))).map Grid.toRows)
private def box17503_15_gram901_run0 : Option (Grid 11) := box17503_15_gram901_run0Rows.map Grid.ofRows
private theorem box17503_15_gram901_run0_eq : (box17503_15_gram900_left.bind (run row17503Orientation.signs 7 0x408184a0a081a041904140818031)) = box17503_15_gram901_run0 := by decide +kernel

private theorem box17503_15_gram901_run : box17503_15_gram900_left.bind (run row17503Orientation.signs 7 0x408184a0a081a041904140818031) = box17503_15_gram901_run0 :=
  box17503_15_gram901_run0_eq

private def box17503_15_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram901_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram901_left : Option (Grid 11) := box17503_15_gram901_leftRows.map Grid.ofRows
private theorem box17503_15_gram901_left_eq : splitChild? row17503Orientation.signs box17503_15_gram901_run0 0 0 1 10 (139702372770378) false = box17503_15_gram901_left := by decide +kernel

private def box17503_15_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram901_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram901_right : Option (Grid 11) := box17503_15_gram901_rightRows.map Grid.ofRows
private theorem box17503_15_gram901_right_eq : splitChild? row17503Orientation.signs box17503_15_gram901_run0 0 0 1 10 (139702372770378) true = box17503_15_gram901_right := by decide +kernel

private def box17503_15_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram901_left.bind (run row17503Orientation.signs 8 0x809490a292a0a980a285908482a0a2858240408184a042a0a081))).map Grid.toRows)
private def box17503_15_gram902_run0 : Option (Grid 11) := box17503_15_gram902_run0Rows.map Grid.ofRows
private theorem box17503_15_gram902_run0_eq : (box17503_15_gram901_left.bind (run row17503Orientation.signs 8 0x809490a292a0a980a285908482a0a2858240408184a042a0a081)) = box17503_15_gram902_run0 := by decide +kernel

private def box17503_15_gram902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram902_run0.bind (run row17503Orientation.signs 5 0x809490a292a0a980a285))).map Grid.toRows)
private def box17503_15_gram902_run8 : Option (Grid 11) := box17503_15_gram902_run8Rows.map Grid.ofRows
private theorem box17503_15_gram902_run8_eq : (box17503_15_gram902_run0.bind (run row17503Orientation.signs 5 0x809490a292a0a980a285)) = box17503_15_gram902_run8 := by decide +kernel

private theorem box17503_15_gram902_run : box17503_15_gram901_left.bind (run row17503Orientation.signs 13 0x809490a292a0a980a285908482a0a2858240408184a042a0a081) = box17503_15_gram902_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x809490a292a0a980a285908482a0a2858240408184a042a0a081 box17503_15_gram902_run0_eq (box17503_15_gram902_run8_eq)

def box17503_15_gram902 : Tree 11 := .close 13 0x809490a292a0a980a285908482a0a2858240408184a042a0a081
private theorem box17503_15_gram902_checked : box17503_15_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram901_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram902_run (by decide +kernel)

private def box17503_15_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram901_right.bind (run row17503Orientation.signs 2 0x9081a041))).map Grid.toRows)
private def box17503_15_gram903_run0 : Option (Grid 11) := box17503_15_gram903_run0Rows.map Grid.ofRows
private theorem box17503_15_gram903_run0_eq : (box17503_15_gram901_right.bind (run row17503Orientation.signs 2 0x9081a041)) = box17503_15_gram903_run0 := by decide +kernel

private theorem box17503_15_gram903_run : box17503_15_gram901_right.bind (run row17503Orientation.signs 2 0x9081a041) = box17503_15_gram903_run0 :=
  box17503_15_gram903_run0_eq

private def box17503_15_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram903_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram903_left : Option (Grid 11) := box17503_15_gram903_leftRows.map Grid.ofRows
private theorem box17503_15_gram903_left_eq : splitChild? row17503Orientation.signs box17503_15_gram903_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram903_left := by decide +kernel

private def box17503_15_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram903_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram903_right : Option (Grid 11) := box17503_15_gram903_rightRows.map Grid.ofRows
private theorem box17503_15_gram903_right_eq : splitChild? row17503Orientation.signs box17503_15_gram903_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram903_right := by decide +kernel

private def box17503_15_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram903_left.bind (run row17503Orientation.signs 8 0xa940a920a28590a292a082a0a980a2859084408184a082a0a285))).map Grid.toRows)
private def box17503_15_gram904_run0 : Option (Grid 11) := box17503_15_gram904_run0Rows.map Grid.ofRows
private theorem box17503_15_gram904_run0_eq : (box17503_15_gram903_left.bind (run row17503Orientation.signs 8 0xa940a920a28590a292a082a0a980a2859084408184a082a0a285)) = box17503_15_gram904_run0 := by decide +kernel

private def box17503_15_gram904_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram904_run0.bind (run row17503Orientation.signs 5 0xa940a920a28590a292a0))).map Grid.toRows)
private def box17503_15_gram904_run8 : Option (Grid 11) := box17503_15_gram904_run8Rows.map Grid.ofRows
private theorem box17503_15_gram904_run8_eq : (box17503_15_gram904_run0.bind (run row17503Orientation.signs 5 0xa940a920a28590a292a0)) = box17503_15_gram904_run8 := by decide +kernel

private theorem box17503_15_gram904_run : box17503_15_gram903_left.bind (run row17503Orientation.signs 13 0xa940a920a28590a292a082a0a980a2859084408184a082a0a285) = box17503_15_gram904_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa940a920a28590a292a082a0a980a2859084408184a082a0a285 box17503_15_gram904_run0_eq (box17503_15_gram904_run8_eq)

def box17503_15_gram904 : Tree 11 := .close 13 0xa940a920a28590a292a082a0a980a2859084408184a082a0a285
private theorem box17503_15_gram904_checked : box17503_15_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram903_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram904_run (by decide +kernel)

private def box17503_15_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram903_right.bind (run row17503Orientation.signs 8 0xa920a285908492a1408184a082a021a0a980a2859184a081408184a082a0))).map Grid.toRows)
private def box17503_15_gram905_run0 : Option (Grid 11) := box17503_15_gram905_run0Rows.map Grid.ofRows
private theorem box17503_15_gram905_run0_eq : (box17503_15_gram903_right.bind (run row17503Orientation.signs 8 0xa920a285908492a1408184a082a021a0a980a2859184a081408184a082a0)) = box17503_15_gram905_run0 := by decide +kernel

private def box17503_15_gram905_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram905_run0.bind (run row17503Orientation.signs 7 0xa920a285908492a1408184a082a0))).map Grid.toRows)
private def box17503_15_gram905_run8 : Option (Grid 11) := box17503_15_gram905_run8Rows.map Grid.ofRows
private theorem box17503_15_gram905_run8_eq : (box17503_15_gram905_run0.bind (run row17503Orientation.signs 7 0xa920a285908492a1408184a082a0)) = box17503_15_gram905_run8 := by decide +kernel

private theorem box17503_15_gram905_run : box17503_15_gram903_right.bind (run row17503Orientation.signs 15 0xa920a285908492a1408184a082a021a0a980a2859184a081408184a082a0) = box17503_15_gram905_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa920a285908492a1408184a082a021a0a980a2859184a081408184a082a0 box17503_15_gram905_run0_eq (box17503_15_gram905_run8_eq)

def box17503_15_gram905 : Tree 11 := .close 15 0xa920a285908492a1408184a082a021a0a980a2859184a081408184a082a0
private theorem box17503_15_gram905_checked : box17503_15_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram903_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram905_run (by decide +kernel)

def box17503_15_gram903 : Tree 11 := .split 2 0x9081a041 8 10 (-139702372770378) box17503_15_gram904 box17503_15_gram905
private theorem box17503_15_gram903_checked : box17503_15_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram901_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram903_run box17503_15_gram903_left_eq box17503_15_gram903_right_eq box17503_15_gram904_checked box17503_15_gram905_checked

def box17503_15_gram901 : Tree 11 := .split 7 0x408184a0a081a041904140818031 1 10 (139702372770378) box17503_15_gram902 box17503_15_gram903
private theorem box17503_15_gram901_checked : box17503_15_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram900_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram901_run box17503_15_gram901_left_eq box17503_15_gram901_right_eq box17503_15_gram902_checked box17503_15_gram903_checked

private def box17503_15_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram900_right.bind (run row17503Orientation.signs 5 0x4081a04184a140818031))).map Grid.toRows)
private def box17503_15_gram906_run0 : Option (Grid 11) := box17503_15_gram906_run0Rows.map Grid.ofRows
private theorem box17503_15_gram906_run0_eq : (box17503_15_gram900_right.bind (run row17503Orientation.signs 5 0x4081a04184a140818031)) = box17503_15_gram906_run0 := by decide +kernel

private theorem box17503_15_gram906_run : box17503_15_gram900_right.bind (run row17503Orientation.signs 5 0x4081a04184a140818031) = box17503_15_gram906_run0 :=
  box17503_15_gram906_run0_eq

private def box17503_15_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram906_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram906_left : Option (Grid 11) := box17503_15_gram906_leftRows.map Grid.ofRows
private theorem box17503_15_gram906_left_eq : splitChild? row17503Orientation.signs box17503_15_gram906_run0 0 0 1 10 (139702372770378) false = box17503_15_gram906_left := by decide +kernel

private def box17503_15_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram906_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram906_right : Option (Grid 11) := box17503_15_gram906_rightRows.map Grid.ofRows
private theorem box17503_15_gram906_right_eq : splitChild? row17503Orientation.signs box17503_15_gram906_run0 0 0 1 10 (139702372770378) true = box17503_15_gram906_right := by decide +kernel

private def box17503_15_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram906_left.bind (run row17503Orientation.signs 6 0x908190419184408184a0a081))).map Grid.toRows)
private def box17503_15_gram907_run0 : Option (Grid 11) := box17503_15_gram907_run0Rows.map Grid.ofRows
private theorem box17503_15_gram907_run0_eq : (box17503_15_gram906_left.bind (run row17503Orientation.signs 6 0x908190419184408184a0a081)) = box17503_15_gram907_run0 := by decide +kernel

private theorem box17503_15_gram907_run : box17503_15_gram906_left.bind (run row17503Orientation.signs 6 0x908190419184408184a0a081) = box17503_15_gram907_run0 :=
  box17503_15_gram907_run0_eq

private def box17503_15_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram907_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram907_left : Option (Grid 11) := box17503_15_gram907_leftRows.map Grid.ofRows
private theorem box17503_15_gram907_left_eq : splitChild? row17503Orientation.signs box17503_15_gram907_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram907_left := by decide +kernel

private def box17503_15_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram907_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram907_right : Option (Grid 11) := box17503_15_gram907_rightRows.map Grid.ofRows
private theorem box17503_15_gram907_right_eq : splitChild? row17503Orientation.signs box17503_15_gram907_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram907_right := by decide +kernel

private def box17503_15_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram907_left.bind (run row17503Orientation.signs 8 0x2176619491a272a1649064802180a940a285608490a28692905292a182a0a9802180a28582a0a28582546052428184a042a09580218050a882a5a285a081))).map Grid.toRows)
private def box17503_15_gram908_run0 : Option (Grid 11) := box17503_15_gram908_run0Rows.map Grid.ofRows
private theorem box17503_15_gram908_run0_eq : (box17503_15_gram907_left.bind (run row17503Orientation.signs 8 0x2176619491a272a1649064802180a940a285608490a28692905292a182a0a9802180a28582a0a28582546052428184a042a09580218050a882a5a285a081)) = box17503_15_gram908_run0 := by decide +kernel

private def box17503_15_gram908_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram908_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1649064802180a940a285608490a28692905292a182a0a9802180a28582a0a285825460524281))).map Grid.toRows)
private def box17503_15_gram908_run8 : Option (Grid 11) := box17503_15_gram908_run8Rows.map Grid.ofRows
private theorem box17503_15_gram908_run8_eq : (box17503_15_gram908_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1649064802180a940a285608490a28692905292a182a0a9802180a28582a0a285825460524281)) = box17503_15_gram908_run8 := by decide +kernel

private def box17503_15_gram908_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram908_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a1649064802180a940a285608490a28692905292a182a0))).map Grid.toRows)
private def box17503_15_gram908_run16 : Option (Grid 11) := box17503_15_gram908_run16Rows.map Grid.ofRows
private theorem box17503_15_gram908_run16_eq : (box17503_15_gram908_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a1649064802180a940a285608490a28692905292a182a0)) = box17503_15_gram908_run16 := by decide +kernel

private def box17503_15_gram908_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram908_run16.bind (run row17503Orientation.signs 7 0x2176619491a272a1649064802180))).map Grid.toRows)
private def box17503_15_gram908_run24 : Option (Grid 11) := box17503_15_gram908_run24Rows.map Grid.ofRows
private theorem box17503_15_gram908_run24_eq : (box17503_15_gram908_run16.bind (run row17503Orientation.signs 7 0x2176619491a272a1649064802180)) = box17503_15_gram908_run24 := by decide +kernel

private theorem box17503_15_gram908_run : box17503_15_gram907_left.bind (run row17503Orientation.signs 31 0x2176619491a272a1649064802180a940a285608490a28692905292a182a0a9802180a28582a0a28582546052428184a042a09580218050a882a5a285a081) = box17503_15_gram908_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x2176619491a272a1649064802180a940a285608490a28692905292a182a0a9802180a28582a0a28582546052428184a042a09580218050a882a5a285a081 box17503_15_gram908_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x2176619491a272a1649064802180a940a285608490a28692905292a182a0a9802180a28582a0a285825460524281 box17503_15_gram908_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x2176619491a272a1649064802180a940a285608490a28692905292a182a0 box17503_15_gram908_run16_eq (box17503_15_gram908_run24_eq)))

def box17503_15_gram908 : Tree 11 := .close 31 0x2176619491a272a1649064802180a940a285608490a28692905292a182a0a9802180a28582a0a28582546052428184a042a09580218050a882a5a285a081
private theorem box17503_15_gram908_checked : box17503_15_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram907_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram908_run (by decide +kernel)

private def box17503_15_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram907_right.bind (run row17503Orientation.signs 1 0x84a0))).map Grid.toRows)
private def box17503_15_gram909_run0 : Option (Grid 11) := box17503_15_gram909_run0Rows.map Grid.ofRows
private theorem box17503_15_gram909_run0_eq : (box17503_15_gram907_right.bind (run row17503Orientation.signs 1 0x84a0)) = box17503_15_gram909_run0 := by decide +kernel

private theorem box17503_15_gram909_run : box17503_15_gram907_right.bind (run row17503Orientation.signs 1 0x84a0) = box17503_15_gram909_run0 :=
  box17503_15_gram909_run0_eq

private def box17503_15_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram909_run0 0 0 1 8 (93685346199692) false).map Grid.toRows)
private def box17503_15_gram909_left : Option (Grid 11) := box17503_15_gram909_leftRows.map Grid.ofRows
private theorem box17503_15_gram909_left_eq : splitChild? row17503Orientation.signs box17503_15_gram909_run0 0 0 1 8 (93685346199692) false = box17503_15_gram909_left := by decide +kernel

private def box17503_15_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram909_run0 0 0 1 8 (93685346199692) true).map Grid.toRows)
private def box17503_15_gram909_right : Option (Grid 11) := box17503_15_gram909_rightRows.map Grid.ofRows
private theorem box17503_15_gram909_right_eq : splitChild? row17503Orientation.signs box17503_15_gram909_run0 0 0 1 8 (93685346199692) true = box17503_15_gram909_right := by decide +kernel

private def box17503_15_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram909_left.bind (run row17503Orientation.signs 8 0x81202198918492a182a1a281a25184a082a0a980218051a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_15_gram910_run0 : Option (Grid 11) := box17503_15_gram910_run0Rows.map Grid.ofRows
private theorem box17503_15_gram910_run0_eq : (box17503_15_gram909_left.bind (run row17503Orientation.signs 8 0x81202198918492a182a1a281a25184a082a0a980218051a89184908484a1a08140818031)) = box17503_15_gram910_run0 := by decide +kernel

private def box17503_15_gram910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram910_run0.bind (run row17503Orientation.signs 8 0x81202198918492a182a1a281a25184a082a0a980))).map Grid.toRows)
private def box17503_15_gram910_run8 : Option (Grid 11) := box17503_15_gram910_run8Rows.map Grid.ofRows
private theorem box17503_15_gram910_run8_eq : (box17503_15_gram910_run0.bind (run row17503Orientation.signs 8 0x81202198918492a182a1a281a25184a082a0a980)) = box17503_15_gram910_run8 := by decide +kernel

private def box17503_15_gram910_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram910_run8.bind (run row17503Orientation.signs 2 0x81202198))).map Grid.toRows)
private def box17503_15_gram910_run16 : Option (Grid 11) := box17503_15_gram910_run16Rows.map Grid.ofRows
private theorem box17503_15_gram910_run16_eq : (box17503_15_gram910_run8.bind (run row17503Orientation.signs 2 0x81202198)) = box17503_15_gram910_run16 := by decide +kernel

private theorem box17503_15_gram910_run : box17503_15_gram909_left.bind (run row17503Orientation.signs 18 0x81202198918492a182a1a281a25184a082a0a980218051a89184908484a1a08140818031) = box17503_15_gram910_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x81202198918492a182a1a281a25184a082a0a980218051a89184908484a1a08140818031 box17503_15_gram910_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x81202198918492a182a1a281a25184a082a0a980 box17503_15_gram910_run8_eq (box17503_15_gram910_run16_eq))

def box17503_15_gram910 : Tree 11 := .close 18 0x81202198918492a182a1a281a25184a082a0a980218051a89184908484a1a08140818031
private theorem box17503_15_gram910_checked : box17503_15_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram909_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram910_run (by decide +kernel)

private def box17503_15_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram909_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28584a082a0a98095802180215051a850a8a08140818031))).map Grid.toRows)
private def box17503_15_gram911_run0 : Option (Grid 11) := box17503_15_gram911_run0Rows.map Grid.ofRows
private theorem box17503_15_gram911_run0_eq : (box17503_15_gram909_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28584a082a0a98095802180215051a850a8a08140818031)) = box17503_15_gram911_run0 := by decide +kernel

private def box17503_15_gram911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram911_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28584a082a0a980))).map Grid.toRows)
private def box17503_15_gram911_run8 : Option (Grid 11) := box17503_15_gram911_run8Rows.map Grid.ofRows
private theorem box17503_15_gram911_run8_eq : (box17503_15_gram911_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28584a082a0a980)) = box17503_15_gram911_run8 := by decide +kernel

private theorem box17503_15_gram911_run : box17503_15_gram909_right.bind (run row17503Orientation.signs 16 0x809490a2905292a1a28584a082a0a98095802180215051a850a8a08140818031) = box17503_15_gram911_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a28584a082a0a98095802180215051a850a8a08140818031 box17503_15_gram911_run0_eq (box17503_15_gram911_run8_eq)

def box17503_15_gram911 : Tree 11 := .close 16 0x809490a2905292a1a28584a082a0a98095802180215051a850a8a08140818031
private theorem box17503_15_gram911_checked : box17503_15_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram909_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram911_run (by decide +kernel)

def box17503_15_gram909 : Tree 11 := .split 1 0x84a0 1 8 (93685346199692) box17503_15_gram910 box17503_15_gram911
private theorem box17503_15_gram909_checked : box17503_15_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram907_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram909_run box17503_15_gram909_left_eq box17503_15_gram909_right_eq box17503_15_gram910_checked box17503_15_gram911_checked

def box17503_15_gram907 : Tree 11 := .split 6 0x908190419184408184a0a081 8 10 (-139702372770378) box17503_15_gram908 box17503_15_gram909
private theorem box17503_15_gram907_checked : box17503_15_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram906_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram907_run box17503_15_gram907_left_eq box17503_15_gram907_right_eq box17503_15_gram908_checked box17503_15_gram909_checked

private def box17503_15_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram906_right.bind (run row17503Orientation.signs 3 0x9081904191a4))).map Grid.toRows)
private def box17503_15_gram912_run0 : Option (Grid 11) := box17503_15_gram912_run0Rows.map Grid.ofRows
private theorem box17503_15_gram912_run0_eq : (box17503_15_gram906_right.bind (run row17503Orientation.signs 3 0x9081904191a4)) = box17503_15_gram912_run0 := by decide +kernel

private theorem box17503_15_gram912_run : box17503_15_gram906_right.bind (run row17503Orientation.signs 3 0x9081904191a4) = box17503_15_gram912_run0 :=
  box17503_15_gram912_run0_eq

private def box17503_15_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram912_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram912_left : Option (Grid 11) := box17503_15_gram912_leftRows.map Grid.ofRows
private theorem box17503_15_gram912_left_eq : splitChild? row17503Orientation.signs box17503_15_gram912_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram912_left := by decide +kernel

private def box17503_15_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram912_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram912_right : Option (Grid 11) := box17503_15_gram912_rightRows.map Grid.ofRows
private theorem box17503_15_gram912_right_eq : splitChild? row17503Orientation.signs box17503_15_gram912_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram912_right := by decide +kernel

private def box17503_15_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram912_left.bind (run row17503Orientation.signs 8 0xa14221808240842042966480869292a182a02180a28582a0a285825442806052428142a0a980218091a850a882a5a28584a1a081))).map Grid.toRows)
private def box17503_15_gram913_run0 : Option (Grid 11) := box17503_15_gram913_run0Rows.map Grid.ofRows
private theorem box17503_15_gram913_run0_eq : (box17503_15_gram912_left.bind (run row17503Orientation.signs 8 0xa14221808240842042966480869292a182a02180a28582a0a285825442806052428142a0a980218091a850a882a5a28584a1a081)) = box17503_15_gram913_run0 := by decide +kernel

private def box17503_15_gram913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram913_run0.bind (run row17503Orientation.signs 8 0xa14221808240842042966480869292a182a02180a28582a0a285825442806052428142a0))).map Grid.toRows)
private def box17503_15_gram913_run8 : Option (Grid 11) := box17503_15_gram913_run8Rows.map Grid.ofRows
private theorem box17503_15_gram913_run8_eq : (box17503_15_gram913_run0.bind (run row17503Orientation.signs 8 0xa14221808240842042966480869292a182a02180a28582a0a285825442806052428142a0)) = box17503_15_gram913_run8 := by decide +kernel

private def box17503_15_gram913_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram913_run8.bind (run row17503Orientation.signs 8 0xa14221808240842042966480869292a182a02180))).map Grid.toRows)
private def box17503_15_gram913_run16 : Option (Grid 11) := box17503_15_gram913_run16Rows.map Grid.ofRows
private theorem box17503_15_gram913_run16_eq : (box17503_15_gram913_run8.bind (run row17503Orientation.signs 8 0xa14221808240842042966480869292a182a02180)) = box17503_15_gram913_run16 := by decide +kernel

private def box17503_15_gram913_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram913_run16.bind (run row17503Orientation.signs 2 0xa1422180))).map Grid.toRows)
private def box17503_15_gram913_run24 : Option (Grid 11) := box17503_15_gram913_run24Rows.map Grid.ofRows
private theorem box17503_15_gram913_run24_eq : (box17503_15_gram913_run16.bind (run row17503Orientation.signs 2 0xa1422180)) = box17503_15_gram913_run24 := by decide +kernel

private theorem box17503_15_gram913_run : box17503_15_gram912_left.bind (run row17503Orientation.signs 26 0xa14221808240842042966480869292a182a02180a28582a0a285825442806052428142a0a980218091a850a882a5a28584a1a081) = box17503_15_gram913_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa14221808240842042966480869292a182a02180a28582a0a285825442806052428142a0a980218091a850a882a5a28584a1a081 box17503_15_gram913_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa14221808240842042966480869292a182a02180a28582a0a285825442806052428142a0 box17503_15_gram913_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa14221808240842042966480869292a182a02180 box17503_15_gram913_run16_eq (box17503_15_gram913_run24_eq)))

def box17503_15_gram913 : Tree 11 := .close 26 0xa14221808240842042966480869292a182a02180a28582a0a285825442806052428142a0a980218091a850a882a5a28584a1a081
private theorem box17503_15_gram913_checked : box17503_15_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram912_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram913_run (by decide +kernel)

private def box17503_15_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram912_right.bind (run row17503Orientation.signs 4 0x84a0408184a1a081))).map Grid.toRows)
private def box17503_15_gram914_run0 : Option (Grid 11) := box17503_15_gram914_run0Rows.map Grid.ofRows
private theorem box17503_15_gram914_run0_eq : (box17503_15_gram912_right.bind (run row17503Orientation.signs 4 0x84a0408184a1a081)) = box17503_15_gram914_run0 := by decide +kernel

private theorem box17503_15_gram914_run : box17503_15_gram912_right.bind (run row17503Orientation.signs 4 0x84a0408184a1a081) = box17503_15_gram914_run0 :=
  box17503_15_gram914_run0_eq

private def box17503_15_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram914_run0 0 0 1 8 (93685346199692) false).map Grid.toRows)
private def box17503_15_gram914_left : Option (Grid 11) := box17503_15_gram914_leftRows.map Grid.ofRows
private theorem box17503_15_gram914_left_eq : splitChild? row17503Orientation.signs box17503_15_gram914_run0 0 0 1 8 (93685346199692) false = box17503_15_gram914_left := by decide +kernel

private def box17503_15_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram914_run0 0 0 1 8 (93685346199692) true).map Grid.toRows)
private def box17503_15_gram914_right : Option (Grid 11) := box17503_15_gram914_rightRows.map Grid.ofRows
private theorem box17503_15_gram914_right_eq : splitChild? row17503Orientation.signs box17503_15_gram914_run0 0 0 1 8 (93685346199692) true = box17503_15_gram914_right := by decide +kernel

private def box17503_15_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram914_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a98095802180a920821021a9a2859184908492a14081a25184a082a0a980218051a850a8a081908140818031))).map Grid.toRows)
private def box17503_15_gram915_run0 : Option (Grid 11) := box17503_15_gram915_run0Rows.map Grid.ofRows
private theorem box17503_15_gram915_run0_eq : (box17503_15_gram914_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a98095802180a920821021a9a2859184908492a14081a25184a082a0a980218051a850a8a081908140818031)) = box17503_15_gram915_run0 := by decide +kernel

private def box17503_15_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram915_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a98095802180a920821021a9a2859184908492a14081a25184a082a0))).map Grid.toRows)
private def box17503_15_gram915_run8 : Option (Grid 11) := box17503_15_gram915_run8Rows.map Grid.ofRows
private theorem box17503_15_gram915_run8_eq : (box17503_15_gram915_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a98095802180a920821021a9a2859184908492a14081a25184a082a0)) = box17503_15_gram915_run8 := by decide +kernel

private def box17503_15_gram915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram915_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a98095802180a920821021a9))).map Grid.toRows)
private def box17503_15_gram915_run16 : Option (Grid 11) := box17503_15_gram915_run16Rows.map Grid.ofRows
private theorem box17503_15_gram915_run16_eq : (box17503_15_gram915_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a98095802180a920821021a9)) = box17503_15_gram915_run16 := by decide +kernel

private def box17503_15_gram915_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram915_run16.bind (run row17503Orientation.signs 2 0xa0929052))).map Grid.toRows)
private def box17503_15_gram915_run24 : Option (Grid 11) := box17503_15_gram915_run24Rows.map Grid.ofRows
private theorem box17503_15_gram915_run24_eq : (box17503_15_gram915_run16.bind (run row17503Orientation.signs 2 0xa0929052)) = box17503_15_gram915_run24 := by decide +kernel

private theorem box17503_15_gram915_run : box17503_15_gram914_left.bind (run row17503Orientation.signs 26 0xa092905292a19081a98095802180a920821021a9a2859184908492a14081a25184a082a0a980218051a850a8a081908140818031) = box17503_15_gram915_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa092905292a19081a98095802180a920821021a9a2859184908492a14081a25184a082a0a980218051a850a8a081908140818031 box17503_15_gram915_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa092905292a19081a98095802180a920821021a9a2859184908492a14081a25184a082a0 box17503_15_gram915_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa092905292a19081a98095802180a920821021a9 box17503_15_gram915_run16_eq (box17503_15_gram915_run24_eq)))

def box17503_15_gram915 : Tree 11 := .close 26 0xa092905292a19081a98095802180a920821021a9a2859184908492a14081a25184a082a0a980218051a850a8a081908140818031
private theorem box17503_15_gram915_checked : box17503_15_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram914_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram915_run (by decide +kernel)

private def box17503_15_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram914_right.bind (run row17503Orientation.signs 8 0xa940a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031))).map Grid.toRows)
private def box17503_15_gram916_run0 : Option (Grid 11) := box17503_15_gram916_run0Rows.map Grid.ofRows
private theorem box17503_15_gram916_run0_eq : (box17503_15_gram914_right.bind (run row17503Orientation.signs 8 0xa940a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031)) = box17503_15_gram916_run0 := by decide +kernel

private def box17503_15_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram916_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590a2905292a182a02180a28582a0))).map Grid.toRows)
private def box17503_15_gram916_run8 : Option (Grid 11) := box17503_15_gram916_run8Rows.map Grid.ofRows
private theorem box17503_15_gram916_run8_eq : (box17503_15_gram916_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590a2905292a182a02180a28582a0)) = box17503_15_gram916_run8 := by decide +kernel

private def box17503_15_gram916_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram916_run8.bind (run row17503Orientation.signs 2 0xa940a920))).map Grid.toRows)
private def box17503_15_gram916_run16 : Option (Grid 11) := box17503_15_gram916_run16Rows.map Grid.ofRows
private theorem box17503_15_gram916_run16_eq : (box17503_15_gram916_run8.bind (run row17503Orientation.signs 2 0xa940a920)) = box17503_15_gram916_run16 := by decide +kernel

private theorem box17503_15_gram916_run : box17503_15_gram914_right.bind (run row17503Orientation.signs 18 0xa940a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031) = box17503_15_gram916_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa940a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031 box17503_15_gram916_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa940a920a28590a2905292a182a02180a28582a0 box17503_15_gram916_run8_eq (box17503_15_gram916_run16_eq))

def box17503_15_gram916 : Tree 11 := .close 18 0xa940a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031
private theorem box17503_15_gram916_checked : box17503_15_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram914_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram916_run (by decide +kernel)

def box17503_15_gram914 : Tree 11 := .split 4 0x84a0408184a1a081 1 8 (93685346199692) box17503_15_gram915 box17503_15_gram916
private theorem box17503_15_gram914_checked : box17503_15_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram912_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram914_run box17503_15_gram914_left_eq box17503_15_gram914_right_eq box17503_15_gram915_checked box17503_15_gram916_checked

def box17503_15_gram912 : Tree 11 := .split 3 0x9081904191a4 8 10 (-139702372770378) box17503_15_gram913 box17503_15_gram914
private theorem box17503_15_gram912_checked : box17503_15_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram906_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram912_run box17503_15_gram912_left_eq box17503_15_gram912_right_eq box17503_15_gram913_checked box17503_15_gram914_checked

def box17503_15_gram906 : Tree 11 := .split 5 0x4081a04184a140818031 1 10 (139702372770378) box17503_15_gram907 box17503_15_gram912
private theorem box17503_15_gram906_checked : box17503_15_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram900_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram906_run box17503_15_gram906_left_eq box17503_15_gram906_right_eq box17503_15_gram907_checked box17503_15_gram912_checked

def box17503_15_gram900 : Tree 11 := .split 3 0x82a5a28584a1 1 8 (81750876334516) box17503_15_gram901 box17503_15_gram906
private theorem box17503_15_gram900_checked : box17503_15_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram899_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram900_run box17503_15_gram900_left_eq box17503_15_gram900_right_eq box17503_15_gram901_checked box17503_15_gram906_checked

private def box17503_15_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram899_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_15_gram917_run0 : Option (Grid 11) := box17503_15_gram917_run0Rows.map Grid.ofRows
private theorem box17503_15_gram917_run0_eq : (box17503_15_gram899_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_15_gram917_run0 := by decide +kernel

private theorem box17503_15_gram917_run : box17503_15_gram899_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_15_gram917_run0 :=
  box17503_15_gram917_run0_eq

private def box17503_15_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram917_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram917_left : Option (Grid 11) := box17503_15_gram917_leftRows.map Grid.ofRows
private theorem box17503_15_gram917_left_eq : splitChild? row17503Orientation.signs box17503_15_gram917_run0 0 0 1 8 (81750876334516) false = box17503_15_gram917_left := by decide +kernel

private def box17503_15_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram917_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram917_right : Option (Grid 11) := box17503_15_gram917_rightRows.map Grid.ofRows
private theorem box17503_15_gram917_right_eq : splitChild? row17503Orientation.signs box17503_15_gram917_run0 0 0 1 8 (81750876334516) true = box17503_15_gram917_right := by decide +kernel

private def box17503_15_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram917_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a19081408182a021a0a9809580a285918450a2908184a082a0a285918482404210408184a042a04081904184a050a8a08140818031))).map Grid.toRows)
private def box17503_15_gram918_run0 : Option (Grid 11) := box17503_15_gram918_run0Rows.map Grid.ofRows
private theorem box17503_15_gram918_run0_eq : (box17503_15_gram917_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a19081408182a021a0a9809580a285918450a2908184a082a0a285918482404210408184a042a04081904184a050a8a08140818031)) = box17503_15_gram918_run0 := by decide +kernel

private def box17503_15_gram918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram918_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a19081408182a021a0a9809580a285918450a2908184a082a0a285918482404210408184a0))).map Grid.toRows)
private def box17503_15_gram918_run8 : Option (Grid 11) := box17503_15_gram918_run8Rows.map Grid.ofRows
private theorem box17503_15_gram918_run8_eq : (box17503_15_gram918_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a19081408182a021a0a9809580a285918450a2908184a082a0a285918482404210408184a0)) = box17503_15_gram918_run8 := by decide +kernel

private def box17503_15_gram918_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram918_run8.bind (run row17503Orientation.signs 8 0xa940a920a285905292a19081408182a021a0a9809580a285918450a29081))).map Grid.toRows)
private def box17503_15_gram918_run16 : Option (Grid 11) := box17503_15_gram918_run16Rows.map Grid.ofRows
private theorem box17503_15_gram918_run16_eq : (box17503_15_gram918_run8.bind (run row17503Orientation.signs 8 0xa940a920a285905292a19081408182a021a0a9809580a285918450a29081)) = box17503_15_gram918_run16 := by decide +kernel

private def box17503_15_gram918_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram918_run16.bind (run row17503Orientation.signs 7 0xa940a920a285905292a190814081))).map Grid.toRows)
private def box17503_15_gram918_run24 : Option (Grid 11) := box17503_15_gram918_run24Rows.map Grid.ofRows
private theorem box17503_15_gram918_run24_eq : (box17503_15_gram918_run16.bind (run row17503Orientation.signs 7 0xa940a920a285905292a190814081)) = box17503_15_gram918_run24 := by decide +kernel

private theorem box17503_15_gram918_run : box17503_15_gram917_left.bind (run row17503Orientation.signs 31 0xa940a920a285905292a19081408182a021a0a9809580a285918450a2908184a082a0a285918482404210408184a042a04081904184a050a8a08140818031) = box17503_15_gram918_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa940a920a285905292a19081408182a021a0a9809580a285918450a2908184a082a0a285918482404210408184a042a04081904184a050a8a08140818031 box17503_15_gram918_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa940a920a285905292a19081408182a021a0a9809580a285918450a2908184a082a0a285918482404210408184a0 box17503_15_gram918_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa940a920a285905292a19081408182a021a0a9809580a285918450a29081 box17503_15_gram918_run16_eq (box17503_15_gram918_run24_eq)))

def box17503_15_gram918 : Tree 11 := .close 31 0xa940a920a285905292a19081408182a021a0a9809580a285918450a2908184a082a0a285918482404210408184a042a04081904184a050a8a08140818031
private theorem box17503_15_gram918_checked : box17503_15_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram917_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram918_run (by decide +kernel)

private def box17503_15_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram917_right.bind (run row17503Orientation.signs 5 0xa081a041904140818031))).map Grid.toRows)
private def box17503_15_gram919_run0 : Option (Grid 11) := box17503_15_gram919_run0Rows.map Grid.ofRows
private theorem box17503_15_gram919_run0_eq : (box17503_15_gram917_right.bind (run row17503Orientation.signs 5 0xa081a041904140818031)) = box17503_15_gram919_run0 := by decide +kernel

private theorem box17503_15_gram919_run : box17503_15_gram917_right.bind (run row17503Orientation.signs 5 0xa081a041904140818031) = box17503_15_gram919_run0 :=
  box17503_15_gram919_run0_eq

private def box17503_15_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram919_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram919_left : Option (Grid 11) := box17503_15_gram919_leftRows.map Grid.ofRows
private theorem box17503_15_gram919_left_eq : splitChild? row17503Orientation.signs box17503_15_gram919_run0 0 0 1 10 (139702372770378) false = box17503_15_gram919_left := by decide +kernel

private def box17503_15_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram919_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram919_right : Option (Grid 11) := box17503_15_gram919_rightRows.map Grid.ofRows
private theorem box17503_15_gram919_right_eq : splitChild? row17503Orientation.signs box17503_15_gram919_run0 0 0 1 10 (139702372770378) true = box17503_15_gram919_right := by decide +kernel

private def box17503_15_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram919_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_15_gram920_run0 : Option (Grid 11) := box17503_15_gram920_run0Rows.map Grid.ofRows
private theorem box17503_15_gram920_run0_eq : (box17503_15_gram919_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_15_gram920_run0 := by decide +kernel

private theorem box17503_15_gram920_run : box17503_15_gram919_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_15_gram920_run0 :=
  box17503_15_gram920_run0_eq

private def box17503_15_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram920_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram920_left : Option (Grid 11) := box17503_15_gram920_leftRows.map Grid.ofRows
private theorem box17503_15_gram920_left_eq : splitChild? row17503Orientation.signs box17503_15_gram920_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram920_left := by decide +kernel

private def box17503_15_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram920_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram920_right : Option (Grid 11) := box17503_15_gram920_rightRows.map Grid.ofRows
private theorem box17503_15_gram920_right_eq : splitChild? row17503Orientation.signs box17503_15_gram920_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram920_right := by decide +kernel

private def box17503_15_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram920_left.bind (run row17503Orientation.signs 6 0xa25184a051a882a5408184a0))).map Grid.toRows)
private def box17503_15_gram921_run0 : Option (Grid 11) := box17503_15_gram921_run0Rows.map Grid.ofRows
private theorem box17503_15_gram921_run0_eq : (box17503_15_gram920_left.bind (run row17503Orientation.signs 6 0xa25184a051a882a5408184a0)) = box17503_15_gram921_run0 := by decide +kernel

private theorem box17503_15_gram921_run : box17503_15_gram920_left.bind (run row17503Orientation.signs 6 0xa25184a051a882a5408184a0) = box17503_15_gram921_run0 :=
  box17503_15_gram921_run0_eq

private def box17503_15_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram921_run0 0 0 1 8 (93685346199692) false).map Grid.toRows)
private def box17503_15_gram921_left : Option (Grid 11) := box17503_15_gram921_leftRows.map Grid.ofRows
private theorem box17503_15_gram921_left_eq : splitChild? row17503Orientation.signs box17503_15_gram921_run0 0 0 1 8 (93685346199692) false = box17503_15_gram921_left := by decide +kernel

private def box17503_15_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram921_run0 0 0 1 8 (93685346199692) true).map Grid.toRows)
private def box17503_15_gram921_right : Option (Grid 11) := box17503_15_gram921_rightRows.map Grid.ofRows
private theorem box17503_15_gram921_right_eq : splitChild? row17503Orientation.signs box17503_15_gram921_run0 0 0 1 8 (93685346199692) true = box17503_15_gram921_right := by decide +kernel

private def box17503_15_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram921_left.bind (run row17503Orientation.signs 8 0xa981a921a280218021308210321021a9a2859184a98184a082a09184a08140818031))).map Grid.toRows)
private def box17503_15_gram922_run0 : Option (Grid 11) := box17503_15_gram922_run0Rows.map Grid.ofRows
private theorem box17503_15_gram922_run0_eq : (box17503_15_gram921_left.bind (run row17503Orientation.signs 8 0xa981a921a280218021308210321021a9a2859184a98184a082a09184a08140818031)) = box17503_15_gram922_run0 := by decide +kernel

private def box17503_15_gram922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram922_run0.bind (run row17503Orientation.signs 8 0xa981a921a280218021308210321021a9a285))).map Grid.toRows)
private def box17503_15_gram922_run8 : Option (Grid 11) := box17503_15_gram922_run8Rows.map Grid.ofRows
private theorem box17503_15_gram922_run8_eq : (box17503_15_gram922_run0.bind (run row17503Orientation.signs 8 0xa981a921a280218021308210321021a9a285)) = box17503_15_gram922_run8 := by decide +kernel

private def box17503_15_gram922_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram922_run8.bind (run row17503Orientation.signs 1 0xa981))).map Grid.toRows)
private def box17503_15_gram922_run16 : Option (Grid 11) := box17503_15_gram922_run16Rows.map Grid.ofRows
private theorem box17503_15_gram922_run16_eq : (box17503_15_gram922_run8.bind (run row17503Orientation.signs 1 0xa981)) = box17503_15_gram922_run16 := by decide +kernel

private theorem box17503_15_gram922_run : box17503_15_gram921_left.bind (run row17503Orientation.signs 17 0xa981a921a280218021308210321021a9a2859184a98184a082a09184a08140818031) = box17503_15_gram922_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa981a921a280218021308210321021a9a2859184a98184a082a09184a08140818031 box17503_15_gram922_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa981a921a280218021308210321021a9a285 box17503_15_gram922_run8_eq (box17503_15_gram922_run16_eq))

def box17503_15_gram922 : Tree 11 := .close 17 0xa981a921a280218021308210321021a9a2859184a98184a082a09184a08140818031
private theorem box17503_15_gram922_checked : box17503_15_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram921_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram922_run (by decide +kernel)

private def box17503_15_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram921_right.bind (run row17503Orientation.signs 8 0x905292a1a9819081958021802130321021a9a285918484a082a0a980215051a850a89084a08140818031))).map Grid.toRows)
private def box17503_15_gram923_run0 : Option (Grid 11) := box17503_15_gram923_run0Rows.map Grid.ofRows
private theorem box17503_15_gram923_run0_eq : (box17503_15_gram921_right.bind (run row17503Orientation.signs 8 0x905292a1a9819081958021802130321021a9a285918484a082a0a980215051a850a89084a08140818031)) = box17503_15_gram923_run0 := by decide +kernel

private def box17503_15_gram923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram923_run0.bind (run row17503Orientation.signs 8 0x905292a1a9819081958021802130321021a9a285918484a082a0))).map Grid.toRows)
private def box17503_15_gram923_run8 : Option (Grid 11) := box17503_15_gram923_run8Rows.map Grid.ofRows
private theorem box17503_15_gram923_run8_eq : (box17503_15_gram923_run0.bind (run row17503Orientation.signs 8 0x905292a1a9819081958021802130321021a9a285918484a082a0)) = box17503_15_gram923_run8 := by decide +kernel

private def box17503_15_gram923_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram923_run8.bind (run row17503Orientation.signs 5 0x905292a1a98190819580))).map Grid.toRows)
private def box17503_15_gram923_run16 : Option (Grid 11) := box17503_15_gram923_run16Rows.map Grid.ofRows
private theorem box17503_15_gram923_run16_eq : (box17503_15_gram923_run8.bind (run row17503Orientation.signs 5 0x905292a1a98190819580)) = box17503_15_gram923_run16 := by decide +kernel

private theorem box17503_15_gram923_run : box17503_15_gram921_right.bind (run row17503Orientation.signs 21 0x905292a1a9819081958021802130321021a9a285918484a082a0a980215051a850a89084a08140818031) = box17503_15_gram923_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905292a1a9819081958021802130321021a9a285918484a082a0a980215051a850a89084a08140818031 box17503_15_gram923_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a1a9819081958021802130321021a9a285918484a082a0 box17503_15_gram923_run8_eq (box17503_15_gram923_run16_eq))

def box17503_15_gram923 : Tree 11 := .close 21 0x905292a1a9819081958021802130321021a9a285918484a082a0a980215051a850a89084a08140818031
private theorem box17503_15_gram923_checked : box17503_15_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram921_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram923_run (by decide +kernel)

def box17503_15_gram921 : Tree 11 := .split 6 0xa25184a051a882a5408184a0 1 8 (93685346199692) box17503_15_gram922 box17503_15_gram923
private theorem box17503_15_gram921_checked : box17503_15_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram920_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram921_run box17503_15_gram921_left_eq box17503_15_gram921_right_eq box17503_15_gram922_checked box17503_15_gram923_checked

private def box17503_15_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram920_right.bind (run row17503Orientation.signs 8 0x431040988094905292a1a98121a0958021a9a28591849084a981438184a082a091844081a25184a051a850a8a081408184a0))).map Grid.toRows)
private def box17503_15_gram924_run0 : Option (Grid 11) := box17503_15_gram924_run0Rows.map Grid.ofRows
private theorem box17503_15_gram924_run0_eq : (box17503_15_gram920_right.bind (run row17503Orientation.signs 8 0x431040988094905292a1a98121a0958021a9a28591849084a981438184a082a091844081a25184a051a850a8a081408184a0)) = box17503_15_gram924_run0 := by decide +kernel

private def box17503_15_gram924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram924_run0.bind (run row17503Orientation.signs 8 0x431040988094905292a1a98121a0958021a9a28591849084a981438184a082a09184))).map Grid.toRows)
private def box17503_15_gram924_run8 : Option (Grid 11) := box17503_15_gram924_run8Rows.map Grid.ofRows
private theorem box17503_15_gram924_run8_eq : (box17503_15_gram924_run0.bind (run row17503Orientation.signs 8 0x431040988094905292a1a98121a0958021a9a28591849084a981438184a082a09184)) = box17503_15_gram924_run8 := by decide +kernel

private def box17503_15_gram924_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram924_run8.bind (run row17503Orientation.signs 8 0x431040988094905292a1a98121a0958021a9))).map Grid.toRows)
private def box17503_15_gram924_run16 : Option (Grid 11) := box17503_15_gram924_run16Rows.map Grid.ofRows
private theorem box17503_15_gram924_run16_eq : (box17503_15_gram924_run8.bind (run row17503Orientation.signs 8 0x431040988094905292a1a98121a0958021a9)) = box17503_15_gram924_run16 := by decide +kernel

private def box17503_15_gram924_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram924_run16.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_15_gram924_run24 : Option (Grid 11) := box17503_15_gram924_run24Rows.map Grid.ofRows
private theorem box17503_15_gram924_run24_eq : (box17503_15_gram924_run16.bind (run row17503Orientation.signs 1 0x4310)) = box17503_15_gram924_run24 := by decide +kernel

private theorem box17503_15_gram924_run : box17503_15_gram920_right.bind (run row17503Orientation.signs 25 0x431040988094905292a1a98121a0958021a9a28591849084a981438184a082a091844081a25184a051a850a8a081408184a0) = box17503_15_gram924_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x431040988094905292a1a98121a0958021a9a28591849084a981438184a082a091844081a25184a051a850a8a081408184a0 box17503_15_gram924_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x431040988094905292a1a98121a0958021a9a28591849084a981438184a082a09184 box17503_15_gram924_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x431040988094905292a1a98121a0958021a9 box17503_15_gram924_run16_eq (box17503_15_gram924_run24_eq)))

def box17503_15_gram924 : Tree 11 := .close 25 0x431040988094905292a1a98121a0958021a9a28591849084a981438184a082a091844081a25184a051a850a8a081408184a0
private theorem box17503_15_gram924_checked : box17503_15_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram920_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram924_run (by decide +kernel)

def box17503_15_gram920 : Tree 11 := .split 1 0xa081 8 10 (-115145091884018) box17503_15_gram921 box17503_15_gram924
private theorem box17503_15_gram920_checked : box17503_15_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram919_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram920_run box17503_15_gram920_left_eq box17503_15_gram920_right_eq box17503_15_gram921_checked box17503_15_gram924_checked

private def box17503_15_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram919_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram925_run0 : Option (Grid 11) := box17503_15_gram925_run0Rows.map Grid.ofRows
private theorem box17503_15_gram925_run0_eq : (box17503_15_gram919_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram925_run0 := by decide +kernel

private theorem box17503_15_gram925_run : box17503_15_gram919_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram925_run0 :=
  box17503_15_gram925_run0_eq

private def box17503_15_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram925_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram925_left : Option (Grid 11) := box17503_15_gram925_leftRows.map Grid.ofRows
private theorem box17503_15_gram925_left_eq : splitChild? row17503Orientation.signs box17503_15_gram925_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram925_left := by decide +kernel

private def box17503_15_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram925_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram925_right : Option (Grid 11) := box17503_15_gram925_rightRows.map Grid.ofRows
private theorem box17503_15_gram925_right_eq : splitChild? row17503Orientation.signs box17503_15_gram925_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram925_right := by decide +kernel

private def box17503_15_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram925_left.bind (run row17503Orientation.signs 5 0x54a1a25184a051a882a5))).map Grid.toRows)
private def box17503_15_gram926_run0 : Option (Grid 11) := box17503_15_gram926_run0Rows.map Grid.ofRows
private theorem box17503_15_gram926_run0_eq : (box17503_15_gram925_left.bind (run row17503Orientation.signs 5 0x54a1a25184a051a882a5)) = box17503_15_gram926_run0 := by decide +kernel

private theorem box17503_15_gram926_run : box17503_15_gram925_left.bind (run row17503Orientation.signs 5 0x54a1a25184a051a882a5) = box17503_15_gram926_run0 :=
  box17503_15_gram926_run0_eq

private def box17503_15_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram926_run0 0 0 1 8 (93685346199692) false).map Grid.toRows)
private def box17503_15_gram926_left : Option (Grid 11) := box17503_15_gram926_leftRows.map Grid.ofRows
private theorem box17503_15_gram926_left_eq : splitChild? row17503Orientation.signs box17503_15_gram926_run0 0 0 1 8 (93685346199692) false = box17503_15_gram926_left := by decide +kernel

private def box17503_15_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram926_run0 0 0 1 8 (93685346199692) true).map Grid.toRows)
private def box17503_15_gram926_right : Option (Grid 11) := box17503_15_gram926_rightRows.map Grid.ofRows
private theorem box17503_15_gram926_right_eq : splitChild? row17503Orientation.signs box17503_15_gram926_run0 0 0 1 8 (93685346199692) true = box17503_15_gram926_right := by decide +kernel

private def box17503_15_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram926_left.bind (run row17503Orientation.signs 8 0x862121808640824021308420321021a94296a285928586946194918482a0a980958064804280425061209084605254a14081a251425184a0215051a850a8a08140818031))).map Grid.toRows)
private def box17503_15_gram927_run0 : Option (Grid 11) := box17503_15_gram927_run0Rows.map Grid.ofRows
private theorem box17503_15_gram927_run0_eq : (box17503_15_gram926_left.bind (run row17503Orientation.signs 8 0x862121808640824021308420321021a94296a285928586946194918482a0a980958064804280425061209084605254a14081a251425184a0215051a850a8a08140818031)) = box17503_15_gram927_run0 := by decide +kernel

private def box17503_15_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram927_run0.bind (run row17503Orientation.signs 8 0x862121808640824021308420321021a94296a285928586946194918482a0a980958064804280425061209084605254a14081a251))).map Grid.toRows)
private def box17503_15_gram927_run8 : Option (Grid 11) := box17503_15_gram927_run8Rows.map Grid.ofRows
private theorem box17503_15_gram927_run8_eq : (box17503_15_gram927_run0.bind (run row17503Orientation.signs 8 0x862121808640824021308420321021a94296a285928586946194918482a0a980958064804280425061209084605254a14081a251)) = box17503_15_gram927_run8 := by decide +kernel

private def box17503_15_gram927_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram927_run8.bind (run row17503Orientation.signs 8 0x862121808640824021308420321021a94296a285928586946194918482a0a98095806480))).map Grid.toRows)
private def box17503_15_gram927_run16 : Option (Grid 11) := box17503_15_gram927_run16Rows.map Grid.ofRows
private theorem box17503_15_gram927_run16_eq : (box17503_15_gram927_run8.bind (run row17503Orientation.signs 8 0x862121808640824021308420321021a94296a285928586946194918482a0a98095806480)) = box17503_15_gram927_run16 := by decide +kernel

private def box17503_15_gram927_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram927_run16.bind (run row17503Orientation.signs 8 0x862121808640824021308420321021a94296a285))).map Grid.toRows)
private def box17503_15_gram927_run24 : Option (Grid 11) := box17503_15_gram927_run24Rows.map Grid.ofRows
private theorem box17503_15_gram927_run24_eq : (box17503_15_gram927_run16.bind (run row17503Orientation.signs 8 0x862121808640824021308420321021a94296a285)) = box17503_15_gram927_run24 := by decide +kernel

private def box17503_15_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram927_run24.bind (run row17503Orientation.signs 2 0x86212180))).map Grid.toRows)
private def box17503_15_gram927_run32 : Option (Grid 11) := box17503_15_gram927_run32Rows.map Grid.ofRows
private theorem box17503_15_gram927_run32_eq : (box17503_15_gram927_run24.bind (run row17503Orientation.signs 2 0x86212180)) = box17503_15_gram927_run32 := by decide +kernel

private theorem box17503_15_gram927_run : box17503_15_gram926_left.bind (run row17503Orientation.signs 34 0x862121808640824021308420321021a94296a285928586946194918482a0a980958064804280425061209084605254a14081a251425184a0215051a850a8a08140818031) = box17503_15_gram927_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x862121808640824021308420321021a94296a285928586946194918482a0a980958064804280425061209084605254a14081a251425184a0215051a850a8a08140818031 box17503_15_gram927_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x862121808640824021308420321021a94296a285928586946194918482a0a980958064804280425061209084605254a14081a251 box17503_15_gram927_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x862121808640824021308420321021a94296a285928586946194918482a0a98095806480 box17503_15_gram927_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x862121808640824021308420321021a94296a285 box17503_15_gram927_run24_eq (box17503_15_gram927_run32_eq))))

def box17503_15_gram927 : Tree 11 := .close 34 0x862121808640824021308420321021a94296a285928586946194918482a0a980958064804280425061209084605254a14081a251425184a0215051a850a8a08140818031
private theorem box17503_15_gram927_checked : box17503_15_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram926_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram927_run (by decide +kernel)

private def box17503_15_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram926_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a980a2859184908495434381408184a082a053a850a8a3819381a08140818031))).map Grid.toRows)
private def box17503_15_gram928_run0 : Option (Grid 11) := box17503_15_gram928_run0Rows.map Grid.ofRows
private theorem box17503_15_gram928_run0_eq : (box17503_15_gram926_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a980a2859184908495434381408184a082a053a850a8a3819381a08140818031)) = box17503_15_gram928_run0 := by decide +kernel

private def box17503_15_gram928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram928_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a980a2859184908495434381408184a0))).map Grid.toRows)
private def box17503_15_gram928_run8 : Option (Grid 11) := box17503_15_gram928_run8Rows.map Grid.ofRows
private theorem box17503_15_gram928_run8_eq : (box17503_15_gram928_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a980a2859184908495434381408184a0)) = box17503_15_gram928_run8 := by decide +kernel

private def box17503_15_gram928_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram928_run8.bind (run row17503Orientation.signs 6 0x8410409890a2905292a121a0))).map Grid.toRows)
private def box17503_15_gram928_run16 : Option (Grid 11) := box17503_15_gram928_run16Rows.map Grid.ofRows
private theorem box17503_15_gram928_run16_eq : (box17503_15_gram928_run8.bind (run row17503Orientation.signs 6 0x8410409890a2905292a121a0)) = box17503_15_gram928_run16 := by decide +kernel

private theorem box17503_15_gram928_run : box17503_15_gram926_right.bind (run row17503Orientation.signs 22 0x8410409890a2905292a121a0a980a2859184908495434381408184a082a053a850a8a3819381a08140818031) = box17503_15_gram928_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8410409890a2905292a121a0a980a2859184908495434381408184a082a053a850a8a3819381a08140818031 box17503_15_gram928_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8410409890a2905292a121a0a980a2859184908495434381408184a0 box17503_15_gram928_run8_eq (box17503_15_gram928_run16_eq))

def box17503_15_gram928 : Tree 11 := .close 22 0x8410409890a2905292a121a0a980a2859184908495434381408184a082a053a850a8a3819381a08140818031
private theorem box17503_15_gram928_checked : box17503_15_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram926_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram928_run (by decide +kernel)

def box17503_15_gram926 : Tree 11 := .split 5 0x54a1a25184a051a882a5 1 8 (93685346199692) box17503_15_gram927 box17503_15_gram928
private theorem box17503_15_gram926_checked : box17503_15_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram925_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram926_run box17503_15_gram926_left_eq box17503_15_gram926_right_eq box17503_15_gram927_checked box17503_15_gram928_checked

private def box17503_15_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram925_right.bind (run row17503Orientation.signs 8 0xa092905292a1a285918450a284a082a021a0a9809580a2859084408184a082a04081a25151a850a8a08184a0))).map Grid.toRows)
private def box17503_15_gram929_run0 : Option (Grid 11) := box17503_15_gram929_run0Rows.map Grid.ofRows
private theorem box17503_15_gram929_run0_eq : (box17503_15_gram925_right.bind (run row17503Orientation.signs 8 0xa092905292a1a285918450a284a082a021a0a9809580a2859084408184a082a04081a25151a850a8a08184a0)) = box17503_15_gram929_run0 := by decide +kernel

private def box17503_15_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram929_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a285918450a284a082a021a0a9809580a28590844081))).map Grid.toRows)
private def box17503_15_gram929_run8 : Option (Grid 11) := box17503_15_gram929_run8Rows.map Grid.ofRows
private theorem box17503_15_gram929_run8_eq : (box17503_15_gram929_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a285918450a284a082a021a0a9809580a28590844081)) = box17503_15_gram929_run8 := by decide +kernel

private def box17503_15_gram929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram929_run8.bind (run row17503Orientation.signs 6 0xa092905292a1a285918450a2))).map Grid.toRows)
private def box17503_15_gram929_run16 : Option (Grid 11) := box17503_15_gram929_run16Rows.map Grid.ofRows
private theorem box17503_15_gram929_run16_eq : (box17503_15_gram929_run8.bind (run row17503Orientation.signs 6 0xa092905292a1a285918450a2)) = box17503_15_gram929_run16 := by decide +kernel

private theorem box17503_15_gram929_run : box17503_15_gram925_right.bind (run row17503Orientation.signs 22 0xa092905292a1a285918450a284a082a021a0a9809580a2859084408184a082a04081a25151a850a8a08184a0) = box17503_15_gram929_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa092905292a1a285918450a284a082a021a0a9809580a2859084408184a082a04081a25151a850a8a08184a0 box17503_15_gram929_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa092905292a1a285918450a284a082a021a0a9809580a28590844081 box17503_15_gram929_run8_eq (box17503_15_gram929_run16_eq))

def box17503_15_gram929 : Tree 11 := .close 22 0xa092905292a1a285918450a284a082a021a0a9809580a2859084408184a082a04081a25151a850a8a08184a0
private theorem box17503_15_gram929_checked : box17503_15_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram925_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram929_run (by decide +kernel)

def box17503_15_gram925 : Tree 11 := .split 1 0xa041 8 10 (-115145091884018) box17503_15_gram926 box17503_15_gram929
private theorem box17503_15_gram925_checked : box17503_15_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram919_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram925_run box17503_15_gram925_left_eq box17503_15_gram925_right_eq box17503_15_gram926_checked box17503_15_gram929_checked

def box17503_15_gram919 : Tree 11 := .split 5 0xa081a041904140818031 1 10 (139702372770378) box17503_15_gram920 box17503_15_gram925
private theorem box17503_15_gram919_checked : box17503_15_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram917_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram919_run box17503_15_gram919_left_eq box17503_15_gram919_right_eq box17503_15_gram920_checked box17503_15_gram925_checked

def box17503_15_gram917 : Tree 11 := .split 3 0xa041408184a1 1 8 (81750876334516) box17503_15_gram918 box17503_15_gram919
private theorem box17503_15_gram917_checked : box17503_15_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram899_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram917_run box17503_15_gram917_left_eq box17503_15_gram917_right_eq box17503_15_gram918_checked box17503_15_gram919_checked

def box17503_15_gram899 : Tree 11 := .split 2 0x91a451a4 8 10 (-127423732327198) box17503_15_gram900 box17503_15_gram917
private theorem box17503_15_gram899_checked : box17503_15_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram879_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram899_run box17503_15_gram899_left_eq box17503_15_gram899_right_eq box17503_15_gram900_checked box17503_15_gram917_checked

def box17503_15_gram879 : Tree 11 := .split 0 0x0 1 10 (127423732327198) box17503_15_gram880 box17503_15_gram899
theorem box17503_15_gram879_checked : box17503_15_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram869_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram879_run box17503_15_gram879_left_eq box17503_15_gram879_right_eq box17503_15_gram880_checked box17503_15_gram899_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
