module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram816_right.bind (run row17503Orientation.signs 3 0x91a891a451a4))).map Grid.toRows)
private def box17503_11_gram844_run0 : Option (Grid 11) := box17503_11_gram844_run0Rows.map Grid.ofRows
private theorem box17503_11_gram844_run0_eq : (box17503_11_gram816_right.bind (run row17503Orientation.signs 3 0x91a891a451a4)) = box17503_11_gram844_run0 := by decide +kernel

private theorem box17503_11_gram844_run : box17503_11_gram816_right.bind (run row17503Orientation.signs 3 0x91a891a451a4) = box17503_11_gram844_run0 :=
  box17503_11_gram844_run0_eq

private def box17503_11_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram844_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram844_left : Option (Grid 11) := box17503_11_gram844_leftRows.map Grid.ofRows
private theorem box17503_11_gram844_left_eq : splitChild? row17503Orientation.signs box17503_11_gram844_run0 0 0 1 8 (126722505192529) false = box17503_11_gram844_left := by decide +kernel

private def box17503_11_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram844_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram844_right : Option (Grid 11) := box17503_11_gram844_rightRows.map Grid.ofRows
private theorem box17503_11_gram844_right_eq : splitChild? row17503Orientation.signs box17503_11_gram844_run0 0 0 1 8 (126722505192529) true = box17503_11_gram844_right := by decide +kernel

private def box17503_11_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram844_left.bind (run row17503Orientation.signs 3 0x903193818031))).map Grid.toRows)
private def box17503_11_gram845_run0 : Option (Grid 11) := box17503_11_gram845_run0Rows.map Grid.ofRows
private theorem box17503_11_gram845_run0_eq : (box17503_11_gram844_left.bind (run row17503Orientation.signs 3 0x903193818031)) = box17503_11_gram845_run0 := by decide +kernel

private theorem box17503_11_gram845_run : box17503_11_gram844_left.bind (run row17503Orientation.signs 3 0x903193818031) = box17503_11_gram845_run0 :=
  box17503_11_gram845_run0_eq

private def box17503_11_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram845_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram845_left : Option (Grid 11) := box17503_11_gram845_leftRows.map Grid.ofRows
private theorem box17503_11_gram845_left_eq : splitChild? row17503Orientation.signs box17503_11_gram845_run0 0 0 1 10 (136994537865100) false = box17503_11_gram845_left := by decide +kernel

private def box17503_11_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram845_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram845_right : Option (Grid 11) := box17503_11_gram845_rightRows.map Grid.ofRows
private theorem box17503_11_gram845_right_eq : splitChild? row17503Orientation.signs box17503_11_gram845_run0 0 0 1 10 (136994537865100) true = box17503_11_gram845_right := by decide +kernel

private def box17503_11_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram845_left.bind (run row17503Orientation.signs 4 0xa041408184a1a981))).map Grid.toRows)
private def box17503_11_gram846_run0 : Option (Grid 11) := box17503_11_gram846_run0Rows.map Grid.ofRows
private theorem box17503_11_gram846_run0_eq : (box17503_11_gram845_left.bind (run row17503Orientation.signs 4 0xa041408184a1a981)) = box17503_11_gram846_run0 := by decide +kernel

private theorem box17503_11_gram846_run : box17503_11_gram845_left.bind (run row17503Orientation.signs 4 0xa041408184a1a981) = box17503_11_gram846_run0 :=
  box17503_11_gram846_run0_eq

private def box17503_11_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram846_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram846_left : Option (Grid 11) := box17503_11_gram846_leftRows.map Grid.ofRows
private theorem box17503_11_gram846_left_eq : splitChild? row17503Orientation.signs box17503_11_gram846_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram846_left := by decide +kernel

private def box17503_11_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram846_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram846_right : Option (Grid 11) := box17503_11_gram846_rightRows.map Grid.ofRows
private theorem box17503_11_gram846_right_eq : splitChild? row17503Orientation.signs box17503_11_gram846_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram846_right := by decide +kernel

private def box17503_11_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram846_left.bind (run row17503Orientation.signs 3 0x91a882a5a285))).map Grid.toRows)
private def box17503_11_gram847_run0 : Option (Grid 11) := box17503_11_gram847_run0Rows.map Grid.ofRows
private theorem box17503_11_gram847_run0_eq : (box17503_11_gram846_left.bind (run row17503Orientation.signs 3 0x91a882a5a285)) = box17503_11_gram847_run0 := by decide +kernel

private theorem box17503_11_gram847_run : box17503_11_gram846_left.bind (run row17503Orientation.signs 3 0x91a882a5a285) = box17503_11_gram847_run0 :=
  box17503_11_gram847_run0_eq

private def box17503_11_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram847_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram847_left : Option (Grid 11) := box17503_11_gram847_leftRows.map Grid.ofRows
private theorem box17503_11_gram847_left_eq : splitChild? row17503Orientation.signs box17503_11_gram847_run0 0 0 1 8 (114613570270901) false = box17503_11_gram847_left := by decide +kernel

private def box17503_11_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram847_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram847_right : Option (Grid 11) := box17503_11_gram847_rightRows.map Grid.ofRows
private theorem box17503_11_gram847_right_eq : splitChild? row17503Orientation.signs box17503_11_gram847_run0 0 0 1 8 (114613570270901) true = box17503_11_gram847_right := by decide +kernel

private def box17503_11_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram847_left.bind (run row17503Orientation.signs 8 0xa09490a2a092a920a285905292a1a25182a0a9809580218051a850a8a08190818031))).map Grid.toRows)
private def box17503_11_gram848_run0 : Option (Grid 11) := box17503_11_gram848_run0Rows.map Grid.ofRows
private theorem box17503_11_gram848_run0_eq : (box17503_11_gram847_left.bind (run row17503Orientation.signs 8 0xa09490a2a092a920a285905292a1a25182a0a9809580218051a850a8a08190818031)) = box17503_11_gram848_run0 := by decide +kernel

private def box17503_11_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram848_run0.bind (run row17503Orientation.signs 8 0xa09490a2a092a920a285905292a1a25182a0))).map Grid.toRows)
private def box17503_11_gram848_run8 : Option (Grid 11) := box17503_11_gram848_run8Rows.map Grid.ofRows
private theorem box17503_11_gram848_run8_eq : (box17503_11_gram848_run0.bind (run row17503Orientation.signs 8 0xa09490a2a092a920a285905292a1a25182a0)) = box17503_11_gram848_run8 := by decide +kernel

private def box17503_11_gram848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram848_run8.bind (run row17503Orientation.signs 1 0xa094))).map Grid.toRows)
private def box17503_11_gram848_run16 : Option (Grid 11) := box17503_11_gram848_run16Rows.map Grid.ofRows
private theorem box17503_11_gram848_run16_eq : (box17503_11_gram848_run8.bind (run row17503Orientation.signs 1 0xa094)) = box17503_11_gram848_run16 := by decide +kernel

private theorem box17503_11_gram848_run : box17503_11_gram847_left.bind (run row17503Orientation.signs 17 0xa09490a2a092a920a285905292a1a25182a0a9809580218051a850a8a08190818031) = box17503_11_gram848_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa09490a2a092a920a285905292a1a25182a0a9809580218051a850a8a08190818031 box17503_11_gram848_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa09490a2a092a920a285905292a1a25182a0 box17503_11_gram848_run8_eq (box17503_11_gram848_run16_eq))

def box17503_11_gram848 : Tree 11 := .close 17 0xa09490a2a092a920a285905292a1a25182a0a9809580218051a850a8a08190818031
private theorem box17503_11_gram848_checked : box17503_11_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram847_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram848_run (by decide +kernel)

private def box17503_11_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram847_right.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204296a285619492a142a182a042a064802180a285605282a021a050a89184718387a184a140a1a0818031))).map Grid.toRows)
private def box17503_11_gram849_run0 : Option (Grid 11) := box17503_11_gram849_run0Rows.map Grid.ofRows
private theorem box17503_11_gram849_run0_eq : (box17503_11_gram847_right.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204296a285619492a142a182a042a064802180a285605282a021a050a89184718387a184a140a1a0818031)) = box17503_11_gram849_run0 := by decide +kernel

private def box17503_11_gram849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram849_run0.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204296a285619492a142a182a042a064802180a285605282a021a0))).map Grid.toRows)
private def box17503_11_gram849_run8 : Option (Grid 11) := box17503_11_gram849_run8Rows.map Grid.ofRows
private theorem box17503_11_gram849_run8_eq : (box17503_11_gram849_run0.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204296a285619492a142a182a042a064802180a285605282a021a0)) = box17503_11_gram849_run8 := by decide +kernel

private def box17503_11_gram849_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram849_run8.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204296a285619492a142a1))).map Grid.toRows)
private def box17503_11_gram849_run16 : Option (Grid 11) := box17503_11_gram849_run16Rows.map Grid.ofRows
private theorem box17503_11_gram849_run16_eq : (box17503_11_gram849_run8.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204296a285619492a142a1)) = box17503_11_gram849_run16 := by decide +kernel

private def box17503_11_gram849_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram849_run16.bind (run row17503Orientation.signs 3 0xa852a2717261))).map Grid.toRows)
private def box17503_11_gram849_run24 : Option (Grid 11) := box17503_11_gram849_run24Rows.map Grid.ofRows
private theorem box17503_11_gram849_run24_eq : (box17503_11_gram849_run16.bind (run row17503Orientation.signs 3 0xa852a2717261)) = box17503_11_gram849_run24 := by decide +kernel

private theorem box17503_11_gram849_run : box17503_11_gram847_right.bind (run row17503Orientation.signs 27 0xa852a27172612180824061204296a285619492a142a182a042a064802180a285605282a021a050a89184718387a184a140a1a0818031) = box17503_11_gram849_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa852a27172612180824061204296a285619492a142a182a042a064802180a285605282a021a050a89184718387a184a140a1a0818031 box17503_11_gram849_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa852a27172612180824061204296a285619492a142a182a042a064802180a285605282a021a0 box17503_11_gram849_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa852a27172612180824061204296a285619492a142a1 box17503_11_gram849_run16_eq (box17503_11_gram849_run24_eq)))

def box17503_11_gram849 : Tree 11 := .close 27 0xa852a27172612180824061204296a285619492a142a182a042a064802180a285605282a021a050a89184718387a184a140a1a0818031
private theorem box17503_11_gram849_checked : box17503_11_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram847_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram849_run (by decide +kernel)

def box17503_11_gram847 : Tree 11 := .split 3 0x91a882a5a285 1 8 (114613570270901) box17503_11_gram848 box17503_11_gram849
private theorem box17503_11_gram847_checked : box17503_11_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram846_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram847_run box17503_11_gram847_left_eq box17503_11_gram847_right_eq box17503_11_gram848_checked box17503_11_gram849_checked

private def box17503_11_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram846_right.bind (run row17503Orientation.signs 2 0x90a1a081))).map Grid.toRows)
private def box17503_11_gram850_run0 : Option (Grid 11) := box17503_11_gram850_run0Rows.map Grid.ofRows
private theorem box17503_11_gram850_run0_eq : (box17503_11_gram846_right.bind (run row17503Orientation.signs 2 0x90a1a081)) = box17503_11_gram850_run0 := by decide +kernel

private theorem box17503_11_gram850_run : box17503_11_gram846_right.bind (run row17503Orientation.signs 2 0x90a1a081) = box17503_11_gram850_run0 :=
  box17503_11_gram850_run0_eq

private def box17503_11_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram850_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram850_left : Option (Grid 11) := box17503_11_gram850_leftRows.map Grid.ofRows
private theorem box17503_11_gram850_left_eq : splitChild? row17503Orientation.signs box17503_11_gram850_run0 0 0 1 8 (114613570270901) false = box17503_11_gram850_left := by decide +kernel

private def box17503_11_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram850_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram850_right : Option (Grid 11) := box17503_11_gram850_rightRows.map Grid.ofRows
private theorem box17503_11_gram850_right_eq : splitChild? row17503Orientation.signs box17503_11_gram850_run0 0 0 1 8 (114613570270901) true = box17503_11_gram850_right := by decide +kernel

private def box17503_11_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram850_left.bind (run row17503Orientation.signs 8 0xa092905292a1908191802180a940a920a2859184905292a14081a25184a082a0a98095802180215051a850a8918484a1a081908140818031))).map Grid.toRows)
private def box17503_11_gram851_run0 : Option (Grid 11) := box17503_11_gram851_run0Rows.map Grid.ofRows
private theorem box17503_11_gram851_run0_eq : (box17503_11_gram850_left.bind (run row17503Orientation.signs 8 0xa092905292a1908191802180a940a920a2859184905292a14081a25184a082a0a98095802180215051a850a8918484a1a081908140818031)) = box17503_11_gram851_run0 := by decide +kernel

private def box17503_11_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram851_run0.bind (run row17503Orientation.signs 8 0xa092905292a1908191802180a940a920a2859184905292a14081a25184a082a0a980958021802150))).map Grid.toRows)
private def box17503_11_gram851_run8 : Option (Grid 11) := box17503_11_gram851_run8Rows.map Grid.ofRows
private theorem box17503_11_gram851_run8_eq : (box17503_11_gram851_run0.bind (run row17503Orientation.signs 8 0xa092905292a1908191802180a940a920a2859184905292a14081a25184a082a0a980958021802150)) = box17503_11_gram851_run8 := by decide +kernel

private def box17503_11_gram851_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram851_run8.bind (run row17503Orientation.signs 8 0xa092905292a1908191802180a940a920a2859184905292a1))).map Grid.toRows)
private def box17503_11_gram851_run16 : Option (Grid 11) := box17503_11_gram851_run16Rows.map Grid.ofRows
private theorem box17503_11_gram851_run16_eq : (box17503_11_gram851_run8.bind (run row17503Orientation.signs 8 0xa092905292a1908191802180a940a920a2859184905292a1)) = box17503_11_gram851_run16 := by decide +kernel

private def box17503_11_gram851_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram851_run16.bind (run row17503Orientation.signs 4 0xa092905292a19081))).map Grid.toRows)
private def box17503_11_gram851_run24 : Option (Grid 11) := box17503_11_gram851_run24Rows.map Grid.ofRows
private theorem box17503_11_gram851_run24_eq : (box17503_11_gram851_run16.bind (run row17503Orientation.signs 4 0xa092905292a19081)) = box17503_11_gram851_run24 := by decide +kernel

private theorem box17503_11_gram851_run : box17503_11_gram850_left.bind (run row17503Orientation.signs 28 0xa092905292a1908191802180a940a920a2859184905292a14081a25184a082a0a98095802180215051a850a8918484a1a081908140818031) = box17503_11_gram851_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa092905292a1908191802180a940a920a2859184905292a14081a25184a082a0a98095802180215051a850a8918484a1a081908140818031 box17503_11_gram851_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa092905292a1908191802180a940a920a2859184905292a14081a25184a082a0a980958021802150 box17503_11_gram851_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa092905292a1908191802180a940a920a2859184905292a1 box17503_11_gram851_run16_eq (box17503_11_gram851_run24_eq)))

def box17503_11_gram851 : Tree 11 := .close 28 0xa092905292a1908191802180a940a920a2859184905292a14081a25184a082a0a98095802180215051a850a8918484a1a081908140818031
private theorem box17503_11_gram851_checked : box17503_11_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram850_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram851_run (by decide +kernel)

private def box17503_11_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram850_right.bind (run row17503Orientation.signs 8 0xa421a290a9802180a9408240841040984296a28590a2905292a142a182a0a98064802180a2859543605254a14381408182a042a0215053a851a850a884a1a08190818031))).map Grid.toRows)
private def box17503_11_gram852_run0 : Option (Grid 11) := box17503_11_gram852_run0Rows.map Grid.ofRows
private theorem box17503_11_gram852_run0_eq : (box17503_11_gram850_right.bind (run row17503Orientation.signs 8 0xa421a290a9802180a9408240841040984296a28590a2905292a142a182a0a98064802180a2859543605254a14381408182a042a0215053a851a850a884a1a08190818031)) = box17503_11_gram852_run0 := by decide +kernel

private def box17503_11_gram852_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram852_run0.bind (run row17503Orientation.signs 8 0xa421a290a9802180a9408240841040984296a28590a2905292a142a182a0a98064802180a2859543605254a14381408182a042a0))).map Grid.toRows)
private def box17503_11_gram852_run8 : Option (Grid 11) := box17503_11_gram852_run8Rows.map Grid.ofRows
private theorem box17503_11_gram852_run8_eq : (box17503_11_gram852_run0.bind (run row17503Orientation.signs 8 0xa421a290a9802180a9408240841040984296a28590a2905292a142a182a0a98064802180a2859543605254a14381408182a042a0)) = box17503_11_gram852_run8 := by decide +kernel

private def box17503_11_gram852_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram852_run8.bind (run row17503Orientation.signs 8 0xa421a290a9802180a9408240841040984296a28590a2905292a142a182a0a98064802180))).map Grid.toRows)
private def box17503_11_gram852_run16 : Option (Grid 11) := box17503_11_gram852_run16Rows.map Grid.ofRows
private theorem box17503_11_gram852_run16_eq : (box17503_11_gram852_run8.bind (run row17503Orientation.signs 8 0xa421a290a9802180a9408240841040984296a28590a2905292a142a182a0a98064802180)) = box17503_11_gram852_run16 := by decide +kernel

private def box17503_11_gram852_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram852_run16.bind (run row17503Orientation.signs 8 0xa421a290a9802180a9408240841040984296a285))).map Grid.toRows)
private def box17503_11_gram852_run24 : Option (Grid 11) := box17503_11_gram852_run24Rows.map Grid.ofRows
private theorem box17503_11_gram852_run24_eq : (box17503_11_gram852_run16.bind (run row17503Orientation.signs 8 0xa421a290a9802180a9408240841040984296a285)) = box17503_11_gram852_run24 := by decide +kernel

private def box17503_11_gram852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram852_run24.bind (run row17503Orientation.signs 2 0xa421a290))).map Grid.toRows)
private def box17503_11_gram852_run32 : Option (Grid 11) := box17503_11_gram852_run32Rows.map Grid.ofRows
private theorem box17503_11_gram852_run32_eq : (box17503_11_gram852_run24.bind (run row17503Orientation.signs 2 0xa421a290)) = box17503_11_gram852_run32 := by decide +kernel

private theorem box17503_11_gram852_run : box17503_11_gram850_right.bind (run row17503Orientation.signs 34 0xa421a290a9802180a9408240841040984296a28590a2905292a142a182a0a98064802180a2859543605254a14381408182a042a0215053a851a850a884a1a08190818031) = box17503_11_gram852_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa421a290a9802180a9408240841040984296a28590a2905292a142a182a0a98064802180a2859543605254a14381408182a042a0215053a851a850a884a1a08190818031 box17503_11_gram852_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa421a290a9802180a9408240841040984296a28590a2905292a142a182a0a98064802180a2859543605254a14381408182a042a0 box17503_11_gram852_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa421a290a9802180a9408240841040984296a28590a2905292a142a182a0a98064802180 box17503_11_gram852_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa421a290a9802180a9408240841040984296a285 box17503_11_gram852_run24_eq (box17503_11_gram852_run32_eq))))

def box17503_11_gram852 : Tree 11 := .close 34 0xa421a290a9802180a9408240841040984296a28590a2905292a142a182a0a98064802180a2859543605254a14381408182a042a0215053a851a850a884a1a08190818031
private theorem box17503_11_gram852_checked : box17503_11_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram850_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram852_run (by decide +kernel)

def box17503_11_gram850 : Tree 11 := .split 2 0x90a1a081 1 8 (114613570270901) box17503_11_gram851 box17503_11_gram852
private theorem box17503_11_gram850_checked : box17503_11_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram846_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram850_run box17503_11_gram850_left_eq box17503_11_gram850_right_eq box17503_11_gram851_checked box17503_11_gram852_checked

def box17503_11_gram846 : Tree 11 := .split 4 0xa041408184a1a981 8 10 (-136994537865101) box17503_11_gram847 box17503_11_gram850
private theorem box17503_11_gram846_checked : box17503_11_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram845_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram846_run box17503_11_gram846_left_eq box17503_11_gram846_right_eq box17503_11_gram847_checked box17503_11_gram850_checked

private def box17503_11_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram845_right.bind (run row17503Orientation.signs 3 0x9081903191a4))).map Grid.toRows)
private def box17503_11_gram853_run0 : Option (Grid 11) := box17503_11_gram853_run0Rows.map Grid.ofRows
private theorem box17503_11_gram853_run0_eq : (box17503_11_gram845_right.bind (run row17503Orientation.signs 3 0x9081903191a4)) = box17503_11_gram853_run0 := by decide +kernel

private theorem box17503_11_gram853_run : box17503_11_gram845_right.bind (run row17503Orientation.signs 3 0x9081903191a4) = box17503_11_gram853_run0 :=
  box17503_11_gram853_run0_eq

private def box17503_11_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram853_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram853_left : Option (Grid 11) := box17503_11_gram853_leftRows.map Grid.ofRows
private theorem box17503_11_gram853_left_eq : splitChild? row17503Orientation.signs box17503_11_gram853_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram853_left := by decide +kernel

private def box17503_11_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram853_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram853_right : Option (Grid 11) := box17503_11_gram853_rightRows.map Grid.ofRows
private theorem box17503_11_gram853_right_eq : splitChild? row17503Orientation.signs box17503_11_gram853_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram853_right := by decide +kernel

private def box17503_11_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram853_left.bind (run row17503Orientation.signs 8 0x619464a9a98053a891a851a882a5a081))).map Grid.toRows)
private def box17503_11_gram854_run0 : Option (Grid 11) := box17503_11_gram854_run0Rows.map Grid.ofRows
private theorem box17503_11_gram854_run0_eq : (box17503_11_gram853_left.bind (run row17503Orientation.signs 8 0x619464a9a98053a891a851a882a5a081)) = box17503_11_gram854_run0 := by decide +kernel

private theorem box17503_11_gram854_run : box17503_11_gram853_left.bind (run row17503Orientation.signs 8 0x619464a9a98053a891a851a882a5a081) = box17503_11_gram854_run0 :=
  box17503_11_gram854_run0_eq

private def box17503_11_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram854_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram854_left : Option (Grid 11) := box17503_11_gram854_leftRows.map Grid.ofRows
private theorem box17503_11_gram854_left_eq : splitChild? row17503Orientation.signs box17503_11_gram854_run0 0 0 1 8 (114613570270901) false = box17503_11_gram854_left := by decide +kernel

private def box17503_11_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram854_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram854_right : Option (Grid 11) := box17503_11_gram854_rightRows.map Grid.ofRows
private theorem box17503_11_gram854_right_eq : splitChild? row17503Orientation.signs box17503_11_gram854_run0 0 0 1 8 (114613570270901) true = box17503_11_gram854_right := by decide +kernel

private def box17503_11_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram854_left.bind (run row17503Orientation.signs 8 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1a08140818671a25182318490a9802180321051a850a85198a09895a37183615287a184a1a3819381a081908180312180))).map Grid.toRows)
private def box17503_11_gram855_run0 : Option (Grid 11) := box17503_11_gram855_run0Rows.map Grid.ofRows
private theorem box17503_11_gram855_run0_eq : (box17503_11_gram854_left.bind (run row17503Orientation.signs 8 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1a08140818671a25182318490a9802180321051a850a85198a09895a37183615287a184a1a3819381a081908180312180)) = box17503_11_gram855_run0 := by decide +kernel

private def box17503_11_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram855_run0.bind (run row17503Orientation.signs 8 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1a08140818671a25182318490a9802180321051a850a85198a09895a371836152))).map Grid.toRows)
private def box17503_11_gram855_run8 : Option (Grid 11) := box17503_11_gram855_run8Rows.map Grid.ofRows
private theorem box17503_11_gram855_run8_eq : (box17503_11_gram855_run0.bind (run row17503Orientation.signs 8 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1a08140818671a25182318490a9802180321051a850a85198a09895a371836152)) = box17503_11_gram855_run8 := by decide +kernel

private def box17503_11_gram855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram855_run8.bind (run row17503Orientation.signs 8 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1a08140818671a25182318490a9802180))).map Grid.toRows)
private def box17503_11_gram855_run16 : Option (Grid 11) := box17503_11_gram855_run16Rows.map Grid.ofRows
private theorem box17503_11_gram855_run16_eq : (box17503_11_gram855_run8.bind (run row17503Orientation.signs 8 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1a08140818671a25182318490a9802180)) = box17503_11_gram855_run16 := by decide +kernel

private def box17503_11_gram855_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram855_run16.bind (run row17503Orientation.signs 8 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1))).map Grid.toRows)
private def box17503_11_gram855_run24 : Option (Grid 11) := box17503_11_gram855_run24Rows.map Grid.ofRows
private theorem box17503_11_gram855_run24_eq : (box17503_11_gram855_run16.bind (run row17503Orientation.signs 8 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1)) = box17503_11_gram855_run24 := by decide +kernel

private def box17503_11_gram855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram855_run24.bind (run row17503Orientation.signs 8 0xa2102176a285619491a2a092615292a172a1a94182a0))).map Grid.toRows)
private def box17503_11_gram855_run32 : Option (Grid 11) := box17503_11_gram855_run32Rows.map Grid.ofRows
private theorem box17503_11_gram855_run32_eq : (box17503_11_gram855_run24.bind (run row17503Orientation.signs 8 0xa2102176a285619491a2a092615292a172a1a94182a0)) = box17503_11_gram855_run32 := by decide +kernel

private def box17503_11_gram855_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram855_run32.bind (run row17503Orientation.signs 3 0xa2102176a285))).map Grid.toRows)
private def box17503_11_gram855_run40 : Option (Grid 11) := box17503_11_gram855_run40Rows.map Grid.ofRows
private theorem box17503_11_gram855_run40_eq : (box17503_11_gram855_run32.bind (run row17503Orientation.signs 3 0xa2102176a285)) = box17503_11_gram855_run40 := by decide +kernel

private theorem box17503_11_gram855_run : box17503_11_gram854_left.bind (run row17503Orientation.signs 43 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1a08140818671a25182318490a9802180321051a850a85198a09895a37183615287a184a1a3819381a081908180312180) = box17503_11_gram855_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1a08140818671a25182318490a9802180321051a850a85198a09895a37183615287a184a1a3819381a081908180312180 box17503_11_gram855_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1a08140818671a25182318490a9802180321051a850a85198a09895a371836152 box17503_11_gram855_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1a08140818671a25182318490a9802180 box17503_11_gram855_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1 box17503_11_gram855_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa2102176a285619491a2a092615292a172a1a94182a0 box17503_11_gram855_run32_eq (box17503_11_gram855_run40_eq)))))

def box17503_11_gram855 : Tree 11 := .close 43 0xa2102176a285619491a2a092615292a172a1a94182a0648091802180a28565929052605292a1a08140818671a25182318490a9802180321051a850a85198a09895a37183615287a184a1a3819381a081908180312180
private theorem box17503_11_gram855_checked : box17503_11_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram854_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram855_run (by decide +kernel)

private def box17503_11_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram854_right.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a2717261a25184906480612061946084605275a14081867184902180215064a961a975a891a851a890a850a85198a09895a3718387a184a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_11_gram856_run0 : Option (Grid 11) := box17503_11_gram856_run0Rows.map Grid.ofRows
private theorem box17503_11_gram856_run0_eq : (box17503_11_gram854_right.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a2717261a25184906480612061946084605275a14081867184902180215064a961a975a891a851a890a850a85198a09895a3718387a184a1a981a3819381a08190818031)) = box17503_11_gram856_run0 := by decide +kernel

private def box17503_11_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram856_run0.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a2717261a25184906480612061946084605275a14081867184902180215064a961a975a891a851a890a850a85198a09895a37183))).map Grid.toRows)
private def box17503_11_gram856_run8 : Option (Grid 11) := box17503_11_gram856_run8Rows.map Grid.ofRows
private theorem box17503_11_gram856_run8_eq : (box17503_11_gram856_run0.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a2717261a25184906480612061946084605275a14081867184902180215064a961a975a891a851a890a850a85198a09895a37183)) = box17503_11_gram856_run8 := by decide +kernel

private def box17503_11_gram856_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram856_run8.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a2717261a25184906480612061946084605275a14081867184902180215064a961a975a8))).map Grid.toRows)
private def box17503_11_gram856_run16 : Option (Grid 11) := box17503_11_gram856_run16Rows.map Grid.ofRows
private theorem box17503_11_gram856_run16_eq : (box17503_11_gram856_run8.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a2717261a25184906480612061946084605275a14081867184902180215064a961a975a8)) = box17503_11_gram856_run16 := by decide +kernel

private def box17503_11_gram856_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram856_run16.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a2717261a25184906480612061946084605275a1))).map Grid.toRows)
private def box17503_11_gram856_run24 : Option (Grid 11) := box17503_11_gram856_run24Rows.map Grid.ofRows
private theorem box17503_11_gram856_run24_eq : (box17503_11_gram856_run16.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a2717261a25184906480612061946084605275a1)) = box17503_11_gram856_run24 := by decide +kernel

private def box17503_11_gram856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram856_run24.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a2717261))).map Grid.toRows)
private def box17503_11_gram856_run32 : Option (Grid 11) := box17503_11_gram856_run32Rows.map Grid.ofRows
private theorem box17503_11_gram856_run32_eq : (box17503_11_gram856_run24.bind (run row17503Orientation.signs 8 0x609460929062605292a140816571a2717261)) = box17503_11_gram856_run32 := by decide +kernel

private def box17503_11_gram856_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram856_run32.bind (run row17503Orientation.signs 1 0x6094))).map Grid.toRows)
private def box17503_11_gram856_run40 : Option (Grid 11) := box17503_11_gram856_run40Rows.map Grid.ofRows
private theorem box17503_11_gram856_run40_eq : (box17503_11_gram856_run32.bind (run row17503Orientation.signs 1 0x6094)) = box17503_11_gram856_run40 := by decide +kernel

private theorem box17503_11_gram856_run : box17503_11_gram854_right.bind (run row17503Orientation.signs 41 0x609460929062605292a140816571a2717261a25184906480612061946084605275a14081867184902180215064a961a975a891a851a890a850a85198a09895a3718387a184a1a981a3819381a08190818031) = box17503_11_gram856_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x609460929062605292a140816571a2717261a25184906480612061946084605275a14081867184902180215064a961a975a891a851a890a850a85198a09895a3718387a184a1a981a3819381a08190818031 box17503_11_gram856_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x609460929062605292a140816571a2717261a25184906480612061946084605275a14081867184902180215064a961a975a891a851a890a850a85198a09895a37183 box17503_11_gram856_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x609460929062605292a140816571a2717261a25184906480612061946084605275a14081867184902180215064a961a975a8 box17503_11_gram856_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x609460929062605292a140816571a2717261a25184906480612061946084605275a1 box17503_11_gram856_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x609460929062605292a140816571a2717261 box17503_11_gram856_run32_eq (box17503_11_gram856_run40_eq)))))

def box17503_11_gram856 : Tree 11 := .close 41 0x609460929062605292a140816571a2717261a25184906480612061946084605275a14081867184902180215064a961a975a891a851a890a850a85198a09895a3718387a184a1a981a3819381a08190818031
private theorem box17503_11_gram856_checked : box17503_11_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram854_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram856_run (by decide +kernel)

def box17503_11_gram854 : Tree 11 := .split 8 0x619464a9a98053a891a851a882a5a081 1 8 (114613570270901) box17503_11_gram855 box17503_11_gram856
private theorem box17503_11_gram854_checked : box17503_11_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram853_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram854_run box17503_11_gram854_left_eq box17503_11_gram854_right_eq box17503_11_gram855_checked box17503_11_gram856_checked

private def box17503_11_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram853_right.bind (run row17503Orientation.signs 8 0xa980a04154a1408153a891a884a1a381))).map Grid.toRows)
private def box17503_11_gram857_run0 : Option (Grid 11) := box17503_11_gram857_run0Rows.map Grid.ofRows
private theorem box17503_11_gram857_run0_eq : (box17503_11_gram853_right.bind (run row17503Orientation.signs 8 0xa980a04154a1408153a891a884a1a381)) = box17503_11_gram857_run0 := by decide +kernel

private theorem box17503_11_gram857_run : box17503_11_gram853_right.bind (run row17503Orientation.signs 8 0xa980a04154a1408153a891a884a1a381) = box17503_11_gram857_run0 :=
  box17503_11_gram857_run0_eq

private def box17503_11_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram857_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram857_left : Option (Grid 11) := box17503_11_gram857_leftRows.map Grid.ofRows
private theorem box17503_11_gram857_left_eq : splitChild? row17503Orientation.signs box17503_11_gram857_run0 0 0 1 8 (114613570270901) false = box17503_11_gram857_left := by decide +kernel

private def box17503_11_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram857_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram857_right : Option (Grid 11) := box17503_11_gram857_rightRows.map Grid.ofRows
private theorem box17503_11_gram857_right_eq : splitChild? row17503Orientation.signs box17503_11_gram857_run0 0 0 1 8 (114613570270901) true = box17503_11_gram857_right := by decide +kernel

private def box17503_11_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram857_left.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a980a920a285905292a14081a25182a02180215051a850a8519895a384a1a3819381a08190818031))).map Grid.toRows)
private def box17503_11_gram858_run0 : Option (Grid 11) := box17503_11_gram858_run0Rows.map Grid.ofRows
private theorem box17503_11_gram858_run0_eq : (box17503_11_gram857_left.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a980a920a285905292a14081a25182a02180215051a850a8519895a384a1a3819381a08190818031)) = box17503_11_gram858_run0 := by decide +kernel

private def box17503_11_gram858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram858_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a980a920a285905292a14081a25182a02180215051a850a8))).map Grid.toRows)
private def box17503_11_gram858_run8 : Option (Grid 11) := box17503_11_gram858_run8Rows.map Grid.ofRows
private theorem box17503_11_gram858_run8_eq : (box17503_11_gram858_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a980a920a285905292a14081a25182a02180215051a850a8)) = box17503_11_gram858_run8 := by decide +kernel

private def box17503_11_gram858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram858_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a980a920a2859052))).map Grid.toRows)
private def box17503_11_gram858_run16 : Option (Grid 11) := box17503_11_gram858_run16Rows.map Grid.ofRows
private theorem box17503_11_gram858_run16_eq : (box17503_11_gram858_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a980a920a2859052)) = box17503_11_gram858_run16 := by decide +kernel

private def box17503_11_gram858_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram858_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_11_gram858_run24 : Option (Grid 11) := box17503_11_gram858_run24Rows.map Grid.ofRows
private theorem box17503_11_gram858_run24_eq : (box17503_11_gram858_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_11_gram858_run24 := by decide +kernel

private theorem box17503_11_gram858_run : box17503_11_gram857_left.bind (run row17503Orientation.signs 25 0x809490a2a092905292a1a980a920a285905292a14081a25182a02180215051a850a8519895a384a1a3819381a08190818031) = box17503_11_gram858_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2a092905292a1a980a920a285905292a14081a25182a02180215051a850a8519895a384a1a3819381a08190818031 box17503_11_gram858_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2a092905292a1a980a920a285905292a14081a25182a02180215051a850a8 box17503_11_gram858_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2a092905292a1a980a920a2859052 box17503_11_gram858_run16_eq (box17503_11_gram858_run24_eq)))

def box17503_11_gram858 : Tree 11 := .close 25 0x809490a2a092905292a1a980a920a285905292a14081a25182a02180215051a850a8519895a384a1a3819381a08190818031
private theorem box17503_11_gram858_checked : box17503_11_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram857_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram858_run (by decide +kernel)

private def box17503_11_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram857_right.bind (run row17503Orientation.signs 8 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a2854253605275a154a143814081425182a0215075a853a891a851a850a8519895a354a3718387a184a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram859_run0 : Option (Grid 11) := box17503_11_gram859_run0Rows.map Grid.ofRows
private theorem box17503_11_gram859_run0_eq : (box17503_11_gram857_right.bind (run row17503Orientation.signs 8 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a2854253605275a154a143814081425182a0215075a853a891a851a850a8519895a354a3718387a184a1a981a38193814381a0818031)) = box17503_11_gram859_run0 := by decide +kernel

private def box17503_11_gram859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram859_run0.bind (run row17503Orientation.signs 8 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a2854253605275a154a143814081425182a0215075a853a891a851a850a8519895a354a37183))).map Grid.toRows)
private def box17503_11_gram859_run8 : Option (Grid 11) := box17503_11_gram859_run8Rows.map Grid.ofRows
private theorem box17503_11_gram859_run8_eq : (box17503_11_gram859_run0.bind (run row17503Orientation.signs 8 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a2854253605275a154a143814081425182a0215075a853a891a851a850a8519895a354a37183)) = box17503_11_gram859_run8 := by decide +kernel

private def box17503_11_gram859_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram859_run8.bind (run row17503Orientation.signs 8 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a2854253605275a154a143814081425182a0215075a8))).map Grid.toRows)
private def box17503_11_gram859_run16 : Option (Grid 11) := box17503_11_gram859_run16Rows.map Grid.ofRows
private theorem box17503_11_gram859_run16_eq : (box17503_11_gram859_run8.bind (run row17503Orientation.signs 8 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a2854253605275a154a143814081425182a0215075a8)) = box17503_11_gram859_run16 := by decide +kernel

private def box17503_11_gram859_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram859_run16.bind (run row17503Orientation.signs 8 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a28542536052))).map Grid.toRows)
private def box17503_11_gram859_run24 : Option (Grid 11) := box17503_11_gram859_run24Rows.map Grid.ofRows
private theorem box17503_11_gram859_run24_eq : (box17503_11_gram859_run16.bind (run row17503Orientation.signs 8 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a28542536052)) = box17503_11_gram859_run24 := by decide +kernel

private def box17503_11_gram859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram859_run24.bind (run row17503Orientation.signs 8 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a1))).map Grid.toRows)
private def box17503_11_gram859_run32 : Option (Grid 11) := box17503_11_gram859_run32Rows.map Grid.ofRows
private theorem box17503_11_gram859_run32_eq : (box17503_11_gram859_run24.bind (run row17503Orientation.signs 8 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a1)) = box17503_11_gram859_run32 := by decide +kernel

private def box17503_11_gram859_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram859_run32.bind (run row17503Orientation.signs 8 0x2175219451a29172976292a172a142a1a271))).map Grid.toRows)
private def box17503_11_gram859_run40 : Option (Grid 11) := box17503_11_gram859_run40Rows.map Grid.ofRows
private theorem box17503_11_gram859_run40_eq : (box17503_11_gram859_run32.bind (run row17503Orientation.signs 8 0x2175219451a29172976292a172a142a1a271)) = box17503_11_gram859_run40 := by decide +kernel

private def box17503_11_gram859_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram859_run40.bind (run row17503Orientation.signs 1 0x2175))).map Grid.toRows)
private def box17503_11_gram859_run48 : Option (Grid 11) := box17503_11_gram859_run48Rows.map Grid.ofRows
private theorem box17503_11_gram859_run48_eq : (box17503_11_gram859_run40.bind (run row17503Orientation.signs 1 0x2175)) = box17503_11_gram859_run48 := by decide +kernel

private theorem box17503_11_gram859_run : box17503_11_gram857_right.bind (run row17503Orientation.signs 49 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a2854253605275a154a143814081425182a0215075a853a891a851a850a8519895a354a3718387a184a1a981a38193814381a0818031) = box17503_11_gram859_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a2854253605275a154a143814081425182a0215075a853a891a851a850a8519895a354a3718387a184a1a981a38193814381a0818031 box17503_11_gram859_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a2854253605275a154a143814081425182a0215075a853a891a851a850a8519895a354a37183 box17503_11_gram859_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a2854253605275a154a143814081425182a0215075a8 box17503_11_gram859_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a28542536052 box17503_11_gram859_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a1 box17503_11_gram859_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x2175219451a29172976292a172a142a1a271 box17503_11_gram859_run40_eq (box17503_11_gram859_run48_eq))))))

def box17503_11_gram859 : Tree 11 := .close 49 0x2175219451a29172976292a172a142a1a27172612180824061204296a285619492a182a021a0648042804250a2854253605275a154a143814081425182a0215075a853a891a851a850a8519895a354a3718387a184a1a981a38193814381a0818031
private theorem box17503_11_gram859_checked : box17503_11_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram857_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram859_run (by decide +kernel)

def box17503_11_gram857 : Tree 11 := .split 8 0xa980a04154a1408153a891a884a1a381 1 8 (114613570270901) box17503_11_gram858 box17503_11_gram859
private theorem box17503_11_gram857_checked : box17503_11_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram853_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram857_run box17503_11_gram857_left_eq box17503_11_gram857_right_eq box17503_11_gram858_checked box17503_11_gram859_checked

def box17503_11_gram853 : Tree 11 := .split 3 0x9081903191a4 8 10 (-136994537865101) box17503_11_gram854 box17503_11_gram857
private theorem box17503_11_gram853_checked : box17503_11_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram845_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram853_run box17503_11_gram853_left_eq box17503_11_gram853_right_eq box17503_11_gram854_checked box17503_11_gram857_checked

def box17503_11_gram845 : Tree 11 := .split 3 0x903193818031 1 10 (136994537865100) box17503_11_gram846 box17503_11_gram853
private theorem box17503_11_gram845_checked : box17503_11_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram844_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram845_run box17503_11_gram845_left_eq box17503_11_gram845_right_eq box17503_11_gram846_checked box17503_11_gram853_checked

private def box17503_11_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram844_right.bind (run row17503Orientation.signs 6 0x9081903175a891a893818031))).map Grid.toRows)
private def box17503_11_gram860_run0 : Option (Grid 11) := box17503_11_gram860_run0Rows.map Grid.ofRows
private theorem box17503_11_gram860_run0_eq : (box17503_11_gram844_right.bind (run row17503Orientation.signs 6 0x9081903175a891a893818031)) = box17503_11_gram860_run0 := by decide +kernel

private theorem box17503_11_gram860_run : box17503_11_gram844_right.bind (run row17503Orientation.signs 6 0x9081903175a891a893818031) = box17503_11_gram860_run0 :=
  box17503_11_gram860_run0_eq

private def box17503_11_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram860_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram860_left : Option (Grid 11) := box17503_11_gram860_leftRows.map Grid.ofRows
private theorem box17503_11_gram860_left_eq : splitChild? row17503Orientation.signs box17503_11_gram860_run0 0 0 1 10 (136994537865100) false = box17503_11_gram860_left := by decide +kernel

private def box17503_11_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram860_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram860_right : Option (Grid 11) := box17503_11_gram860_rightRows.map Grid.ofRows
private theorem box17503_11_gram860_right_eq : splitChild? row17503Orientation.signs box17503_11_gram860_run0 0 0 1 10 (136994537865100) true = box17503_11_gram860_right := by decide +kernel

private def box17503_11_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram860_left.bind (run row17503Orientation.signs 6 0x40314381a371718387a184a1))).map Grid.toRows)
private def box17503_11_gram861_run0 : Option (Grid 11) := box17503_11_gram861_run0Rows.map Grid.ofRows
private theorem box17503_11_gram861_run0_eq : (box17503_11_gram860_left.bind (run row17503Orientation.signs 6 0x40314381a371718387a184a1)) = box17503_11_gram861_run0 := by decide +kernel

private theorem box17503_11_gram861_run : box17503_11_gram860_left.bind (run row17503Orientation.signs 6 0x40314381a371718387a184a1) = box17503_11_gram861_run0 :=
  box17503_11_gram861_run0_eq

private def box17503_11_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram861_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram861_left : Option (Grid 11) := box17503_11_gram861_leftRows.map Grid.ofRows
private theorem box17503_11_gram861_left_eq : splitChild? row17503Orientation.signs box17503_11_gram861_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram861_left := by decide +kernel

private def box17503_11_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram861_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram861_right : Option (Grid 11) := box17503_11_gram861_rightRows.map Grid.ofRows
private theorem box17503_11_gram861_right_eq : splitChild? row17503Orientation.signs box17503_11_gram861_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram861_right := by decide +kernel

private def box17503_11_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram861_left.bind (run row17503Orientation.signs 8 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a18671657151986194504375a154a1403164a961a995a853a8519895a397a193814381a371a941703153a891a851a8718387a184a1))).map Grid.toRows)
private def box17503_11_gram862_run0 : Option (Grid 11) := box17503_11_gram862_run0Rows.map Grid.ofRows
private theorem box17503_11_gram862_run0_eq : (box17503_11_gram861_left.bind (run row17503Orientation.signs 8 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a18671657151986194504375a154a1403164a961a995a853a8519895a397a193814381a371a941703153a891a851a8718387a184a1)) = box17503_11_gram862_run0 := by decide +kernel

private def box17503_11_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram862_run0.bind (run row17503Orientation.signs 8 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a18671657151986194504375a154a1403164a961a995a853a8519895a397a193814381a371))).map Grid.toRows)
private def box17503_11_gram862_run8 : Option (Grid 11) := box17503_11_gram862_run8Rows.map Grid.ofRows
private theorem box17503_11_gram862_run8_eq : (box17503_11_gram862_run0.bind (run row17503Orientation.signs 8 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a18671657151986194504375a154a1403164a961a995a853a8519895a397a193814381a371)) = box17503_11_gram862_run8 := by decide +kernel

private def box17503_11_gram862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram862_run8.bind (run row17503Orientation.signs 8 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a18671657151986194504375a154a1403164a961a9))).map Grid.toRows)
private def box17503_11_gram862_run16 : Option (Grid 11) := box17503_11_gram862_run16Rows.map Grid.ofRows
private theorem box17503_11_gram862_run16_eq : (box17503_11_gram862_run8.bind (run row17503Orientation.signs 8 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a18671657151986194504375a154a1403164a961a9)) = box17503_11_gram862_run16 := by decide +kernel

private def box17503_11_gram862_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram862_run16.bind (run row17503Orientation.signs 8 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a186716571))).map Grid.toRows)
private def box17503_11_gram862_run24 : Option (Grid 11) := box17503_11_gram862_run24Rows.map Grid.ofRows
private theorem box17503_11_gram862_run24_eq : (box17503_11_gram862_run16.bind (run row17503Orientation.signs 8 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a186716571)) = box17503_11_gram862_run24 := by decide +kernel

private def box17503_11_gram862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram862_run24.bind (run row17503Orientation.signs 8 0x9076608460526571869061205098907661946052657164806120619460526571))).map Grid.toRows)
private def box17503_11_gram862_run32 : Option (Grid 11) := box17503_11_gram862_run32Rows.map Grid.ofRows
private theorem box17503_11_gram862_run32_eq : (box17503_11_gram862_run24.bind (run row17503Orientation.signs 8 0x9076608460526571869061205098907661946052657164806120619460526571)) = box17503_11_gram862_run32 := by decide +kernel

private def box17503_11_gram862_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram862_run32.bind (run row17503Orientation.signs 8 0x90766084605265718690612050989076))).map Grid.toRows)
private def box17503_11_gram862_run40 : Option (Grid 11) := box17503_11_gram862_run40Rows.map Grid.ofRows
private theorem box17503_11_gram862_run40_eq : (box17503_11_gram862_run32.bind (run row17503Orientation.signs 8 0x90766084605265718690612050989076)) = box17503_11_gram862_run40 := by decide +kernel

private theorem box17503_11_gram862_run : box17503_11_gram861_left.bind (run row17503Orientation.signs 48 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a18671657151986194504375a154a1403164a961a995a853a8519895a397a193814381a371a941703153a891a851a8718387a184a1) = box17503_11_gram862_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a18671657151986194504375a154a1403164a961a995a853a8519895a397a193814381a371a941703153a891a851a8718387a184a1 box17503_11_gram862_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a18671657151986194504375a154a1403164a961a995a853a8519895a397a193814381a371 box17503_11_gram862_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a18671657151986194504375a154a1403164a961a9 box17503_11_gram862_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a186716571 box17503_11_gram862_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x9076608460526571869061205098907661946052657164806120619460526571 box17503_11_gram862_run32_eq (box17503_11_gram862_run40_eq)))))

def box17503_11_gram862 : Tree 11 := .close 48 0x9076608460526571869061205098907661946052657164806120619460526571648061205043605275a154a18671657151986194504375a154a1403164a961a995a853a8519895a397a193814381a371a941703153a891a851a8718387a184a1
private theorem box17503_11_gram862_checked : box17503_11_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram861_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram862_run (by decide +kernel)

private def box17503_11_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram861_right.bind (run row17503Orientation.signs 5 0x504354a1a94153a851a8))).map Grid.toRows)
private def box17503_11_gram863_run0 : Option (Grid 11) := box17503_11_gram863_run0Rows.map Grid.ofRows
private theorem box17503_11_gram863_run0_eq : (box17503_11_gram861_right.bind (run row17503Orientation.signs 5 0x504354a1a94153a851a8)) = box17503_11_gram863_run0 := by decide +kernel

private theorem box17503_11_gram863_run : box17503_11_gram861_right.bind (run row17503Orientation.signs 5 0x504354a1a94153a851a8) = box17503_11_gram863_run0 :=
  box17503_11_gram863_run0_eq

private def box17503_11_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram863_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram863_left : Option (Grid 11) := box17503_11_gram863_leftRows.map Grid.ofRows
private theorem box17503_11_gram863_left_eq : splitChild? row17503Orientation.signs box17503_11_gram863_run0 0 0 1 8 (138831440114157) false = box17503_11_gram863_left := by decide +kernel

private def box17503_11_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram863_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram863_right : Option (Grid 11) := box17503_11_gram863_rightRows.map Grid.ofRows
private theorem box17503_11_gram863_right_eq : splitChild? row17503Orientation.signs box17503_11_gram863_run0 0 0 1 8 (138831440114157) true = box17503_11_gram863_right := by decide +kernel

private def box17503_11_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram863_left.bind (run row17503Orientation.signs 8 0x312032a8217682a561947183a271648091806120729687a59052605292a1a94175219180729665929762905292a172512180a28582a021a0a28582a050a897a175a1a0814081a03151a85198954384a1a381938143818031))).map Grid.toRows)
private def box17503_11_gram864_run0 : Option (Grid 11) := box17503_11_gram864_run0Rows.map Grid.ofRows
private theorem box17503_11_gram864_run0_eq : (box17503_11_gram863_left.bind (run row17503Orientation.signs 8 0x312032a8217682a561947183a271648091806120729687a59052605292a1a94175219180729665929762905292a172512180a28582a021a0a28582a050a897a175a1a0814081a03151a85198954384a1a381938143818031)) = box17503_11_gram864_run0 := by decide +kernel

private def box17503_11_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram864_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a561947183a271648091806120729687a59052605292a1a94175219180729665929762905292a172512180a28582a021a0a28582a050a897a175a1a0814081a031))).map Grid.toRows)
private def box17503_11_gram864_run8 : Option (Grid 11) := box17503_11_gram864_run8Rows.map Grid.ofRows
private theorem box17503_11_gram864_run8_eq : (box17503_11_gram864_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a561947183a271648091806120729687a59052605292a1a94175219180729665929762905292a172512180a28582a021a0a28582a050a897a175a1a0814081a031)) = box17503_11_gram864_run8 := by decide +kernel

private def box17503_11_gram864_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram864_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a561947183a271648091806120729687a59052605292a1a94175219180729665929762905292a172512180a28582a021a0))).map Grid.toRows)
private def box17503_11_gram864_run16 : Option (Grid 11) := box17503_11_gram864_run16Rows.map Grid.ofRows
private theorem box17503_11_gram864_run16_eq : (box17503_11_gram864_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a561947183a271648091806120729687a59052605292a1a94175219180729665929762905292a172512180a28582a021a0)) = box17503_11_gram864_run16 := by decide +kernel

private def box17503_11_gram864_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram864_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a561947183a271648091806120729687a59052605292a1a9417521918072966592))).map Grid.toRows)
private def box17503_11_gram864_run24 : Option (Grid 11) := box17503_11_gram864_run24Rows.map Grid.ofRows
private theorem box17503_11_gram864_run24_eq : (box17503_11_gram864_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a561947183a271648091806120729687a59052605292a1a9417521918072966592)) = box17503_11_gram864_run24 := by decide +kernel

private def box17503_11_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram864_run24.bind (run row17503Orientation.signs 8 0x312032a8217682a561947183a271648091806120729687a5))).map Grid.toRows)
private def box17503_11_gram864_run32 : Option (Grid 11) := box17503_11_gram864_run32Rows.map Grid.ofRows
private theorem box17503_11_gram864_run32_eq : (box17503_11_gram864_run24.bind (run row17503Orientation.signs 8 0x312032a8217682a561947183a271648091806120729687a5)) = box17503_11_gram864_run32 := by decide +kernel

private def box17503_11_gram864_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram864_run32.bind (run row17503Orientation.signs 4 0x312032a8217682a5))).map Grid.toRows)
private def box17503_11_gram864_run40 : Option (Grid 11) := box17503_11_gram864_run40Rows.map Grid.ofRows
private theorem box17503_11_gram864_run40_eq : (box17503_11_gram864_run32.bind (run row17503Orientation.signs 4 0x312032a8217682a5)) = box17503_11_gram864_run40 := by decide +kernel

private theorem box17503_11_gram864_run : box17503_11_gram863_left.bind (run row17503Orientation.signs 44 0x312032a8217682a561947183a271648091806120729687a59052605292a1a94175219180729665929762905292a172512180a28582a021a0a28582a050a897a175a1a0814081a03151a85198954384a1a381938143818031) = box17503_11_gram864_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x312032a8217682a561947183a271648091806120729687a59052605292a1a94175219180729665929762905292a172512180a28582a021a0a28582a050a897a175a1a0814081a03151a85198954384a1a381938143818031 box17503_11_gram864_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x312032a8217682a561947183a271648091806120729687a59052605292a1a94175219180729665929762905292a172512180a28582a021a0a28582a050a897a175a1a0814081a031 box17503_11_gram864_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a8217682a561947183a271648091806120729687a59052605292a1a94175219180729665929762905292a172512180a28582a021a0 box17503_11_gram864_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a8217682a561947183a271648091806120729687a59052605292a1a9417521918072966592 box17503_11_gram864_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a8217682a561947183a271648091806120729687a5 box17503_11_gram864_run32_eq (box17503_11_gram864_run40_eq)))))

def box17503_11_gram864 : Tree 11 := .close 44 0x312032a8217682a561947183a271648091806120729687a59052605292a1a94175219180729665929762905292a172512180a28582a021a0a28582a050a897a175a1a0814081a03151a85198954384a1a381938143818031
private theorem box17503_11_gram864_checked : box17503_11_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram863_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram864_run (by decide +kernel)

private def box17503_11_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram863_right.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a851989543605297a154a14381a9417031849053a891a851a850a85198a09895a3718387a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_11_gram865_run0 : Option (Grid 11) := box17503_11_gram865_run0Rows.map Grid.ofRows
private theorem box17503_11_gram865_run0_eq : (box17503_11_gram863_right.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a851989543605297a154a14381a9417031849053a891a851a850a85198a09895a3718387a1a981a3819381a08190818031)) = box17503_11_gram865_run0 := by decide +kernel

private def box17503_11_gram865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram865_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a851989543605297a154a14381a9417031849053a891a851a850a85198a09895a3))).map Grid.toRows)
private def box17503_11_gram865_run8 : Option (Grid 11) := box17503_11_gram865_run8Rows.map Grid.ofRows
private theorem box17503_11_gram865_run8_eq : (box17503_11_gram865_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a851989543605297a154a14381a9417031849053a891a851a850a85198a09895a3)) = box17503_11_gram865_run8 := by decide +kernel

private def box17503_11_gram865_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram865_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a851989543605297a154a14381a9417031))).map Grid.toRows)
private def box17503_11_gram865_run16 : Option (Grid 11) := box17503_11_gram865_run16Rows.map Grid.ofRows
private theorem box17503_11_gram865_run16_eq : (box17503_11_gram865_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a851989543605297a154a14381a9417031)) = box17503_11_gram865_run16 := by decide +kernel

private def box17503_11_gram865_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram865_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a8))).map Grid.toRows)
private def box17503_11_gram865_run24 : Option (Grid 11) := box17503_11_gram865_run24Rows.map Grid.ofRows
private theorem box17503_11_gram865_run24_eq : (box17503_11_gram865_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a8)) = box17503_11_gram865_run24 := by decide +kernel

private def box17503_11_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram865_run24.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509892769076))).map Grid.toRows)
private def box17503_11_gram865_run32 : Option (Grid 11) := box17503_11_gram865_run32Rows.map Grid.ofRows
private theorem box17503_11_gram865_run32_eq : (box17503_11_gram865_run24.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509892769076)) = box17503_11_gram865_run32 := by decide +kernel

private def box17503_11_gram865_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram865_run32.bind (run row17503Orientation.signs 4 0x9062605292a16081))).map Grid.toRows)
private def box17503_11_gram865_run40 : Option (Grid 11) := box17503_11_gram865_run40Rows.map Grid.ofRows
private theorem box17503_11_gram865_run40_eq : (box17503_11_gram865_run32.bind (run row17503Orientation.signs 4 0x9062605292a16081)) = box17503_11_gram865_run40 := by decide +kernel

private theorem box17503_11_gram865_run : box17503_11_gram863_right.bind (run row17503Orientation.signs 44 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a851989543605297a154a14381a9417031849053a891a851a850a85198a09895a3718387a1a981a3819381a08190818031) = box17503_11_gram865_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a851989543605297a154a14381a9417031849053a891a851a850a85198a09895a3718387a1a981a3819381a08190818031 box17503_11_gram865_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a851989543605297a154a14381a9417031849053a891a851a850a85198a09895a3 box17503_11_gram865_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a851989543605297a154a14381a9417031 box17503_11_gram865_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a8 box17503_11_gram865_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x9062605292a160816571a251869021506120509892769076 box17503_11_gram865_run32_eq (box17503_11_gram865_run40_eq)))))

def box17503_11_gram865 : Tree 11 := .close 44 0x9062605292a160816571a251869021506120509892769076605265717251619475a1612064a995a851989543605297a154a14381a9417031849053a891a851a850a85198a09895a3718387a1a981a3819381a08190818031
private theorem box17503_11_gram865_checked : box17503_11_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram863_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram865_run (by decide +kernel)

def box17503_11_gram863 : Tree 11 := .split 5 0x504354a1a94153a851a8 1 8 (138831440114157) box17503_11_gram864 box17503_11_gram865
private theorem box17503_11_gram863_checked : box17503_11_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram861_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram863_run box17503_11_gram863_left_eq box17503_11_gram863_right_eq box17503_11_gram864_checked box17503_11_gram865_checked

def box17503_11_gram861 : Tree 11 := .split 6 0x40314381a371718387a184a1 8 10 (-136994537865101) box17503_11_gram862 box17503_11_gram863
private theorem box17503_11_gram861_checked : box17503_11_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram860_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram861_run box17503_11_gram861_left_eq box17503_11_gram861_right_eq box17503_11_gram862_checked box17503_11_gram863_checked

private def box17503_11_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram860_right.bind (run row17503Orientation.signs 8 0x75a15198619464a995a393819081a371a94153a891a891a4718387a184a1a371))).map Grid.toRows)
private def box17503_11_gram866_run0 : Option (Grid 11) := box17503_11_gram866_run0Rows.map Grid.ofRows
private theorem box17503_11_gram866_run0_eq : (box17503_11_gram860_right.bind (run row17503Orientation.signs 8 0x75a15198619464a995a393819081a371a94153a891a891a4718387a184a1a371)) = box17503_11_gram866_run0 := by decide +kernel

private def box17503_11_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram866_run0.bind (run row17503Orientation.signs 8 0x75a15198619464a995a393819081a371))).map Grid.toRows)
private def box17503_11_gram866_run8 : Option (Grid 11) := box17503_11_gram866_run8Rows.map Grid.ofRows
private theorem box17503_11_gram866_run8_eq : (box17503_11_gram866_run0.bind (run row17503Orientation.signs 8 0x75a15198619464a995a393819081a371)) = box17503_11_gram866_run8 := by decide +kernel

private theorem box17503_11_gram866_run : box17503_11_gram860_right.bind (run row17503Orientation.signs 16 0x75a15198619464a995a393819081a371a94153a891a891a4718387a184a1a371) = box17503_11_gram866_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x75a15198619464a995a393819081a371a94153a891a891a4718387a184a1a371 box17503_11_gram866_run0_eq (box17503_11_gram866_run8_eq)

private def box17503_11_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram866_run8 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram866_left : Option (Grid 11) := box17503_11_gram866_leftRows.map Grid.ofRows
private theorem box17503_11_gram866_left_eq : splitChild? row17503Orientation.signs box17503_11_gram866_run8 0 0 8 10 (-136994537865101) false = box17503_11_gram866_left := by decide +kernel

private def box17503_11_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram866_run8 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram866_right : Option (Grid 11) := box17503_11_gram866_rightRows.map Grid.ofRows
private theorem box17503_11_gram866_right_eq : splitChild? row17503Orientation.signs box17503_11_gram866_run8 0 0 8 10 (-136994537865101) true = box17503_11_gram866_right := by decide +kernel

private def box17503_11_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram866_left.bind (run row17503Orientation.signs 8 0x605265a150a1a6916081a061a6416480618086306130631063a9a69761946084605297a140a1849186716571a94164a961a991a851a850a8a098718387a184a150a1a981a081))).map Grid.toRows)
private def box17503_11_gram867_run0 : Option (Grid 11) := box17503_11_gram867_run0Rows.map Grid.ofRows
private theorem box17503_11_gram867_run0_eq : (box17503_11_gram866_left.bind (run row17503Orientation.signs 8 0x605265a150a1a6916081a061a6416480618086306130631063a9a69761946084605297a140a1849186716571a94164a961a991a851a850a8a098718387a184a150a1a981a081)) = box17503_11_gram867_run0 := by decide +kernel

private def box17503_11_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram867_run0.bind (run row17503Orientation.signs 8 0x605265a150a1a6916081a061a6416480618086306130631063a9a69761946084605297a140a1849186716571a94164a961a991a851a8))).map Grid.toRows)
private def box17503_11_gram867_run8 : Option (Grid 11) := box17503_11_gram867_run8Rows.map Grid.ofRows
private theorem box17503_11_gram867_run8_eq : (box17503_11_gram867_run0.bind (run row17503Orientation.signs 8 0x605265a150a1a6916081a061a6416480618086306130631063a9a69761946084605297a140a1849186716571a94164a961a991a851a8)) = box17503_11_gram867_run8 := by decide +kernel

private def box17503_11_gram867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram867_run8.bind (run row17503Orientation.signs 8 0x605265a150a1a6916081a061a6416480618086306130631063a9a69761946084605297a140a1))).map Grid.toRows)
private def box17503_11_gram867_run16 : Option (Grid 11) := box17503_11_gram867_run16Rows.map Grid.ofRows
private theorem box17503_11_gram867_run16_eq : (box17503_11_gram867_run8.bind (run row17503Orientation.signs 8 0x605265a150a1a6916081a061a6416480618086306130631063a9a69761946084605297a140a1)) = box17503_11_gram867_run16 := by decide +kernel

private def box17503_11_gram867_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram867_run16.bind (run row17503Orientation.signs 8 0x605265a150a1a6916081a061a6416480618086306130))).map Grid.toRows)
private def box17503_11_gram867_run24 : Option (Grid 11) := box17503_11_gram867_run24Rows.map Grid.ofRows
private theorem box17503_11_gram867_run24_eq : (box17503_11_gram867_run16.bind (run row17503Orientation.signs 8 0x605265a150a1a6916081a061a6416480618086306130)) = box17503_11_gram867_run24 := by decide +kernel

private def box17503_11_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram867_run24.bind (run row17503Orientation.signs 3 0x605265a150a1))).map Grid.toRows)
private def box17503_11_gram867_run32 : Option (Grid 11) := box17503_11_gram867_run32Rows.map Grid.ofRows
private theorem box17503_11_gram867_run32_eq : (box17503_11_gram867_run24.bind (run row17503Orientation.signs 3 0x605265a150a1)) = box17503_11_gram867_run32 := by decide +kernel

private theorem box17503_11_gram867_run : box17503_11_gram866_left.bind (run row17503Orientation.signs 35 0x605265a150a1a6916081a061a6416480618086306130631063a9a69761946084605297a140a1849186716571a94164a961a991a851a850a8a098718387a184a150a1a981a081) = box17503_11_gram867_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x605265a150a1a6916081a061a6416480618086306130631063a9a69761946084605297a140a1849186716571a94164a961a991a851a850a8a098718387a184a150a1a981a081 box17503_11_gram867_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x605265a150a1a6916081a061a6416480618086306130631063a9a69761946084605297a140a1849186716571a94164a961a991a851a8 box17503_11_gram867_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x605265a150a1a6916081a061a6416480618086306130631063a9a69761946084605297a140a1 box17503_11_gram867_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x605265a150a1a6916081a061a6416480618086306130 box17503_11_gram867_run24_eq (box17503_11_gram867_run32_eq))))

def box17503_11_gram867 : Tree 11 := .close 35 0x605265a150a1a6916081a061a6416480618086306130631063a9a69761946084605297a140a1849186716571a94164a961a991a851a850a8a098718387a184a150a1a981a081
private theorem box17503_11_gram867_checked : box17503_11_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram866_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram867_run (by decide +kernel)

private def box17503_11_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram866_right.bind (run row17503Orientation.signs 3 0x849054a195a8))).map Grid.toRows)
private def box17503_11_gram868_run0 : Option (Grid 11) := box17503_11_gram868_run0Rows.map Grid.ofRows
private theorem box17503_11_gram868_run0_eq : (box17503_11_gram866_right.bind (run row17503Orientation.signs 3 0x849054a195a8)) = box17503_11_gram868_run0 := by decide +kernel

private theorem box17503_11_gram868_run : box17503_11_gram866_right.bind (run row17503Orientation.signs 3 0x849054a195a8) = box17503_11_gram868_run0 :=
  box17503_11_gram868_run0_eq

private def box17503_11_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram868_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram868_left : Option (Grid 11) := box17503_11_gram868_leftRows.map Grid.ofRows
private theorem box17503_11_gram868_left_eq : splitChild? row17503Orientation.signs box17503_11_gram868_run0 0 0 1 8 (138831440114157) false = box17503_11_gram868_left := by decide +kernel

private def box17503_11_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram868_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram868_right : Option (Grid 11) := box17503_11_gram868_rightRows.map Grid.ofRows
private theorem box17503_11_gram868_right_eq : splitChild? row17503Orientation.signs box17503_11_gram868_run0 0 0 1 8 (138831440114157) true = box17503_11_gram868_right := by decide +kernel

private def box17503_11_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram868_left.bind (run row17503Orientation.signs 8 0x4096609440939062605292a143816571a2516480612061946084605275a1408184906480215050a85198a098504384a193814381a0819081408186718031))).map Grid.toRows)
private def box17503_11_gram869_run0 : Option (Grid 11) := box17503_11_gram869_run0Rows.map Grid.ofRows
private theorem box17503_11_gram869_run0_eq : (box17503_11_gram868_left.bind (run row17503Orientation.signs 8 0x4096609440939062605292a143816571a2516480612061946084605275a1408184906480215050a85198a098504384a193814381a0819081408186718031)) = box17503_11_gram869_run0 := by decide +kernel

private def box17503_11_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram869_run0.bind (run row17503Orientation.signs 8 0x4096609440939062605292a143816571a2516480612061946084605275a1408184906480215050a85198a0985043))).map Grid.toRows)
private def box17503_11_gram869_run8 : Option (Grid 11) := box17503_11_gram869_run8Rows.map Grid.ofRows
private theorem box17503_11_gram869_run8_eq : (box17503_11_gram869_run0.bind (run row17503Orientation.signs 8 0x4096609440939062605292a143816571a2516480612061946084605275a1408184906480215050a85198a0985043)) = box17503_11_gram869_run8 := by decide +kernel

private def box17503_11_gram869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram869_run8.bind (run row17503Orientation.signs 8 0x4096609440939062605292a143816571a2516480612061946084605275a1))).map Grid.toRows)
private def box17503_11_gram869_run16 : Option (Grid 11) := box17503_11_gram869_run16Rows.map Grid.ofRows
private theorem box17503_11_gram869_run16_eq : (box17503_11_gram869_run8.bind (run row17503Orientation.signs 8 0x4096609440939062605292a143816571a2516480612061946084605275a1)) = box17503_11_gram869_run16 := by decide +kernel

private def box17503_11_gram869_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram869_run16.bind (run row17503Orientation.signs 7 0x4096609440939062605292a14381))).map Grid.toRows)
private def box17503_11_gram869_run24 : Option (Grid 11) := box17503_11_gram869_run24Rows.map Grid.ofRows
private theorem box17503_11_gram869_run24_eq : (box17503_11_gram869_run16.bind (run row17503Orientation.signs 7 0x4096609440939062605292a14381)) = box17503_11_gram869_run24 := by decide +kernel

private theorem box17503_11_gram869_run : box17503_11_gram868_left.bind (run row17503Orientation.signs 31 0x4096609440939062605292a143816571a2516480612061946084605275a1408184906480215050a85198a098504384a193814381a0819081408186718031) = box17503_11_gram869_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x4096609440939062605292a143816571a2516480612061946084605275a1408184906480215050a85198a098504384a193814381a0819081408186718031 box17503_11_gram869_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x4096609440939062605292a143816571a2516480612061946084605275a1408184906480215050a85198a0985043 box17503_11_gram869_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x4096609440939062605292a143816571a2516480612061946084605275a1 box17503_11_gram869_run16_eq (box17503_11_gram869_run24_eq)))

def box17503_11_gram869 : Tree 11 := .close 31 0x4096609440939062605292a143816571a2516480612061946084605275a1408184906480215050a85198a098504384a193814381a0819081408186718031
private theorem box17503_11_gram869_checked : box17503_11_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram868_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram869_run (by decide +kernel)

private def box17503_11_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram868_right.bind (run row17503Orientation.signs 8 0x209692769076608492a3a253605297a140a18491938186716571a2517251a9417031215053a891a861a851a850a85198a098718387a184a150a1a381a08190818031))).map Grid.toRows)
private def box17503_11_gram870_run0 : Option (Grid 11) := box17503_11_gram870_run0Rows.map Grid.ofRows
private theorem box17503_11_gram870_run0_eq : (box17503_11_gram868_right.bind (run row17503Orientation.signs 8 0x209692769076608492a3a253605297a140a18491938186716571a2517251a9417031215053a891a861a851a850a85198a098718387a184a150a1a381a08190818031)) = box17503_11_gram870_run0 := by decide +kernel

private def box17503_11_gram870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram870_run0.bind (run row17503Orientation.signs 8 0x209692769076608492a3a253605297a140a18491938186716571a2517251a9417031215053a891a861a851a850a85198a098))).map Grid.toRows)
private def box17503_11_gram870_run8 : Option (Grid 11) := box17503_11_gram870_run8Rows.map Grid.ofRows
private theorem box17503_11_gram870_run8_eq : (box17503_11_gram870_run0.bind (run row17503Orientation.signs 8 0x209692769076608492a3a253605297a140a18491938186716571a2517251a9417031215053a891a861a851a850a85198a098)) = box17503_11_gram870_run8 := by decide +kernel

private def box17503_11_gram870_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram870_run8.bind (run row17503Orientation.signs 8 0x209692769076608492a3a253605297a140a18491938186716571a2517251a9417031))).map Grid.toRows)
private def box17503_11_gram870_run16 : Option (Grid 11) := box17503_11_gram870_run16Rows.map Grid.ofRows
private theorem box17503_11_gram870_run16_eq : (box17503_11_gram870_run8.bind (run row17503Orientation.signs 8 0x209692769076608492a3a253605297a140a18491938186716571a2517251a9417031)) = box17503_11_gram870_run16 := by decide +kernel

private def box17503_11_gram870_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram870_run16.bind (run row17503Orientation.signs 8 0x209692769076608492a3a253605297a140a1))).map Grid.toRows)
private def box17503_11_gram870_run24 : Option (Grid 11) := box17503_11_gram870_run24Rows.map Grid.ofRows
private theorem box17503_11_gram870_run24_eq : (box17503_11_gram870_run16.bind (run row17503Orientation.signs 8 0x209692769076608492a3a253605297a140a1)) = box17503_11_gram870_run24 := by decide +kernel

private def box17503_11_gram870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram870_run24.bind (run row17503Orientation.signs 1 0x2096))).map Grid.toRows)
private def box17503_11_gram870_run32 : Option (Grid 11) := box17503_11_gram870_run32Rows.map Grid.ofRows
private theorem box17503_11_gram870_run32_eq : (box17503_11_gram870_run24.bind (run row17503Orientation.signs 1 0x2096)) = box17503_11_gram870_run32 := by decide +kernel

private theorem box17503_11_gram870_run : box17503_11_gram868_right.bind (run row17503Orientation.signs 33 0x209692769076608492a3a253605297a140a18491938186716571a2517251a9417031215053a891a861a851a850a85198a098718387a184a150a1a381a08190818031) = box17503_11_gram870_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x209692769076608492a3a253605297a140a18491938186716571a2517251a9417031215053a891a861a851a850a85198a098718387a184a150a1a381a08190818031 box17503_11_gram870_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x209692769076608492a3a253605297a140a18491938186716571a2517251a9417031215053a891a861a851a850a85198a098 box17503_11_gram870_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x209692769076608492a3a253605297a140a18491938186716571a2517251a9417031 box17503_11_gram870_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x209692769076608492a3a253605297a140a1 box17503_11_gram870_run24_eq (box17503_11_gram870_run32_eq))))

def box17503_11_gram870 : Tree 11 := .close 33 0x209692769076608492a3a253605297a140a18491938186716571a2517251a9417031215053a891a861a851a850a85198a098718387a184a150a1a381a08190818031
private theorem box17503_11_gram870_checked : box17503_11_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram868_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram870_run (by decide +kernel)

def box17503_11_gram868 : Tree 11 := .split 3 0x849054a195a8 1 8 (138831440114157) box17503_11_gram869 box17503_11_gram870
private theorem box17503_11_gram868_checked : box17503_11_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram866_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram868_run box17503_11_gram868_left_eq box17503_11_gram868_right_eq box17503_11_gram869_checked box17503_11_gram870_checked

def box17503_11_gram866 : Tree 11 := .split 16 0x75a15198619464a995a393819081a371a94153a891a891a4718387a184a1a371 8 10 (-136994537865101) box17503_11_gram867 box17503_11_gram868
private theorem box17503_11_gram866_checked : box17503_11_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram860_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram866_run box17503_11_gram866_left_eq box17503_11_gram866_right_eq box17503_11_gram867_checked box17503_11_gram868_checked

def box17503_11_gram860 : Tree 11 := .split 6 0x9081903175a891a893818031 1 10 (136994537865100) box17503_11_gram861 box17503_11_gram866
private theorem box17503_11_gram860_checked : box17503_11_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram844_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram860_run box17503_11_gram860_left_eq box17503_11_gram860_right_eq box17503_11_gram861_checked box17503_11_gram866_checked

def box17503_11_gram844 : Tree 11 := .split 3 0x91a891a451a4 1 8 (126722505192529) box17503_11_gram845 box17503_11_gram860
theorem box17503_11_gram844_checked : box17503_11_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram816_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram844_run box17503_11_gram844_left_eq box17503_11_gram844_right_eq box17503_11_gram845_checked box17503_11_gram860_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
