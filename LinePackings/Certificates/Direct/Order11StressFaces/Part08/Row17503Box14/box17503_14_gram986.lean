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
private def box17503_14_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram985_left.bind (run row17503Orientation.signs 3 0xa04140818031))).map Grid.toRows)
private def box17503_14_gram986_run0 : Option (Grid 11) := box17503_14_gram986_run0Rows.map Grid.ofRows
private theorem box17503_14_gram986_run0_eq : (box17503_14_gram985_left.bind (run row17503Orientation.signs 3 0xa04140818031)) = box17503_14_gram986_run0 := by decide +kernel

private theorem box17503_14_gram986_run : box17503_14_gram985_left.bind (run row17503Orientation.signs 3 0xa04140818031) = box17503_14_gram986_run0 :=
  box17503_14_gram986_run0_eq

private def box17503_14_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram986_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram986_left : Option (Grid 11) := box17503_14_gram986_leftRows.map Grid.ofRows
private theorem box17503_14_gram986_left_eq : splitChild? row17503Orientation.signs box17503_14_gram986_run0 0 0 1 10 (114367572421611) false = box17503_14_gram986_left := by decide +kernel

private def box17503_14_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram986_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram986_right : Option (Grid 11) := box17503_14_gram986_rightRows.map Grid.ofRows
private theorem box17503_14_gram986_right_eq : splitChild? row17503Orientation.signs box17503_14_gram986_run0 0 0 1 10 (114367572421611) true = box17503_14_gram986_right := by decide +kernel

private def box17503_14_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram986_left.bind (run row17503Orientation.signs 3 0x9041408184a1))).map Grid.toRows)
private def box17503_14_gram987_run0 : Option (Grid 11) := box17503_14_gram987_run0Rows.map Grid.ofRows
private theorem box17503_14_gram987_run0_eq : (box17503_14_gram986_left.bind (run row17503Orientation.signs 3 0x9041408184a1)) = box17503_14_gram987_run0 := by decide +kernel

private theorem box17503_14_gram987_run : box17503_14_gram986_left.bind (run row17503Orientation.signs 3 0x9041408184a1) = box17503_14_gram987_run0 :=
  box17503_14_gram987_run0_eq

private def box17503_14_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram987_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram987_left : Option (Grid 11) := box17503_14_gram987_leftRows.map Grid.ofRows
private theorem box17503_14_gram987_left_eq : splitChild? row17503Orientation.signs box17503_14_gram987_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram987_left := by decide +kernel

private def box17503_14_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram987_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram987_right : Option (Grid 11) := box17503_14_gram987_rightRows.map Grid.ofRows
private theorem box17503_14_gram987_right_eq : splitChild? row17503Orientation.signs box17503_14_gram987_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram987_right := by decide +kernel

private def box17503_14_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram987_left.bind (run row17503Orientation.signs 8 0x74a1745375a154a1a25151a891845183438184a0a98075a853a882a5a381a081))).map Grid.toRows)
private def box17503_14_gram988_run0 : Option (Grid 11) := box17503_14_gram988_run0Rows.map Grid.ofRows
private theorem box17503_14_gram988_run0_eq : (box17503_14_gram987_left.bind (run row17503Orientation.signs 8 0x74a1745375a154a1a25151a891845183438184a0a98075a853a882a5a381a081)) = box17503_14_gram988_run0 := by decide +kernel

private def box17503_14_gram988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram988_run0.bind (run row17503Orientation.signs 8 0x74a1745375a154a1a25151a891845183))).map Grid.toRows)
private def box17503_14_gram988_run8 : Option (Grid 11) := box17503_14_gram988_run8Rows.map Grid.ofRows
private theorem box17503_14_gram988_run8_eq : (box17503_14_gram988_run0.bind (run row17503Orientation.signs 8 0x74a1745375a154a1a25151a891845183)) = box17503_14_gram988_run8 := by decide +kernel

private theorem box17503_14_gram988_run : box17503_14_gram987_left.bind (run row17503Orientation.signs 16 0x74a1745375a154a1a25151a891845183438184a0a98075a853a882a5a381a081) = box17503_14_gram988_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x74a1745375a154a1a25151a891845183438184a0a98075a853a882a5a381a081 box17503_14_gram988_run0_eq (box17503_14_gram988_run8_eq)

private def box17503_14_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram988_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram988_left : Option (Grid 11) := box17503_14_gram988_leftRows.map Grid.ofRows
private theorem box17503_14_gram988_left_eq : splitChild? row17503Orientation.signs box17503_14_gram988_run8 0 0 1 8 (116816701597386) false = box17503_14_gram988_left := by decide +kernel

private def box17503_14_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram988_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram988_right : Option (Grid 11) := box17503_14_gram988_rightRows.map Grid.ofRows
private theorem box17503_14_gram988_right_eq : splitChild? row17503Orientation.signs box17503_14_gram988_run8 0 0 1 8 (116816701597386) true = box17503_14_gram988_right := by decide +kernel

private def box17503_14_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram988_left.bind (run row17503Orientation.signs 8 0x108380a2a092905292a121a0a9809580a28591849084a0824081a25184a082a0218050a890a1a08140818031))).map Grid.toRows)
private def box17503_14_gram989_run0 : Option (Grid 11) := box17503_14_gram989_run0Rows.map Grid.ofRows
private theorem box17503_14_gram989_run0_eq : (box17503_14_gram988_left.bind (run row17503Orientation.signs 8 0x108380a2a092905292a121a0a9809580a28591849084a0824081a25184a082a0218050a890a1a08140818031)) = box17503_14_gram989_run0 := by decide +kernel

private def box17503_14_gram989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram989_run0.bind (run row17503Orientation.signs 8 0x108380a2a092905292a121a0a9809580a28591849084a0824081a251))).map Grid.toRows)
private def box17503_14_gram989_run8 : Option (Grid 11) := box17503_14_gram989_run8Rows.map Grid.ofRows
private theorem box17503_14_gram989_run8_eq : (box17503_14_gram989_run0.bind (run row17503Orientation.signs 8 0x108380a2a092905292a121a0a9809580a28591849084a0824081a251)) = box17503_14_gram989_run8 := by decide +kernel

private def box17503_14_gram989_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram989_run8.bind (run row17503Orientation.signs 6 0x108380a2a092905292a121a0))).map Grid.toRows)
private def box17503_14_gram989_run16 : Option (Grid 11) := box17503_14_gram989_run16Rows.map Grid.ofRows
private theorem box17503_14_gram989_run16_eq : (box17503_14_gram989_run8.bind (run row17503Orientation.signs 6 0x108380a2a092905292a121a0)) = box17503_14_gram989_run16 := by decide +kernel

private theorem box17503_14_gram989_run : box17503_14_gram988_left.bind (run row17503Orientation.signs 22 0x108380a2a092905292a121a0a9809580a28591849084a0824081a25184a082a0218050a890a1a08140818031) = box17503_14_gram989_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x108380a2a092905292a121a0a9809580a28591849084a0824081a25184a082a0218050a890a1a08140818031 box17503_14_gram989_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x108380a2a092905292a121a0a9809580a28591849084a0824081a251 box17503_14_gram989_run8_eq (box17503_14_gram989_run16_eq))

def box17503_14_gram989 : Tree 11 := .close 22 0x108380a2a092905292a121a0a9809580a28591849084a0824081a25184a082a0218050a890a1a08140818031
private theorem box17503_14_gram989_checked : box17503_14_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram988_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram989_run (by decide +kernel)

private def box17503_14_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram988_right.bind (run row17503Orientation.signs 8 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a98064807296a2859543a0826152605292a190814081a25182a042a0a9802180215051a850a884a190a193814381a0818031))).map Grid.toRows)
private def box17503_14_gram990_run0 : Option (Grid 11) := box17503_14_gram990_run0Rows.map Grid.ofRows
private theorem box17503_14_gram990_run0_eq : (box17503_14_gram988_right.bind (run row17503Orientation.signs 8 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a98064807296a2859543a0826152605292a190814081a25182a042a0a9802180215051a850a884a190a193814381a0818031)) = box17503_14_gram990_run0 := by decide +kernel

private def box17503_14_gram990_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram990_run0.bind (run row17503Orientation.signs 8 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a98064807296a2859543a0826152605292a190814081a25182a042a0a98021802150))).map Grid.toRows)
private def box17503_14_gram990_run8 : Option (Grid 11) := box17503_14_gram990_run8Rows.map Grid.ofRows
private theorem box17503_14_gram990_run8_eq : (box17503_14_gram990_run0.bind (run row17503Orientation.signs 8 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a98064807296a2859543a0826152605292a190814081a25182a042a0a98021802150)) = box17503_14_gram990_run8 := by decide +kernel

private def box17503_14_gram990_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram990_run8.bind (run row17503Orientation.signs 8 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a98064807296a2859543a0826152605292a1))).map Grid.toRows)
private def box17503_14_gram990_run16 : Option (Grid 11) := box17503_14_gram990_run16Rows.map Grid.ofRows
private theorem box17503_14_gram990_run16_eq : (box17503_14_gram990_run8.bind (run row17503Orientation.signs 8 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a98064807296a2859543a0826152605292a1)) = box17503_14_gram990_run16 := by decide +kernel

private def box17503_14_gram990_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram990_run16.bind (run row17503Orientation.signs 8 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a980))).map Grid.toRows)
private def box17503_14_gram990_run24 : Option (Grid 11) := box17503_14_gram990_run24Rows.map Grid.ofRows
private theorem box17503_14_gram990_run24_eq : (box17503_14_gram990_run16.bind (run row17503Orientation.signs 8 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a980)) = box17503_14_gram990_run24 := by decide +kernel

private def box17503_14_gram990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram990_run24.bind (run row17503Orientation.signs 8 0x74a2746272a142a1726164906480218072964276a285619491a2))).map Grid.toRows)
private def box17503_14_gram990_run32 : Option (Grid 11) := box17503_14_gram990_run32Rows.map Grid.ofRows
private theorem box17503_14_gram990_run32_eq : (box17503_14_gram990_run24.bind (run row17503Orientation.signs 8 0x74a2746272a142a1726164906480218072964276a285619491a2)) = box17503_14_gram990_run32 := by decide +kernel

private def box17503_14_gram990_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram990_run32.bind (run row17503Orientation.signs 5 0x74a2746272a142a17261))).map Grid.toRows)
private def box17503_14_gram990_run40 : Option (Grid 11) := box17503_14_gram990_run40Rows.map Grid.ofRows
private theorem box17503_14_gram990_run40_eq : (box17503_14_gram990_run32.bind (run row17503Orientation.signs 5 0x74a2746272a142a17261)) = box17503_14_gram990_run40 := by decide +kernel

private theorem box17503_14_gram990_run : box17503_14_gram988_right.bind (run row17503Orientation.signs 45 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a98064807296a2859543a0826152605292a190814081a25182a042a0a9802180215051a850a884a190a193814381a0818031) = box17503_14_gram990_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a98064807296a2859543a0826152605292a190814081a25182a042a0a9802180215051a850a884a190a193814381a0818031 box17503_14_gram990_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a98064807296a2859543a0826152605292a190814081a25182a042a0a98021802150 box17503_14_gram990_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a98064807296a2859543a0826152605292a1 box17503_14_gram990_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a980 box17503_14_gram990_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x74a2746272a142a1726164906480218072964276a285619491a2 box17503_14_gram990_run32_eq (box17503_14_gram990_run40_eq)))))

def box17503_14_gram990 : Tree 11 := .close 45 0x74a2746272a142a1726164906480218072964276a285619491a290a28692905292a172a182a021a0a98064807296a2859543a0826152605292a190814081a25182a042a0a9802180215051a850a884a190a193814381a0818031
private theorem box17503_14_gram990_checked : box17503_14_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram988_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram990_run (by decide +kernel)

def box17503_14_gram988 : Tree 11 := .split 16 0x74a1745375a154a1a25151a891845183438184a0a98075a853a882a5a381a081 1 8 (116816701597386) box17503_14_gram989 box17503_14_gram990
private theorem box17503_14_gram988_checked : box17503_14_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram987_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram988_run box17503_14_gram988_left_eq box17503_14_gram988_right_eq box17503_14_gram989_checked box17503_14_gram990_checked

private def box17503_14_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram987_right.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a19081a941903142989276a2859384918491a292a172a1438184a082a042a021a0a980a285a08282a0a285918482a04081a25151a884a1a081))).map Grid.toRows)
private def box17503_14_gram991_run0 : Option (Grid 11) := box17503_14_gram991_run0Rows.map Grid.ofRows
private theorem box17503_14_gram991_run0_eq : (box17503_14_gram987_right.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a19081a941903142989276a2859384918491a292a172a1438184a082a042a021a0a980a285a08282a0a285918482a04081a25151a884a1a081)) = box17503_14_gram991_run0 := by decide +kernel

private def box17503_14_gram991_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram991_run0.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a19081a941903142989276a2859384918491a292a172a1438184a082a042a021a0a980a285a08282a0))).map Grid.toRows)
private def box17503_14_gram991_run8 : Option (Grid 11) := box17503_14_gram991_run8Rows.map Grid.ofRows
private theorem box17503_14_gram991_run8_eq : (box17503_14_gram991_run0.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a19081a941903142989276a2859384918491a292a172a1438184a082a042a021a0a980a285a08282a0)) = box17503_14_gram991_run8 := by decide +kernel

private def box17503_14_gram991_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram991_run8.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a19081a941903142989276a2859384918491a292a172a14381))).map Grid.toRows)
private def box17503_14_gram991_run16 : Option (Grid 11) := box17503_14_gram991_run16Rows.map Grid.ofRows
private theorem box17503_14_gram991_run16_eq : (box17503_14_gram991_run8.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a19081a941903142989276a2859384918491a292a172a14381)) = box17503_14_gram991_run16 := by decide +kernel

private def box17503_14_gram991_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram991_run16.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a19081a94190314298))).map Grid.toRows)
private def box17503_14_gram991_run24 : Option (Grid 11) := box17503_14_gram991_run24Rows.map Grid.ofRows
private theorem box17503_14_gram991_run24_eq : (box17503_14_gram991_run16.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a19081a94190314298)) = box17503_14_gram991_run24 := by decide +kernel

private def box17503_14_gram991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram991_run24.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_14_gram991_run32 : Option (Grid 11) := box17503_14_gram991_run32Rows.map Grid.ofRows
private theorem box17503_14_gram991_run32_eq : (box17503_14_gram991_run24.bind (run row17503Orientation.signs 1 0xa092)) = box17503_14_gram991_run32 := by decide +kernel

private theorem box17503_14_gram991_run : box17503_14_gram987_right.bind (run row17503Orientation.signs 33 0xa092a942a04292a142a19081a941903142989276a2859384918491a292a172a1438184a082a042a021a0a980a285a08282a0a285918482a04081a25151a884a1a081) = box17503_14_gram991_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa092a942a04292a142a19081a941903142989276a2859384918491a292a172a1438184a082a042a021a0a980a285a08282a0a285918482a04081a25151a884a1a081 box17503_14_gram991_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa092a942a04292a142a19081a941903142989276a2859384918491a292a172a1438184a082a042a021a0a980a285a08282a0 box17503_14_gram991_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa092a942a04292a142a19081a941903142989276a2859384918491a292a172a14381 box17503_14_gram991_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa092a942a04292a142a19081a94190314298 box17503_14_gram991_run24_eq (box17503_14_gram991_run32_eq))))

def box17503_14_gram991 : Tree 11 := .close 33 0xa092a942a04292a142a19081a941903142989276a2859384918491a292a172a1438184a082a042a021a0a980a285a08282a0a285918482a04081a25151a884a1a081
private theorem box17503_14_gram991_checked : box17503_14_gram991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram987_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram991_run (by decide +kernel)

def box17503_14_gram987 : Tree 11 := .split 3 0x9041408184a1 8 10 (-139024183135517) box17503_14_gram988 box17503_14_gram991
private theorem box17503_14_gram987_checked : box17503_14_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram986_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram987_run box17503_14_gram987_left_eq box17503_14_gram987_right_eq box17503_14_gram988_checked box17503_14_gram991_checked

private def box17503_14_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram986_right.bind (run row17503Orientation.signs 4 0x904191a891a451a4))).map Grid.toRows)
private def box17503_14_gram992_run0 : Option (Grid 11) := box17503_14_gram992_run0Rows.map Grid.ofRows
private theorem box17503_14_gram992_run0_eq : (box17503_14_gram986_right.bind (run row17503Orientation.signs 4 0x904191a891a451a4)) = box17503_14_gram992_run0 := by decide +kernel

private theorem box17503_14_gram992_run : box17503_14_gram986_right.bind (run row17503Orientation.signs 4 0x904191a891a451a4) = box17503_14_gram992_run0 :=
  box17503_14_gram992_run0_eq

private def box17503_14_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram992_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram992_left : Option (Grid 11) := box17503_14_gram992_leftRows.map Grid.ofRows
private theorem box17503_14_gram992_left_eq : splitChild? row17503Orientation.signs box17503_14_gram992_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram992_left := by decide +kernel

private def box17503_14_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram992_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram992_right : Option (Grid 11) := box17503_14_gram992_rightRows.map Grid.ofRows
private theorem box17503_14_gram992_right_eq : splitChild? row17503Orientation.signs box17503_14_gram992_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram992_right := by decide +kernel

private def box17503_14_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram992_left.bind (run row17503Orientation.signs 5 0x82a5a28590a1a981a081))).map Grid.toRows)
private def box17503_14_gram993_run0 : Option (Grid 11) := box17503_14_gram993_run0Rows.map Grid.ofRows
private theorem box17503_14_gram993_run0_eq : (box17503_14_gram992_left.bind (run row17503Orientation.signs 5 0x82a5a28590a1a981a081)) = box17503_14_gram993_run0 := by decide +kernel

private theorem box17503_14_gram993_run : box17503_14_gram992_left.bind (run row17503Orientation.signs 5 0x82a5a28590a1a981a081) = box17503_14_gram993_run0 :=
  box17503_14_gram993_run0_eq

private def box17503_14_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram993_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram993_left : Option (Grid 11) := box17503_14_gram993_leftRows.map Grid.ofRows
private theorem box17503_14_gram993_left_eq : splitChild? row17503Orientation.signs box17503_14_gram993_run0 0 0 1 8 (116816701597386) false = box17503_14_gram993_left := by decide +kernel

private def box17503_14_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram993_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram993_right : Option (Grid 11) := box17503_14_gram993_rightRows.map Grid.ofRows
private theorem box17503_14_gram993_right_eq : splitChild? row17503Orientation.signs box17503_14_gram993_run0 0 0 1 8 (116816701597386) true = box17503_14_gram993_right := by decide +kernel

private def box17503_14_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram993_left.bind (run row17503Orientation.signs 8 0xa2717261218082406120841040984296a285619491a290a2905292a182a0a98095806480a28560524281408182a042a0218050a884a1a08190818031))).map Grid.toRows)
private def box17503_14_gram994_run0 : Option (Grid 11) := box17503_14_gram994_run0Rows.map Grid.ofRows
private theorem box17503_14_gram994_run0_eq : (box17503_14_gram993_left.bind (run row17503Orientation.signs 8 0xa2717261218082406120841040984296a285619491a290a2905292a182a0a98095806480a28560524281408182a042a0218050a884a1a08190818031)) = box17503_14_gram994_run0 := by decide +kernel

private def box17503_14_gram994_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram994_run0.bind (run row17503Orientation.signs 8 0xa2717261218082406120841040984296a285619491a290a2905292a182a0a98095806480a285605242814081))).map Grid.toRows)
private def box17503_14_gram994_run8 : Option (Grid 11) := box17503_14_gram994_run8Rows.map Grid.ofRows
private theorem box17503_14_gram994_run8_eq : (box17503_14_gram994_run0.bind (run row17503Orientation.signs 8 0xa2717261218082406120841040984296a285619491a290a2905292a182a0a98095806480a285605242814081)) = box17503_14_gram994_run8 := by decide +kernel

private def box17503_14_gram994_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram994_run8.bind (run row17503Orientation.signs 8 0xa2717261218082406120841040984296a285619491a290a2905292a1))).map Grid.toRows)
private def box17503_14_gram994_run16 : Option (Grid 11) := box17503_14_gram994_run16Rows.map Grid.ofRows
private theorem box17503_14_gram994_run16_eq : (box17503_14_gram994_run8.bind (run row17503Orientation.signs 8 0xa2717261218082406120841040984296a285619491a290a2905292a1)) = box17503_14_gram994_run16 := by decide +kernel

private def box17503_14_gram994_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram994_run16.bind (run row17503Orientation.signs 6 0xa27172612180824061208410))).map Grid.toRows)
private def box17503_14_gram994_run24 : Option (Grid 11) := box17503_14_gram994_run24Rows.map Grid.ofRows
private theorem box17503_14_gram994_run24_eq : (box17503_14_gram994_run16.bind (run row17503Orientation.signs 6 0xa27172612180824061208410)) = box17503_14_gram994_run24 := by decide +kernel

private theorem box17503_14_gram994_run : box17503_14_gram993_left.bind (run row17503Orientation.signs 30 0xa2717261218082406120841040984296a285619491a290a2905292a182a0a98095806480a28560524281408182a042a0218050a884a1a08190818031) = box17503_14_gram994_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa2717261218082406120841040984296a285619491a290a2905292a182a0a98095806480a28560524281408182a042a0218050a884a1a08190818031 box17503_14_gram994_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa2717261218082406120841040984296a285619491a290a2905292a182a0a98095806480a285605242814081 box17503_14_gram994_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa2717261218082406120841040984296a285619491a290a2905292a1 box17503_14_gram994_run16_eq (box17503_14_gram994_run24_eq)))

def box17503_14_gram994 : Tree 11 := .close 30 0xa2717261218082406120841040984296a285619491a290a2905292a182a0a98095806480a28560524281408182a042a0218050a884a1a08190818031
private theorem box17503_14_gram994_checked : box17503_14_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram993_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram994_run (by decide +kernel)

private def box17503_14_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram993_right.bind (run row17503Orientation.signs 8 0x2176619472a16480918021806120a28590a28692905292a182a02180a2856052408182a021a0a980958050a89184718387a184a1a08190818031))).map Grid.toRows)
private def box17503_14_gram995_run0 : Option (Grid 11) := box17503_14_gram995_run0Rows.map Grid.ofRows
private theorem box17503_14_gram995_run0_eq : (box17503_14_gram993_right.bind (run row17503Orientation.signs 8 0x2176619472a16480918021806120a28590a28692905292a182a02180a2856052408182a021a0a980958050a89184718387a184a1a08190818031)) = box17503_14_gram995_run0 := by decide +kernel

private def box17503_14_gram995_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram995_run0.bind (run row17503Orientation.signs 8 0x2176619472a16480918021806120a28590a28692905292a182a02180a2856052408182a021a0a9809580))).map Grid.toRows)
private def box17503_14_gram995_run8 : Option (Grid 11) := box17503_14_gram995_run8Rows.map Grid.ofRows
private theorem box17503_14_gram995_run8_eq : (box17503_14_gram995_run0.bind (run row17503Orientation.signs 8 0x2176619472a16480918021806120a28590a28692905292a182a02180a2856052408182a021a0a9809580)) = box17503_14_gram995_run8 := by decide +kernel

private def box17503_14_gram995_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram995_run8.bind (run row17503Orientation.signs 8 0x2176619472a16480918021806120a28590a28692905292a182a0))).map Grid.toRows)
private def box17503_14_gram995_run16 : Option (Grid 11) := box17503_14_gram995_run16Rows.map Grid.ofRows
private theorem box17503_14_gram995_run16_eq : (box17503_14_gram995_run8.bind (run row17503Orientation.signs 8 0x2176619472a16480918021806120a28590a28692905292a182a0)) = box17503_14_gram995_run16 := by decide +kernel

private def box17503_14_gram995_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram995_run16.bind (run row17503Orientation.signs 5 0x2176619472a164809180))).map Grid.toRows)
private def box17503_14_gram995_run24 : Option (Grid 11) := box17503_14_gram995_run24Rows.map Grid.ofRows
private theorem box17503_14_gram995_run24_eq : (box17503_14_gram995_run16.bind (run row17503Orientation.signs 5 0x2176619472a164809180)) = box17503_14_gram995_run24 := by decide +kernel

private theorem box17503_14_gram995_run : box17503_14_gram993_right.bind (run row17503Orientation.signs 29 0x2176619472a16480918021806120a28590a28692905292a182a02180a2856052408182a021a0a980958050a89184718387a184a1a08190818031) = box17503_14_gram995_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x2176619472a16480918021806120a28590a28692905292a182a02180a2856052408182a021a0a980958050a89184718387a184a1a08190818031 box17503_14_gram995_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x2176619472a16480918021806120a28590a28692905292a182a02180a2856052408182a021a0a9809580 box17503_14_gram995_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619472a16480918021806120a28590a28692905292a182a0 box17503_14_gram995_run16_eq (box17503_14_gram995_run24_eq)))

def box17503_14_gram995 : Tree 11 := .close 29 0x2176619472a16480918021806120a28590a28692905292a182a02180a2856052408182a021a0a980958050a89184718387a184a1a08190818031
private theorem box17503_14_gram995_checked : box17503_14_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram993_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram995_run (by decide +kernel)

def box17503_14_gram993 : Tree 11 := .split 5 0x82a5a28590a1a981a081 1 8 (116816701597386) box17503_14_gram994 box17503_14_gram995
private theorem box17503_14_gram993_checked : box17503_14_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram992_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram993_run box17503_14_gram993_left_eq box17503_14_gram993_right_eq box17503_14_gram994_checked box17503_14_gram995_checked

private def box17503_14_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram992_right.bind (run row17503Orientation.signs 7 0xa251904191a851a884a140a1a081))).map Grid.toRows)
private def box17503_14_gram996_run0 : Option (Grid 11) := box17503_14_gram996_run0Rows.map Grid.ofRows
private theorem box17503_14_gram996_run0_eq : (box17503_14_gram992_right.bind (run row17503Orientation.signs 7 0xa251904191a851a884a140a1a081)) = box17503_14_gram996_run0 := by decide +kernel

private theorem box17503_14_gram996_run : box17503_14_gram992_right.bind (run row17503Orientation.signs 7 0xa251904191a851a884a140a1a081) = box17503_14_gram996_run0 :=
  box17503_14_gram996_run0_eq

private def box17503_14_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram996_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram996_left : Option (Grid 11) := box17503_14_gram996_leftRows.map Grid.ofRows
private theorem box17503_14_gram996_left_eq : splitChild? row17503Orientation.signs box17503_14_gram996_run0 0 0 1 8 (116816701597386) false = box17503_14_gram996_left := by decide +kernel

private def box17503_14_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram996_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram996_right : Option (Grid 11) := box17503_14_gram996_rightRows.map Grid.ofRows
private theorem box17503_14_gram996_right_eq : splitChild? row17503Orientation.signs box17503_14_gram996_run0 0 0 1 8 (116816701597386) true = box17503_14_gram996_right := by decide +kernel

private def box17503_14_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram996_left.bind (run row17503Orientation.signs 8 0x908490a2a092905292a184a021a0a9809580a2859084a0824081a25184a082a02180215051a850a890a1a981a08140818031))).map Grid.toRows)
private def box17503_14_gram997_run0 : Option (Grid 11) := box17503_14_gram997_run0Rows.map Grid.ofRows
private theorem box17503_14_gram997_run0_eq : (box17503_14_gram996_left.bind (run row17503Orientation.signs 8 0x908490a2a092905292a184a021a0a9809580a2859084a0824081a25184a082a02180215051a850a890a1a981a08140818031)) = box17503_14_gram997_run0 := by decide +kernel

private def box17503_14_gram997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram997_run0.bind (run row17503Orientation.signs 8 0x908490a2a092905292a184a021a0a9809580a2859084a0824081a25184a082a02180))).map Grid.toRows)
private def box17503_14_gram997_run8 : Option (Grid 11) := box17503_14_gram997_run8Rows.map Grid.ofRows
private theorem box17503_14_gram997_run8_eq : (box17503_14_gram997_run0.bind (run row17503Orientation.signs 8 0x908490a2a092905292a184a021a0a9809580a2859084a0824081a25184a082a02180)) = box17503_14_gram997_run8 := by decide +kernel

private def box17503_14_gram997_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram997_run8.bind (run row17503Orientation.signs 8 0x908490a2a092905292a184a021a0a9809580))).map Grid.toRows)
private def box17503_14_gram997_run16 : Option (Grid 11) := box17503_14_gram997_run16Rows.map Grid.ofRows
private theorem box17503_14_gram997_run16_eq : (box17503_14_gram997_run8.bind (run row17503Orientation.signs 8 0x908490a2a092905292a184a021a0a9809580)) = box17503_14_gram997_run16 := by decide +kernel

private def box17503_14_gram997_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram997_run16.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_14_gram997_run24 : Option (Grid 11) := box17503_14_gram997_run24Rows.map Grid.ofRows
private theorem box17503_14_gram997_run24_eq : (box17503_14_gram997_run16.bind (run row17503Orientation.signs 1 0x9084)) = box17503_14_gram997_run24 := by decide +kernel

private theorem box17503_14_gram997_run : box17503_14_gram996_left.bind (run row17503Orientation.signs 25 0x908490a2a092905292a184a021a0a9809580a2859084a0824081a25184a082a02180215051a850a890a1a981a08140818031) = box17503_14_gram997_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x908490a2a092905292a184a021a0a9809580a2859084a0824081a25184a082a02180215051a850a890a1a981a08140818031 box17503_14_gram997_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x908490a2a092905292a184a021a0a9809580a2859084a0824081a25184a082a02180 box17503_14_gram997_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x908490a2a092905292a184a021a0a9809580 box17503_14_gram997_run16_eq (box17503_14_gram997_run24_eq)))

def box17503_14_gram997 : Tree 11 := .close 25 0x908490a2a092905292a184a021a0a9809580a2859084a0824081a25184a082a02180215051a850a890a1a981a08140818031
private theorem box17503_14_gram997_checked : box17503_14_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram996_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram997_run (by decide +kernel)

private def box17503_14_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram996_right.bind (run row17503Orientation.signs 8 0x908490a2a94184909180a28590a2905292a182a021a0a980a285408182a0958050a8908484a190a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram998_run0 : Option (Grid 11) := box17503_14_gram998_run0Rows.map Grid.ofRows
private theorem box17503_14_gram998_run0_eq : (box17503_14_gram996_right.bind (run row17503Orientation.signs 8 0x908490a2a94184909180a28590a2905292a182a021a0a980a285408182a0958050a8908484a190a1a981a0818031)) = box17503_14_gram998_run0 := by decide +kernel

private def box17503_14_gram998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram998_run0.bind (run row17503Orientation.signs 8 0x908490a2a94184909180a28590a2905292a182a021a0a980a285408182a0))).map Grid.toRows)
private def box17503_14_gram998_run8 : Option (Grid 11) := box17503_14_gram998_run8Rows.map Grid.ofRows
private theorem box17503_14_gram998_run8_eq : (box17503_14_gram998_run0.bind (run row17503Orientation.signs 8 0x908490a2a94184909180a28590a2905292a182a021a0a980a285408182a0)) = box17503_14_gram998_run8 := by decide +kernel

private def box17503_14_gram998_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram998_run8.bind (run row17503Orientation.signs 7 0x908490a2a94184909180a28590a2))).map Grid.toRows)
private def box17503_14_gram998_run16 : Option (Grid 11) := box17503_14_gram998_run16Rows.map Grid.ofRows
private theorem box17503_14_gram998_run16_eq : (box17503_14_gram998_run8.bind (run row17503Orientation.signs 7 0x908490a2a94184909180a28590a2)) = box17503_14_gram998_run16 := by decide +kernel

private theorem box17503_14_gram998_run : box17503_14_gram996_right.bind (run row17503Orientation.signs 23 0x908490a2a94184909180a28590a2905292a182a021a0a980a285408182a0958050a8908484a190a1a981a0818031) = box17503_14_gram998_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x908490a2a94184909180a28590a2905292a182a021a0a980a285408182a0958050a8908484a190a1a981a0818031 box17503_14_gram998_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x908490a2a94184909180a28590a2905292a182a021a0a980a285408182a0 box17503_14_gram998_run8_eq (box17503_14_gram998_run16_eq))

def box17503_14_gram998 : Tree 11 := .close 23 0x908490a2a94184909180a28590a2905292a182a021a0a980a285408182a0958050a8908484a190a1a981a0818031
private theorem box17503_14_gram998_checked : box17503_14_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram996_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram998_run (by decide +kernel)

def box17503_14_gram996 : Tree 11 := .split 7 0xa251904191a851a884a140a1a081 1 8 (116816701597386) box17503_14_gram997 box17503_14_gram998
private theorem box17503_14_gram996_checked : box17503_14_gram996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram992_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram996_run box17503_14_gram996_left_eq box17503_14_gram996_right_eq box17503_14_gram997_checked box17503_14_gram998_checked

def box17503_14_gram992 : Tree 11 := .split 4 0x904191a891a451a4 8 10 (-139024183135517) box17503_14_gram993 box17503_14_gram996
private theorem box17503_14_gram992_checked : box17503_14_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram986_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram992_run box17503_14_gram992_left_eq box17503_14_gram992_right_eq box17503_14_gram993_checked box17503_14_gram996_checked

def box17503_14_gram986 : Tree 11 := .split 3 0xa04140818031 1 10 (114367572421611) box17503_14_gram987 box17503_14_gram992
theorem box17503_14_gram986_checked : box17503_14_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram985_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram986_run box17503_14_gram986_left_eq box17503_14_gram986_right_eq box17503_14_gram987_checked box17503_14_gram992_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
