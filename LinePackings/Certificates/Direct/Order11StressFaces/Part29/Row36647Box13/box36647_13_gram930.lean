module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram902_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_13_gram930_run0 : Option (Grid 11) := box36647_13_gram930_run0Rows.map Grid.ofRows
private theorem box36647_13_gram930_run0_eq : (box36647_13_gram902_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_13_gram930_run0 := by decide +kernel

private theorem box36647_13_gram930_run : box36647_13_gram902_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_13_gram930_run0 :=
  box36647_13_gram930_run0_eq

private def box36647_13_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram930_run0 0 0 5 6 (51702171059239) false).map Grid.toRows)
private def box36647_13_gram930_left : Option (Grid 11) := box36647_13_gram930_leftRows.map Grid.ofRows
private theorem box36647_13_gram930_left_eq : splitChild? row36647Orientation.signs box36647_13_gram930_run0 0 0 5 6 (51702171059239) false = box36647_13_gram930_left := by decide +kernel

private def box36647_13_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram930_run0 0 0 5 6 (51702171059239) true).map Grid.toRows)
private def box36647_13_gram930_right : Option (Grid 11) := box36647_13_gram930_rightRows.map Grid.ofRows
private theorem box36647_13_gram930_right_eq : splitChild? row36647Orientation.signs box36647_13_gram930_run0 0 0 5 6 (51702171059239) true = box36647_13_gram930_right := by decide +kernel

private def box36647_13_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram930_left.bind (run row36647Orientation.signs 6 0xa26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_13_gram931_run0 : Option (Grid 11) := box36647_13_gram931_run0Rows.map Grid.ofRows
private theorem box36647_13_gram931_run0_eq : (box36647_13_gram930_left.bind (run row36647Orientation.signs 6 0xa26565a2a26565a261a5a265)) = box36647_13_gram931_run0 := by decide +kernel

private theorem box36647_13_gram931_run : box36647_13_gram930_left.bind (run row36647Orientation.signs 6 0xa26565a2a26565a261a5a265) = box36647_13_gram931_run0 :=
  box36647_13_gram931_run0_eq

private def box36647_13_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram931_run0 0 0 4 5 (175480232555112) false).map Grid.toRows)
private def box36647_13_gram931_left : Option (Grid 11) := box36647_13_gram931_leftRows.map Grid.ofRows
private theorem box36647_13_gram931_left_eq : splitChild? row36647Orientation.signs box36647_13_gram931_run0 0 0 4 5 (175480232555112) false = box36647_13_gram931_left := by decide +kernel

private def box36647_13_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram931_run0 0 0 4 5 (175480232555112) true).map Grid.toRows)
private def box36647_13_gram931_right : Option (Grid 11) := box36647_13_gram931_rightRows.map Grid.ofRows
private theorem box36647_13_gram931_right_eq : splitChild? row36647Orientation.signs box36647_13_gram931_run0 0 0 4 5 (175480232555112) true = box36647_13_gram931_right := by decide +kernel

private def box36647_13_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram931_left.bind (run row36647Orientation.signs 6 0x516461546451619491a49154))).map Grid.toRows)
private def box36647_13_gram932_run0 : Option (Grid 11) := box36647_13_gram932_run0Rows.map Grid.ofRows
private theorem box36647_13_gram932_run0_eq : (box36647_13_gram931_left.bind (run row36647Orientation.signs 6 0x516461546451619491a49154)) = box36647_13_gram932_run0 := by decide +kernel

private theorem box36647_13_gram932_run : box36647_13_gram931_left.bind (run row36647Orientation.signs 6 0x516461546451619491a49154) = box36647_13_gram932_run0 :=
  box36647_13_gram932_run0_eq

def box36647_13_gram932 : Tree 11 := .close 6 0x516461546451619491a49154
private theorem box36647_13_gram932_checked : box36647_13_gram932.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram931_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram932_run (by decide +kernel)

private def box36647_13_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram931_right.bind (run row36647Orientation.signs 8 0x41a8819661a5a16598a486a491a461a4a164a961a4616451a16561a4619465a2a465a26591a4a96465a2a451))).map Grid.toRows)
private def box36647_13_gram933_run0 : Option (Grid 11) := box36647_13_gram933_run0Rows.map Grid.ofRows
private theorem box36647_13_gram933_run0_eq : (box36647_13_gram931_right.bind (run row36647Orientation.signs 8 0x41a8819661a5a16598a486a491a461a4a164a961a4616451a16561a4619465a2a465a26591a4a96465a2a451)) = box36647_13_gram933_run0 := by decide +kernel

private def box36647_13_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram933_run0.bind (run row36647Orientation.signs 8 0x41a8819661a5a16598a486a491a461a4a164a961a4616451a16561a4))).map Grid.toRows)
private def box36647_13_gram933_run8 : Option (Grid 11) := box36647_13_gram933_run8Rows.map Grid.ofRows
private theorem box36647_13_gram933_run8_eq : (box36647_13_gram933_run0.bind (run row36647Orientation.signs 8 0x41a8819661a5a16598a486a491a461a4a164a961a4616451a16561a4)) = box36647_13_gram933_run8 := by decide +kernel

private def box36647_13_gram933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram933_run8.bind (run row36647Orientation.signs 6 0x41a8819661a5a16598a486a4))).map Grid.toRows)
private def box36647_13_gram933_run16 : Option (Grid 11) := box36647_13_gram933_run16Rows.map Grid.ofRows
private theorem box36647_13_gram933_run16_eq : (box36647_13_gram933_run8.bind (run row36647Orientation.signs 6 0x41a8819661a5a16598a486a4)) = box36647_13_gram933_run16 := by decide +kernel

private theorem box36647_13_gram933_run : box36647_13_gram931_right.bind (run row36647Orientation.signs 22 0x41a8819661a5a16598a486a491a461a4a164a961a4616451a16561a4619465a2a465a26591a4a96465a2a451) = box36647_13_gram933_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x41a8819661a5a16598a486a491a461a4a164a961a4616451a16561a4619465a2a465a26591a4a96465a2a451 box36647_13_gram933_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x41a8819661a5a16598a486a491a461a4a164a961a4616451a16561a4 box36647_13_gram933_run8_eq (box36647_13_gram933_run16_eq))

def box36647_13_gram933 : Tree 11 := .close 22 0x41a8819661a5a16598a486a491a461a4a164a961a4616451a16561a4619465a2a465a26591a4a96465a2a451
private theorem box36647_13_gram933_checked : box36647_13_gram933.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram931_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram933_run (by decide +kernel)

def box36647_13_gram931 : Tree 11 := .split 6 0xa26565a2a26565a261a5a265 4 5 (175480232555112) box36647_13_gram932 box36647_13_gram933
private theorem box36647_13_gram931_checked : box36647_13_gram931.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram930_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram931_run box36647_13_gram931_left_eq box36647_13_gram931_right_eq box36647_13_gram932_checked box36647_13_gram933_checked

private def box36647_13_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram930_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_13_gram934_run0 : Option (Grid 11) := box36647_13_gram934_run0Rows.map Grid.ofRows
private theorem box36647_13_gram934_run0_eq : (box36647_13_gram930_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_13_gram934_run0 := by decide +kernel

private theorem box36647_13_gram934_run : box36647_13_gram930_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_13_gram934_run0 :=
  box36647_13_gram934_run0_eq

private def box36647_13_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram934_run0 0 0 4 5 (175480232555112) false).map Grid.toRows)
private def box36647_13_gram934_left : Option (Grid 11) := box36647_13_gram934_leftRows.map Grid.ofRows
private theorem box36647_13_gram934_left_eq : splitChild? row36647Orientation.signs box36647_13_gram934_run0 0 0 4 5 (175480232555112) false = box36647_13_gram934_left := by decide +kernel

private def box36647_13_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram934_run0 0 0 4 5 (175480232555112) true).map Grid.toRows)
private def box36647_13_gram934_right : Option (Grid 11) := box36647_13_gram934_rightRows.map Grid.ofRows
private theorem box36647_13_gram934_right_eq : splitChild? row36647Orientation.signs box36647_13_gram934_run0 0 0 4 5 (175480232555112) true = box36647_13_gram934_right := by decide +kernel

private def box36647_13_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram934_left.bind (run row36647Orientation.signs 8 0x91a46152a96121a67154615221a66194745191a49154))).map Grid.toRows)
private def box36647_13_gram935_run0 : Option (Grid 11) := box36647_13_gram935_run0Rows.map Grid.ofRows
private theorem box36647_13_gram935_run0_eq : (box36647_13_gram934_left.bind (run row36647Orientation.signs 8 0x91a46152a96121a67154615221a66194745191a49154)) = box36647_13_gram935_run0 := by decide +kernel

private def box36647_13_gram935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram935_run0.bind (run row36647Orientation.signs 3 0x91a46152a961))).map Grid.toRows)
private def box36647_13_gram935_run8 : Option (Grid 11) := box36647_13_gram935_run8Rows.map Grid.ofRows
private theorem box36647_13_gram935_run8_eq : (box36647_13_gram935_run0.bind (run row36647Orientation.signs 3 0x91a46152a961)) = box36647_13_gram935_run8 := by decide +kernel

private theorem box36647_13_gram935_run : box36647_13_gram934_left.bind (run row36647Orientation.signs 11 0x91a46152a96121a67154615221a66194745191a49154) = box36647_13_gram935_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x91a46152a96121a67154615221a66194745191a49154 box36647_13_gram935_run0_eq (box36647_13_gram935_run8_eq)

private def box36647_13_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram935_run8 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram935_left : Option (Grid 11) := box36647_13_gram935_leftRows.map Grid.ofRows
private theorem box36647_13_gram935_left_eq : splitChild? row36647Orientation.signs box36647_13_gram935_run8 0 0 4 6 (-125969007956764) false = box36647_13_gram935_left := by decide +kernel

private def box36647_13_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram935_run8 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram935_right : Option (Grid 11) := box36647_13_gram935_rightRows.map Grid.ofRows
private theorem box36647_13_gram935_right_eq : splitChild? row36647Orientation.signs box36647_13_gram935_run8 0 0 4 6 (-125969007956764) true = box36647_13_gram935_right := by decide +kernel

private def box36647_13_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram935_left.bind (run row36647Orientation.signs 8 0x618481a921a69164a961618481a986a476949864a961))).map Grid.toRows)
private def box36647_13_gram936_run0 : Option (Grid 11) := box36647_13_gram936_run0Rows.map Grid.ofRows
private theorem box36647_13_gram936_run0_eq : (box36647_13_gram935_left.bind (run row36647Orientation.signs 8 0x618481a921a69164a961618481a986a476949864a961)) = box36647_13_gram936_run0 := by decide +kernel

private def box36647_13_gram936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram936_run0.bind (run row36647Orientation.signs 3 0x618481a921a6))).map Grid.toRows)
private def box36647_13_gram936_run8 : Option (Grid 11) := box36647_13_gram936_run8Rows.map Grid.ofRows
private theorem box36647_13_gram936_run8_eq : (box36647_13_gram936_run0.bind (run row36647Orientation.signs 3 0x618481a921a6)) = box36647_13_gram936_run8 := by decide +kernel

private theorem box36647_13_gram936_run : box36647_13_gram935_left.bind (run row36647Orientation.signs 11 0x618481a921a69164a961618481a986a476949864a961) = box36647_13_gram936_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x618481a921a69164a961618481a986a476949864a961 box36647_13_gram936_run0_eq (box36647_13_gram936_run8_eq)

private def box36647_13_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram936_run8 0 0 5 6 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram936_left : Option (Grid 11) := box36647_13_gram936_leftRows.map Grid.ofRows
private theorem box36647_13_gram936_left_eq : splitChild? row36647Orientation.signs box36647_13_gram936_run8 0 0 5 6 (76457783358413) false = box36647_13_gram936_left := by decide +kernel

private def box36647_13_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram936_run8 0 0 5 6 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram936_right : Option (Grid 11) := box36647_13_gram936_rightRows.map Grid.ofRows
private theorem box36647_13_gram936_right_eq : splitChild? row36647Orientation.signs box36647_13_gram936_run8 0 0 5 6 (76457783358413) true = box36647_13_gram936_right := by decide +kernel

private def box36647_13_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram936_left.bind (run row36647Orientation.signs 8 0x6542425121a6429692a4a2646154a462a96154616451425192a642a6a265216561546152))).map Grid.toRows)
private def box36647_13_gram937_run0 : Option (Grid 11) := box36647_13_gram937_run0Rows.map Grid.ofRows
private theorem box36647_13_gram937_run0_eq : (box36647_13_gram936_left.bind (run row36647Orientation.signs 8 0x6542425121a6429692a4a2646154a462a96154616451425192a642a6a265216561546152)) = box36647_13_gram937_run0 := by decide +kernel

private def box36647_13_gram937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram937_run0.bind (run row36647Orientation.signs 8 0x6542425121a6429692a4a2646154a462a9615461))).map Grid.toRows)
private def box36647_13_gram937_run8 : Option (Grid 11) := box36647_13_gram937_run8Rows.map Grid.ofRows
private theorem box36647_13_gram937_run8_eq : (box36647_13_gram937_run0.bind (run row36647Orientation.signs 8 0x6542425121a6429692a4a2646154a462a9615461)) = box36647_13_gram937_run8 := by decide +kernel

private def box36647_13_gram937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram937_run8.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_13_gram937_run16 : Option (Grid 11) := box36647_13_gram937_run16Rows.map Grid.ofRows
private theorem box36647_13_gram937_run16_eq : (box36647_13_gram937_run8.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_13_gram937_run16 := by decide +kernel

private theorem box36647_13_gram937_run : box36647_13_gram936_left.bind (run row36647Orientation.signs 18 0x6542425121a6429692a4a2646154a462a96154616451425192a642a6a265216561546152) = box36647_13_gram937_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x6542425121a6429692a4a2646154a462a96154616451425192a642a6a265216561546152 box36647_13_gram937_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6542425121a6429692a4a2646154a462a9615461 box36647_13_gram937_run8_eq (box36647_13_gram937_run16_eq))

def box36647_13_gram937 : Tree 11 := .close 18 0x6542425121a6429692a4a2646154a462a96154616451425192a642a6a265216561546152
private theorem box36647_13_gram937_checked : box36647_13_gram937.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram936_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram937_run (by decide +kernel)

private def box36647_13_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram936_right.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a4614251405186415021312081a982a642969276216586a492a491a461a4a164825450427691a961a461425142a6a265216591646152))).map Grid.toRows)
private def box36647_13_gram938_run0 : Option (Grid 11) := box36647_13_gram938_run0Rows.map Grid.ofRows
private theorem box36647_13_gram938_run0_eq : (box36647_13_gram936_right.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a4614251405186415021312081a982a642969276216586a492a491a461a4a164825450427691a961a461425142a6a265216591646152)) = box36647_13_gram938_run0 := by decide +kernel

private def box36647_13_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram938_run0.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a4614251405186415021312081a982a642969276216586a492a491a461a4a164825450427691))).map Grid.toRows)
private def box36647_13_gram938_run8 : Option (Grid 11) := box36647_13_gram938_run8Rows.map Grid.ofRows
private theorem box36647_13_gram938_run8_eq : (box36647_13_gram938_run0.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a4614251405186415021312081a982a642969276216586a492a491a461a4a164825450427691)) = box36647_13_gram938_run8 := by decide +kernel

private def box36647_13_gram938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram938_run8.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a4614251405186415021312081a982a6429692762165))).map Grid.toRows)
private def box36647_13_gram938_run16 : Option (Grid 11) := box36647_13_gram938_run16Rows.map Grid.ofRows
private theorem box36647_13_gram938_run16_eq : (box36647_13_gram938_run8.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a4614251405186415021312081a982a6429692762165)) = box36647_13_gram938_run16 := by decide +kernel

private def box36647_13_gram938_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram938_run16.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a46142514051))).map Grid.toRows)
private def box36647_13_gram938_run24 : Option (Grid 11) := box36647_13_gram938_run24Rows.map Grid.ofRows
private theorem box36647_13_gram938_run24_eq : (box36647_13_gram938_run16.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a46142514051)) = box36647_13_gram938_run24 := by decide +kernel

private def box36647_13_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram938_run24.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a26492644382437295627462))).map Grid.toRows)
private def box36647_13_gram938_run32 : Option (Grid 11) := box36647_13_gram938_run32Rows.map Grid.ofRows
private theorem box36647_13_gram938_run32_eq : (box36647_13_gram938_run24.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a26492644382437295627462)) = box36647_13_gram938_run32 := by decide +kernel

private def box36647_13_gram938_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram938_run32.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a6429621967195))).map Grid.toRows)
private def box36647_13_gram938_run40 : Option (Grid 11) := box36647_13_gram938_run40Rows.map Grid.ofRows
private theorem box36647_13_gram938_run40_eq : (box36647_13_gram938_run32.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a6429621967195)) = box36647_13_gram938_run40 := by decide +kernel

private def box36647_13_gram938_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram938_run40.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691))).map Grid.toRows)
private def box36647_13_gram938_run48 : Option (Grid 11) := box36647_13_gram938_run48Rows.map Grid.ofRows
private theorem box36647_13_gram938_run48_eq : (box36647_13_gram938_run40.bind (run row36647Orientation.signs 8 0x213021963176716532a461a4a264926443826372a3427691)) = box36647_13_gram938_run48 := by decide +kernel

private def box36647_13_gram938_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram938_run48.bind (run row36647Orientation.signs 4 0x2130219631767165))).map Grid.toRows)
private def box36647_13_gram938_run56 : Option (Grid 11) := box36647_13_gram938_run56Rows.map Grid.ofRows
private theorem box36647_13_gram938_run56_eq : (box36647_13_gram938_run48.bind (run row36647Orientation.signs 4 0x2130219631767165)) = box36647_13_gram938_run56 := by decide +kernel

private theorem box36647_13_gram938_run : box36647_13_gram936_right.bind (run row36647Orientation.signs 60 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a4614251405186415021312081a982a642969276216586a492a491a461a4a164825450427691a961a461425142a6a265216591646152) = box36647_13_gram938_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a4614251405186415021312081a982a642969276216586a492a491a461a4a164825450427691a961a461425142a6a265216591646152 box36647_13_gram938_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a4614251405186415021312081a982a642969276216586a492a491a461a4a164825450427691 box36647_13_gram938_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a4614251405186415021312081a982a6429692762165 box36647_13_gram938_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a46142514051 box36647_13_gram938_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a26492644382437295627462 box36647_13_gram938_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a6429621967195 box36647_13_gram938_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x213021963176716532a461a4a264926443826372a3427691 box36647_13_gram938_run48_eq (box36647_13_gram938_run56_eq)))))))

def box36647_13_gram938 : Tree 11 := .close 60 0x213021963176716532a461a4a264926443826372a3427691a4614251324063a882a642962196719591a461a4a2649264438243729562746276917491a391a9619561a4614251405186415021312081a982a642969276216586a492a491a461a4a164825450427691a961a461425142a6a265216591646152
private theorem box36647_13_gram938_checked : box36647_13_gram938.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram936_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram938_run (by decide +kernel)

def box36647_13_gram936 : Tree 11 := .split 11 0x618481a921a69164a961618481a986a476949864a961 5 6 (76457783358413) box36647_13_gram937 box36647_13_gram938
private theorem box36647_13_gram936_checked : box36647_13_gram936.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram935_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram936_run box36647_13_gram936_left_eq box36647_13_gram936_right_eq box36647_13_gram937_checked box36647_13_gram938_checked

private def box36647_13_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram935_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194))).map Grid.toRows)
private def box36647_13_gram939_run0 : Option (Grid 11) := box36647_13_gram939_run0Rows.map Grid.ofRows
private theorem box36647_13_gram939_run0_eq : (box36647_13_gram935_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194)) = box36647_13_gram939_run0 := by decide +kernel

private theorem box36647_13_gram939_run : box36647_13_gram935_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194) = box36647_13_gram939_run0 :=
  box36647_13_gram939_run0_eq

def box36647_13_gram939 : Tree 11 := .close 5 0x6542425142a621a66194
private theorem box36647_13_gram939_checked : box36647_13_gram939.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram935_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram939_run (by decide +kernel)

def box36647_13_gram935 : Tree 11 := .split 11 0x91a46152a96121a67154615221a66194745191a49154 4 6 (-125969007956764) box36647_13_gram936 box36647_13_gram939
private theorem box36647_13_gram935_checked : box36647_13_gram935.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram934_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram935_run box36647_13_gram935_left_eq box36647_13_gram935_right_eq box36647_13_gram936_checked box36647_13_gram939_checked

private def box36647_13_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram934_right.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165a79176917165769191a471546152a961745121a661a47694619471546152745121a9927691a4915481547154a4517451))).map Grid.toRows)
private def box36647_13_gram940_run0 : Option (Grid 11) := box36647_13_gram940_run0Rows.map Grid.ofRows
private theorem box36647_13_gram940_run0_eq : (box36647_13_gram934_right.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165a79176917165769191a471546152a961745121a661a47694619471546152745121a9927691a4915481547154a4517451)) = box36647_13_gram940_run0 := by decide +kernel

private def box36647_13_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram940_run0.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165a79176917165769191a471546152a961745121a661a476946194715461527451))).map Grid.toRows)
private def box36647_13_gram940_run8 : Option (Grid 11) := box36647_13_gram940_run8Rows.map Grid.ofRows
private theorem box36647_13_gram940_run8_eq : (box36647_13_gram940_run0.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165a79176917165769191a471546152a961745121a661a476946194715461527451)) = box36647_13_gram940_run8 := by decide +kernel

private def box36647_13_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram940_run8.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165a79176917165769191a471546152a961))).map Grid.toRows)
private def box36647_13_gram940_run16 : Option (Grid 11) := box36647_13_gram940_run16Rows.map Grid.ofRows
private theorem box36647_13_gram940_run16_eq : (box36647_13_gram940_run8.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165a79176917165769191a471546152a961)) = box36647_13_gram940_run16 := by decide +kernel

private def box36647_13_gram940_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram940_run16.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165))).map Grid.toRows)
private def box36647_13_gram940_run24 : Option (Grid 11) := box36647_13_gram940_run24Rows.map Grid.ofRows
private theorem box36647_13_gram940_run24_eq : (box36647_13_gram940_run16.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165)) = box36647_13_gram940_run24 := by decide +kernel

private def box36647_13_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram940_run24.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a4))).map Grid.toRows)
private def box36647_13_gram940_run32 : Option (Grid 11) := box36647_13_gram940_run32Rows.map Grid.ofRows
private theorem box36647_13_gram940_run32_eq : (box36647_13_gram940_run24.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a4)) = box36647_13_gram940_run32 := by decide +kernel

private def box36647_13_gram940_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram940_run32.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461))).map Grid.toRows)
private def box36647_13_gram940_run40 : Option (Grid 11) := box36647_13_gram940_run40Rows.map Grid.ofRows
private theorem box36647_13_gram940_run40_eq : (box36647_13_gram940_run32.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461)) = box36647_13_gram940_run40 := by decide +kernel

private def box36647_13_gram940_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram940_run40.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a476917461))).map Grid.toRows)
private def box36647_13_gram940_run48 : Option (Grid 11) := box36647_13_gram940_run48Rows.map Grid.ofRows
private theorem box36647_13_gram940_run48_eq : (box36647_13_gram940_run40.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a476917461)) = box36647_13_gram940_run48 := by decide +kernel

private def box36647_13_gram940_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram940_run48.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a961))).map Grid.toRows)
private def box36647_13_gram940_run56 : Option (Grid 11) := box36647_13_gram940_run56Rows.map Grid.ofRows
private theorem box36647_13_gram940_run56_eq : (box36647_13_gram940_run48.bind (run row36647Orientation.signs 8 0x53a7a385a475716598a491a461a4859495a1a7917691a961)) = box36647_13_gram940_run56 := by decide +kernel

private def box36647_13_gram940_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram940_run56.bind (run row36647Orientation.signs 4 0x53a7a385a4757165))).map Grid.toRows)
private def box36647_13_gram940_run64 : Option (Grid 11) := box36647_13_gram940_run64Rows.map Grid.ofRows
private theorem box36647_13_gram940_run64_eq : (box36647_13_gram940_run56.bind (run row36647Orientation.signs 4 0x53a7a385a4757165)) = box36647_13_gram940_run64 := by decide +kernel

private theorem box36647_13_gram940_run : box36647_13_gram934_right.bind (run row36647Orientation.signs 68 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165a79176917165769191a471546152a961745121a661a47694619471546152745121a9927691a4915481547154a4517451) = box36647_13_gram940_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165a79176917165769191a471546152a961745121a661a47694619471546152745121a9927691a4915481547154a4517451 box36647_13_gram940_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165a79176917165769191a471546152a961745121a661a476946194715461527451 box36647_13_gram940_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165a79176917165769191a471546152a961 box36647_13_gram940_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165 box36647_13_gram940_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a4 box36647_13_gram940_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461 box36647_13_gram940_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a476917461 box36647_13_gram940_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x53a7a385a475716598a491a461a4859495a1a7917691a961 box36647_13_gram940_run56_eq (box36647_13_gram940_run64_eq))))))))

private def box36647_13_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram940_run64 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram940_left : Option (Grid 11) := box36647_13_gram940_leftRows.map Grid.ofRows
private theorem box36647_13_gram940_left_eq : splitChild? row36647Orientation.signs box36647_13_gram940_run64 0 0 4 6 (-125969007956764) false = box36647_13_gram940_left := by decide +kernel

private def box36647_13_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram940_run64 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram940_right : Option (Grid 11) := box36647_13_gram940_rightRows.map Grid.ofRows
private theorem box36647_13_gram940_right_eq : splitChild? row36647Orientation.signs box36647_13_gram940_run64 0 0 4 6 (-125969007956764) true = box36647_13_gram940_right := by decide +kernel

private def box36647_13_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram940_left.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a461848164a7917691a96174618641854181a953a7a385a475716598a486a491a461a48594986495a1a7917691a9617461))).map Grid.toRows)
private def box36647_13_gram941_run0 : Option (Grid 11) := box36647_13_gram941_run0Rows.map Grid.ofRows
private theorem box36647_13_gram941_run0_eq : (box36647_13_gram940_left.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a461848164a7917691a96174618641854181a953a7a385a475716598a486a491a461a48594986495a1a7917691a9617461)) = box36647_13_gram941_run0 := by decide +kernel

private def box36647_13_gram941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram941_run0.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a461848164a7917691a96174618641854181a953a7a385a475716598a486a491a4))).map Grid.toRows)
private def box36647_13_gram941_run8 : Option (Grid 11) := box36647_13_gram941_run8Rows.map Grid.ofRows
private theorem box36647_13_gram941_run8_eq : (box36647_13_gram941_run0.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a461848164a7917691a96174618641854181a953a7a385a475716598a486a491a4)) = box36647_13_gram941_run8 := by decide +kernel

private def box36647_13_gram941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram941_run8.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a461848164a7917691a961746186418541))).map Grid.toRows)
private def box36647_13_gram941_run16 : Option (Grid 11) := box36647_13_gram941_run16Rows.map Grid.ofRows
private theorem box36647_13_gram941_run16_eq : (box36647_13_gram941_run8.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a461848164a7917691a961746186418541)) = box36647_13_gram941_run16 := by decide +kernel

private def box36647_13_gram941_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram941_run16.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a4))).map Grid.toRows)
private def box36647_13_gram941_run24 : Option (Grid 11) := box36647_13_gram941_run24Rows.map Grid.ofRows
private theorem box36647_13_gram941_run24_eq : (box36647_13_gram941_run16.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a4)) = box36647_13_gram941_run24 := by decide +kernel

private def box36647_13_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram941_run24.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a8))).map Grid.toRows)
private def box36647_13_gram941_run32 : Option (Grid 11) := box36647_13_gram941_run32Rows.map Grid.ofRows
private theorem box36647_13_gram941_run32_eq : (box36647_13_gram941_run24.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a8)) = box36647_13_gram941_run32 := by decide +kernel

private def box36647_13_gram941_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram941_run32.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475))).map Grid.toRows)
private def box36647_13_gram941_run40 : Option (Grid 11) := box36647_13_gram941_run40Rows.map Grid.ofRows
private theorem box36647_13_gram941_run40_eq : (box36647_13_gram941_run32.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475)) = box36647_13_gram941_run40 := by decide +kernel

private def box36647_13_gram941_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram941_run40.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120))).map Grid.toRows)
private def box36647_13_gram941_run48 : Option (Grid 11) := box36647_13_gram941_run48Rows.map Grid.ofRows
private theorem box36647_13_gram941_run48_eq : (box36647_13_gram941_run40.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120)) = box36647_13_gram941_run48 := by decide +kernel

private def box36647_13_gram941_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram941_run48.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a4))).map Grid.toRows)
private def box36647_13_gram941_run56 : Option (Grid 11) := box36647_13_gram941_run56Rows.map Grid.ofRows
private theorem box36647_13_gram941_run56_eq : (box36647_13_gram941_run48.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a4)) = box36647_13_gram941_run56 := by decide +kernel

private def box36647_13_gram941_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram941_run56.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120))).map Grid.toRows)
private def box36647_13_gram941_run64 : Option (Grid 11) := box36647_13_gram941_run64Rows.map Grid.ofRows
private theorem box36647_13_gram941_run64_eq : (box36647_13_gram941_run56.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120)) = box36647_13_gram941_run64 := by decide +kernel

private def box36647_13_gram941_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram941_run64.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254))).map Grid.toRows)
private def box36647_13_gram941_run72 : Option (Grid 11) := box36647_13_gram941_run72Rows.map Grid.ofRows
private theorem box36647_13_gram941_run72_eq : (box36647_13_gram941_run64.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254)) = box36647_13_gram941_run72 := by decide +kernel

private def box36647_13_gram941_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram941_run72.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a86587537682763176))).map Grid.toRows)
private def box36647_13_gram941_run80 : Option (Grid 11) := box36647_13_gram941_run80Rows.map Grid.ofRows
private theorem box36647_13_gram941_run80_eq : (box36647_13_gram941_run72.bind (run row36647Orientation.signs 8 0x2175216561846573726371638653538263726152653276913120321063a86587537682763176)) = box36647_13_gram941_run80 := by decide +kernel

private def box36647_13_gram941_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram941_run80.bind (run row36647Orientation.signs 8 0x21752165618465737263716386535382637261526532))).map Grid.toRows)
private def box36647_13_gram941_run88 : Option (Grid 11) := box36647_13_gram941_run88Rows.map Grid.ofRows
private theorem box36647_13_gram941_run88_eq : (box36647_13_gram941_run80.bind (run row36647Orientation.signs 8 0x21752165618465737263716386535382637261526532)) = box36647_13_gram941_run88 := by decide +kernel

private def box36647_13_gram941_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram941_run88.bind (run row36647Orientation.signs 3 0x217521656184))).map Grid.toRows)
private def box36647_13_gram941_run96 : Option (Grid 11) := box36647_13_gram941_run96Rows.map Grid.ofRows
private theorem box36647_13_gram941_run96_eq : (box36647_13_gram941_run88.bind (run row36647Orientation.signs 3 0x217521656184)) = box36647_13_gram941_run96 := by decide +kernel

private theorem box36647_13_gram941_run : box36647_13_gram940_left.bind (run row36647Orientation.signs 99 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a461848164a7917691a96174618641854181a953a7a385a475716598a486a491a461a48594986495a1a7917691a9617461) = box36647_13_gram941_run96 :=
  run_from_eq row36647Orientation.signs 8 91 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a461848164a7917691a96174618641854181a953a7a385a475716598a486a491a461a48594986495a1a7917691a9617461 box36647_13_gram941_run0_eq (run_from_eq row36647Orientation.signs 8 83 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a461848164a7917691a96174618641854181a953a7a385a475716598a486a491a4 box36647_13_gram941_run8_eq (run_from_eq row36647Orientation.signs 8 75 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a461848164a7917691a961746186418541 box36647_13_gram941_run16_eq (run_from_eq row36647Orientation.signs 8 67 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a4 box36647_13_gram941_run24_eq (run_from_eq row36647Orientation.signs 8 59 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a8 box36647_13_gram941_run32_eq (run_from_eq row36647Orientation.signs 8 51 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475 box36647_13_gram941_run40_eq (run_from_eq row36647Orientation.signs 8 43 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120 box36647_13_gram941_run48_eq (run_from_eq row36647Orientation.signs 8 35 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a4 box36647_13_gram941_run56_eq (run_from_eq row36647Orientation.signs 8 27 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120 box36647_13_gram941_run64_eq (run_from_eq row36647Orientation.signs 8 19 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254 box36647_13_gram941_run72_eq (run_from_eq row36647Orientation.signs 8 11 0x2175216561846573726371638653538263726152653276913120321063a86587537682763176 box36647_13_gram941_run80_eq (run_from_eq row36647Orientation.signs 8 3 0x21752165618465737263716386535382637261526532 box36647_13_gram941_run88_eq (box36647_13_gram941_run96_eq))))))))))))

def box36647_13_gram941 : Tree 11 := .close 99 0x2175216561846573726371638653538263726152653276913120321063a865875376827631762176728586758765716591a461848254716386726372873276914251a3413120321063a831762176a4758765716591a482544382a34276914381746142513120321063a882a631762176a3854285a475716591a47691746186418541312063a853a782a621a6a3856385a475716591a461848164a7917691a96174618641854181a953a7a385a475716598a486a491a461a48594986495a1a7917691a9617461
private theorem box36647_13_gram941_checked : box36647_13_gram941.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram940_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram941_run (by decide +kernel)

private def box36647_13_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram940_right.bind (run row36647Orientation.signs 4 0x61a561a4a164a461))).map Grid.toRows)
private def box36647_13_gram942_run0 : Option (Grid 11) := box36647_13_gram942_run0Rows.map Grid.ofRows
private theorem box36647_13_gram942_run0_eq : (box36647_13_gram940_right.bind (run row36647Orientation.signs 4 0x61a561a4a164a461)) = box36647_13_gram942_run0 := by decide +kernel

private theorem box36647_13_gram942_run : box36647_13_gram940_right.bind (run row36647Orientation.signs 4 0x61a561a4a164a461) = box36647_13_gram942_run0 :=
  box36647_13_gram942_run0_eq

def box36647_13_gram942 : Tree 11 := .close 4 0x61a561a4a164a461
private theorem box36647_13_gram942_checked : box36647_13_gram942.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram940_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram942_run (by decide +kernel)

def box36647_13_gram940 : Tree 11 := .split 68 0x53a7a385a475716598a491a461a4859495a1a7917691a9617461a475716598a491a461a4769174619541a475716591a461a4a79176917461a475716591a47691a961746191a461a47691a475716576917461716576917165a79176917165769191a471546152a961745121a661a47694619471546152745121a9927691a4915481547154a4517451 4 6 (-125969007956764) box36647_13_gram941 box36647_13_gram942
private theorem box36647_13_gram940_checked : box36647_13_gram940.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram934_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram940_run box36647_13_gram940_left_eq box36647_13_gram940_right_eq box36647_13_gram941_checked box36647_13_gram942_checked

def box36647_13_gram934 : Tree 11 := .split 1 0xa265 4 5 (175480232555112) box36647_13_gram935 box36647_13_gram940
private theorem box36647_13_gram934_checked : box36647_13_gram934.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram930_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram934_run box36647_13_gram934_left_eq box36647_13_gram934_right_eq box36647_13_gram935_checked box36647_13_gram940_checked

def box36647_13_gram930 : Tree 11 := .split 1 0xa964 5 6 (51702171059239) box36647_13_gram931 box36647_13_gram934
theorem box36647_13_gram930_checked : box36647_13_gram930.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram902_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram930_run box36647_13_gram930_left_eq box36647_13_gram930_right_eq box36647_13_gram931_checked box36647_13_gram934_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
