module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

/-! # Gram checks for row 18909 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram1_left.bind (run row18909Orientation.signs 2 0x63979531))).map Grid.toRows)
private def box18909_2_gram2_run0 : Option (Grid 12) := box18909_2_gram2_run0Rows.map Grid.ofRows
private theorem box18909_2_gram2_run0_eq : (box18909_2_gram1_left.bind (run row18909Orientation.signs 2 0x63979531)) = box18909_2_gram2_run0 := by decide +kernel

private theorem box18909_2_gram2_run : box18909_2_gram1_left.bind (run row18909Orientation.signs 2 0x63979531) = box18909_2_gram2_run0 :=
  box18909_2_gram2_run0_eq

private def box18909_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram2_run0 0 0 5 9 (3451068281735) false).map Grid.toRows)
private def box18909_2_gram2_left : Option (Grid 12) := box18909_2_gram2_leftRows.map Grid.ofRows
private theorem box18909_2_gram2_left_eq : splitChild? row18909Orientation.signs box18909_2_gram2_run0 0 0 5 9 (3451068281735) false = box18909_2_gram2_left := by decide +kernel

private def box18909_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram2_run0 0 0 5 9 (3451068281735) true).map Grid.toRows)
private def box18909_2_gram2_right : Option (Grid 12) := box18909_2_gram2_rightRows.map Grid.ofRows
private theorem box18909_2_gram2_right_eq : splitChild? row18909Orientation.signs box18909_2_gram2_run0 0 0 5 9 (3451068281735) true = box18909_2_gram2_right := by decide +kernel

private def box18909_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram2_left.bind (run row18909Orientation.signs 5 0x50319153539191539351))).map Grid.toRows)
private def box18909_2_gram3_run0 : Option (Grid 12) := box18909_2_gram3_run0Rows.map Grid.ofRows
private theorem box18909_2_gram3_run0_eq : (box18909_2_gram2_left.bind (run row18909Orientation.signs 5 0x50319153539191539351)) = box18909_2_gram3_run0 := by decide +kernel

private theorem box18909_2_gram3_run : box18909_2_gram2_left.bind (run row18909Orientation.signs 5 0x50319153539191539351) = box18909_2_gram3_run0 :=
  box18909_2_gram3_run0_eq

private def box18909_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram3_run0 0 0 5 9 (-19928891677912) false).map Grid.toRows)
private def box18909_2_gram3_left : Option (Grid 12) := box18909_2_gram3_leftRows.map Grid.ofRows
private theorem box18909_2_gram3_left_eq : splitChild? row18909Orientation.signs box18909_2_gram3_run0 0 0 5 9 (-19928891677912) false = box18909_2_gram3_left := by decide +kernel

private def box18909_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram3_run0 0 0 5 9 (-19928891677912) true).map Grid.toRows)
private def box18909_2_gram3_right : Option (Grid 12) := box18909_2_gram3_rightRows.map Grid.ofRows
private theorem box18909_2_gram3_right_eq : splitChild? row18909Orientation.signs box18909_2_gram3_run0 0 0 5 9 (-19928891677912) true = box18909_2_gram3_right := by decide +kernel

private def box18909_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram3_left.bind (run row18909Orientation.signs 12 0x653263903210329665936093925321539053539193519051))).map Grid.toRows)
private def box18909_2_gram4_run0 : Option (Grid 12) := box18909_2_gram4_run0Rows.map Grid.ofRows
private theorem box18909_2_gram4_run0_eq : (box18909_2_gram3_left.bind (run row18909Orientation.signs 12 0x653263903210329665936093925321539053539193519051)) = box18909_2_gram4_run0 := by decide +kernel

private theorem box18909_2_gram4_run : box18909_2_gram3_left.bind (run row18909Orientation.signs 12 0x653263903210329665936093925321539053539193519051) = box18909_2_gram4_run0 :=
  box18909_2_gram4_run0_eq

def box18909_2_gram4 : Tree 12 := .close 12 0x653263903210329665936093925321539053539193519051
private theorem box18909_2_gram4_checked : box18909_2_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram4_run (by decide +kernel)

private theorem box18909_2_gram5_run : box18909_2_gram3_right.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram3_right :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram3_right

private def box18909_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram3_right 0 0 1 9 (37293431807975) false).map Grid.toRows)
private def box18909_2_gram5_left : Option (Grid 12) := box18909_2_gram5_leftRows.map Grid.ofRows
private theorem box18909_2_gram5_left_eq : splitChild? row18909Orientation.signs box18909_2_gram3_right 0 0 1 9 (37293431807975) false = box18909_2_gram5_left := by decide +kernel

private def box18909_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram3_right 0 0 1 9 (37293431807975) true).map Grid.toRows)
private def box18909_2_gram5_right : Option (Grid 12) := box18909_2_gram5_rightRows.map Grid.ofRows
private theorem box18909_2_gram5_right_eq : splitChild? row18909Orientation.signs box18909_2_gram3_right 0 0 1 9 (37293431807975) true = box18909_2_gram5_right := by decide +kernel

private def box18909_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram5_left.bind (run row18909Orientation.signs 12 0x653265913210219663956195925361526532639061949051))).map Grid.toRows)
private def box18909_2_gram6_run0 : Option (Grid 12) := box18909_2_gram6_run0Rows.map Grid.ofRows
private theorem box18909_2_gram6_run0_eq : (box18909_2_gram5_left.bind (run row18909Orientation.signs 12 0x653265913210219663956195925361526532639061949051)) = box18909_2_gram6_run0 := by decide +kernel

private theorem box18909_2_gram6_run : box18909_2_gram5_left.bind (run row18909Orientation.signs 12 0x653265913210219663956195925361526532639061949051) = box18909_2_gram6_run0 :=
  box18909_2_gram6_run0_eq

def box18909_2_gram6 : Tree 12 := .close 12 0x653265913210219663956195925361526532639061949051
private theorem box18909_2_gram6_checked : box18909_2_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram6_run (by decide +kernel)

private def box18909_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram5_right.bind (run row18909Orientation.signs 5 0x31203296925321539351))).map Grid.toRows)
private def box18909_2_gram7_run0 : Option (Grid 12) := box18909_2_gram7_run0Rows.map Grid.ofRows
private theorem box18909_2_gram7_run0_eq : (box18909_2_gram5_right.bind (run row18909Orientation.signs 5 0x31203296925321539351)) = box18909_2_gram7_run0 := by decide +kernel

private theorem box18909_2_gram7_run : box18909_2_gram5_right.bind (run row18909Orientation.signs 5 0x31203296925321539351) = box18909_2_gram7_run0 :=
  box18909_2_gram7_run0_eq

def box18909_2_gram7 : Tree 12 := .close 5 0x31203296925321539351
private theorem box18909_2_gram7_checked : box18909_2_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram7_run (by decide +kernel)

def box18909_2_gram5 : Tree 12 := .split 0 0x0 1 9 (37293431807975) box18909_2_gram6 box18909_2_gram7
private theorem box18909_2_gram5_checked : box18909_2_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram5_run box18909_2_gram5_left_eq box18909_2_gram5_right_eq box18909_2_gram6_checked box18909_2_gram7_checked

def box18909_2_gram3 : Tree 12 := .split 5 0x50319153539191539351 5 9 (-19928891677912) box18909_2_gram4 box18909_2_gram5
private theorem box18909_2_gram3_checked : box18909_2_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram3_run box18909_2_gram3_left_eq box18909_2_gram3_right_eq box18909_2_gram4_checked box18909_2_gram5_checked

private def box18909_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram2_right.bind (run row18909Orientation.signs 1 0x9153))).map Grid.toRows)
private def box18909_2_gram8_run0 : Option (Grid 12) := box18909_2_gram8_run0Rows.map Grid.ofRows
private theorem box18909_2_gram8_run0_eq : (box18909_2_gram2_right.bind (run row18909Orientation.signs 1 0x9153)) = box18909_2_gram8_run0 := by decide +kernel

private theorem box18909_2_gram8_run : box18909_2_gram2_right.bind (run row18909Orientation.signs 1 0x9153) = box18909_2_gram8_run0 :=
  box18909_2_gram8_run0_eq

private def box18909_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram8_run0 0 0 1 9 (60382190613101) false).map Grid.toRows)
private def box18909_2_gram8_left : Option (Grid 12) := box18909_2_gram8_leftRows.map Grid.ofRows
private theorem box18909_2_gram8_left_eq : splitChild? row18909Orientation.signs box18909_2_gram8_run0 0 0 1 9 (60382190613101) false = box18909_2_gram8_left := by decide +kernel

private def box18909_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram8_run0 0 0 1 9 (60382190613101) true).map Grid.toRows)
private def box18909_2_gram8_right : Option (Grid 12) := box18909_2_gram8_rightRows.map Grid.ofRows
private theorem box18909_2_gram8_right_eq : splitChild? row18909Orientation.signs box18909_2_gram8_run0 0 0 1 9 (60382190613101) true = box18909_2_gram8_right := by decide +kernel

private def box18909_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram8_left.bind (run row18909Orientation.signs 3 0x619475914391))).map Grid.toRows)
private def box18909_2_gram9_run0 : Option (Grid 12) := box18909_2_gram9_run0Rows.map Grid.ofRows
private theorem box18909_2_gram9_run0_eq : (box18909_2_gram8_left.bind (run row18909Orientation.signs 3 0x619475914391)) = box18909_2_gram9_run0 := by decide +kernel

private theorem box18909_2_gram9_run : box18909_2_gram8_left.bind (run row18909Orientation.signs 3 0x619475914391) = box18909_2_gram9_run0 :=
  box18909_2_gram9_run0_eq

private def box18909_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram9_run0 0 0 3 9 (-136575829912752) false).map Grid.toRows)
private def box18909_2_gram9_left : Option (Grid 12) := box18909_2_gram9_leftRows.map Grid.ofRows
private theorem box18909_2_gram9_left_eq : splitChild? row18909Orientation.signs box18909_2_gram9_run0 0 0 3 9 (-136575829912752) false = box18909_2_gram9_left := by decide +kernel

private def box18909_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram9_run0 0 0 3 9 (-136575829912752) true).map Grid.toRows)
private def box18909_2_gram9_right : Option (Grid 12) := box18909_2_gram9_rightRows.map Grid.ofRows
private theorem box18909_2_gram9_right_eq : splitChild? row18909Orientation.signs box18909_2_gram9_run0 0 0 3 9 (-136575829912752) true = box18909_2_gram9_right := by decide +kernel

private def box18909_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram9_left.bind (run row18909Orientation.signs 13 0x2153605260329351854150316397a17575938193539198319531))).map Grid.toRows)
private def box18909_2_gram10_run0 : Option (Grid 12) := box18909_2_gram10_run0Rows.map Grid.ofRows
private theorem box18909_2_gram10_run0_eq : (box18909_2_gram9_left.bind (run row18909Orientation.signs 13 0x2153605260329351854150316397a17575938193539198319531)) = box18909_2_gram10_run0 := by decide +kernel

private theorem box18909_2_gram10_run : box18909_2_gram9_left.bind (run row18909Orientation.signs 13 0x2153605260329351854150316397a17575938193539198319531) = box18909_2_gram10_run0 :=
  box18909_2_gram10_run0_eq

private def box18909_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram10_run0 0 0 1 9 (38067860268493) false).map Grid.toRows)
private def box18909_2_gram10_left : Option (Grid 12) := box18909_2_gram10_leftRows.map Grid.ofRows
private theorem box18909_2_gram10_left_eq : splitChild? row18909Orientation.signs box18909_2_gram10_run0 0 0 1 9 (38067860268493) false = box18909_2_gram10_left := by decide +kernel

private def box18909_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram10_run0 0 0 1 9 (38067860268493) true).map Grid.toRows)
private def box18909_2_gram10_right : Option (Grid 12) := box18909_2_gram10_rightRows.map Grid.ofRows
private theorem box18909_2_gram10_right_eq : splitChild? row18909Orientation.signs box18909_2_gram10_run0 0 0 1 9 (38067860268493) true = box18909_2_gram10_right := by decide +kernel

private def box18909_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram10_left.bind (run row18909Orientation.signs 32 0xa8b6a8958695a975a675986585947563546398536372653275a172a176918591a291a971438032402130a6b842969276a89586956395a1956195726398536453925342536372653276918591a9719351405154316390617032107296a195619470936093726398539253215381436052769185916591549153914391a971905190312130632061203210))).map Grid.toRows)
private def box18909_2_gram11_run0 : Option (Grid 12) := box18909_2_gram11_run0Rows.map Grid.ofRows
private theorem box18909_2_gram11_run0_eq : (box18909_2_gram10_left.bind (run row18909Orientation.signs 32 0xa8b6a8958695a975a675986585947563546398536372653275a172a176918591a291a971438032402130a6b842969276a89586956395a1956195726398536453925342536372653276918591a9719351405154316390617032107296a195619470936093726398539253215381436052769185916591549153914391a971905190312130632061203210)) = box18909_2_gram11_run0 := by decide +kernel

private def box18909_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram11_run0.bind (run row18909Orientation.signs 32 0xa8b6a8958695a975a675986585947563546398536372653275a172a176918591a291a971438032402130a6b842969276a89586956395a195619572639853645392534253637265327691))).map Grid.toRows)
private def box18909_2_gram11_run32 : Option (Grid 12) := box18909_2_gram11_run32Rows.map Grid.ofRows
private theorem box18909_2_gram11_run32_eq : (box18909_2_gram11_run0.bind (run row18909Orientation.signs 32 0xa8b6a8958695a975a675986585947563546398536372653275a172a176918591a291a971438032402130a6b842969276a89586956395a195619572639853645392534253637265327691)) = box18909_2_gram11_run32 := by decide +kernel

private def box18909_2_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram11_run32.bind (run row18909Orientation.signs 5 0xa8b6a8958695a975a675))).map Grid.toRows)
private def box18909_2_gram11_run64 : Option (Grid 12) := box18909_2_gram11_run64Rows.map Grid.ofRows
private theorem box18909_2_gram11_run64_eq : (box18909_2_gram11_run32.bind (run row18909Orientation.signs 5 0xa8b6a8958695a975a675)) = box18909_2_gram11_run64 := by decide +kernel

private theorem box18909_2_gram11_run : box18909_2_gram10_left.bind (run row18909Orientation.signs 69 0xa8b6a8958695a975a675986585947563546398536372653275a172a176918591a291a971438032402130a6b842969276a89586956395a1956195726398536453925342536372653276918591a9719351405154316390617032107296a195619470936093726398539253215381436052769185916591549153914391a971905190312130632061203210) = box18909_2_gram11_run64 :=
  run_from_eq row18909Orientation.signs 32 37 0xa8b6a8958695a975a675986585947563546398536372653275a172a176918591a291a971438032402130a6b842969276a89586956395a1956195726398536453925342536372653276918591a9719351405154316390617032107296a195619470936093726398539253215381436052769185916591549153914391a971905190312130632061203210 box18909_2_gram11_run0_eq (run_from_eq row18909Orientation.signs 32 5 0xa8b6a8958695a975a675986585947563546398536372653275a172a176918591a291a971438032402130a6b842969276a89586956395a195619572639853645392534253637265327691 box18909_2_gram11_run32_eq (box18909_2_gram11_run64_eq))

def box18909_2_gram11 : Tree 12 := .close 69 0xa8b6a8958695a975a675986585947563546398536372653275a172a176918591a291a971438032402130a6b842969276a89586956395a1956195726398536453925342536372653276918591a9719351405154316390617032107296a195619470936093726398539253215381436052769185916591549153914391a971905190312130632061203210
private theorem box18909_2_gram11_checked : box18909_2_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram11_run (by decide +kernel)

private def box18909_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram10_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_2_gram12_run0 : Option (Grid 12) := box18909_2_gram12_run0Rows.map Grid.ofRows
private theorem box18909_2_gram12_run0_eq : (box18909_2_gram10_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_2_gram12_run0 := by decide +kernel

private theorem box18909_2_gram12_run : box18909_2_gram10_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_2_gram12_run0 :=
  box18909_2_gram12_run0_eq

def box18909_2_gram12 : Tree 12 := .close 1 0x9531
private theorem box18909_2_gram12_checked : box18909_2_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram12_run (by decide +kernel)

def box18909_2_gram10 : Tree 12 := .split 13 0x2153605260329351854150316397a17575938193539198319531 1 9 (38067860268493) box18909_2_gram11 box18909_2_gram12
private theorem box18909_2_gram10_checked : box18909_2_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram10_run box18909_2_gram10_left_eq box18909_2_gram10_right_eq box18909_2_gram11_checked box18909_2_gram12_checked

private def box18909_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram9_right.bind (run row18909Orientation.signs 5 0xa9717296a17575939253))).map Grid.toRows)
private def box18909_2_gram13_run0 : Option (Grid 12) := box18909_2_gram13_run0Rows.map Grid.ofRows
private theorem box18909_2_gram13_run0_eq : (box18909_2_gram9_right.bind (run row18909Orientation.signs 5 0xa9717296a17575939253)) = box18909_2_gram13_run0 := by decide +kernel

private theorem box18909_2_gram13_run : box18909_2_gram9_right.bind (run row18909Orientation.signs 5 0xa9717296a17575939253) = box18909_2_gram13_run0 :=
  box18909_2_gram13_run0_eq

private def box18909_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram13_run0 0 0 5 9 (26831028241381) false).map Grid.toRows)
private def box18909_2_gram13_left : Option (Grid 12) := box18909_2_gram13_leftRows.map Grid.ofRows
private theorem box18909_2_gram13_left_eq : splitChild? row18909Orientation.signs box18909_2_gram13_run0 0 0 5 9 (26831028241381) false = box18909_2_gram13_left := by decide +kernel

private def box18909_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram13_run0 0 0 5 9 (26831028241381) true).map Grid.toRows)
private def box18909_2_gram13_right : Option (Grid 12) := box18909_2_gram13_rightRows.map Grid.ofRows
private theorem box18909_2_gram13_right_eq : splitChild? row18909Orientation.signs box18909_2_gram13_run0 0 0 5 9 (26831028241381) true = box18909_2_gram13_right := by decide +kernel

private def box18909_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram13_left.bind (run row18909Orientation.signs 2 0x85415491))).map Grid.toRows)
private def box18909_2_gram14_run0 : Option (Grid 12) := box18909_2_gram14_run0Rows.map Grid.ofRows
private theorem box18909_2_gram14_run0_eq : (box18909_2_gram13_left.bind (run row18909Orientation.signs 2 0x85415491)) = box18909_2_gram14_run0 := by decide +kernel

private theorem box18909_2_gram14_run : box18909_2_gram13_left.bind (run row18909Orientation.signs 2 0x85415491) = box18909_2_gram14_run0 :=
  box18909_2_gram14_run0_eq

private def box18909_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram14_run0 0 0 1 9 (38067860268493) false).map Grid.toRows)
private def box18909_2_gram14_left : Option (Grid 12) := box18909_2_gram14_leftRows.map Grid.ofRows
private theorem box18909_2_gram14_left_eq : splitChild? row18909Orientation.signs box18909_2_gram14_run0 0 0 1 9 (38067860268493) false = box18909_2_gram14_left := by decide +kernel

private def box18909_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram14_run0 0 0 1 9 (38067860268493) true).map Grid.toRows)
private def box18909_2_gram14_right : Option (Grid 12) := box18909_2_gram14_rightRows.map Grid.ofRows
private theorem box18909_2_gram14_right_eq : splitChild? row18909Orientation.signs box18909_2_gram14_run0 0 0 1 9 (38067860268493) true = box18909_2_gram14_right := by decide +kernel

private def box18909_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram14_left.bind (run row18909Orientation.signs 28 0x82b6b29692768695b26592658594546372636532769165918231213032102196639561959853925361526532639061948143539143919051))).map Grid.toRows)
private def box18909_2_gram15_run0 : Option (Grid 12) := box18909_2_gram15_run0Rows.map Grid.ofRows
private theorem box18909_2_gram15_run0_eq : (box18909_2_gram14_left.bind (run row18909Orientation.signs 28 0x82b6b29692768695b26592658594546372636532769165918231213032102196639561959853925361526532639061948143539143919051)) = box18909_2_gram15_run0 := by decide +kernel

private theorem box18909_2_gram15_run : box18909_2_gram14_left.bind (run row18909Orientation.signs 28 0x82b6b29692768695b26592658594546372636532769165918231213032102196639561959853925361526532639061948143539143919051) = box18909_2_gram15_run0 :=
  box18909_2_gram15_run0_eq

def box18909_2_gram15 : Tree 12 := .close 28 0x82b6b29692768695b26592658594546372636532769165918231213032102196639561959853925361526532639061948143539143919051
private theorem box18909_2_gram15_checked : box18909_2_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram15_run (by decide +kernel)

private def box18909_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram14_right.bind (run row18909Orientation.signs 7 0x6594645365326390549193519051))).map Grid.toRows)
private def box18909_2_gram16_run0 : Option (Grid 12) := box18909_2_gram16_run0Rows.map Grid.ofRows
private theorem box18909_2_gram16_run0_eq : (box18909_2_gram14_right.bind (run row18909Orientation.signs 7 0x6594645365326390549193519051)) = box18909_2_gram16_run0 := by decide +kernel

private theorem box18909_2_gram16_run : box18909_2_gram14_right.bind (run row18909Orientation.signs 7 0x6594645365326390549193519051) = box18909_2_gram16_run0 :=
  box18909_2_gram16_run0_eq

def box18909_2_gram16 : Tree 12 := .close 7 0x6594645365326390549193519051
private theorem box18909_2_gram16_checked : box18909_2_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram16_run (by decide +kernel)

def box18909_2_gram14 : Tree 12 := .split 2 0x85415491 1 9 (38067860268493) box18909_2_gram15 box18909_2_gram16
private theorem box18909_2_gram14_checked : box18909_2_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram14_run box18909_2_gram14_left_eq box18909_2_gram14_right_eq box18909_2_gram15_checked box18909_2_gram16_checked

private def box18909_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram13_right.bind (run row18909Orientation.signs 32 0xa8b6a895869598656532a6918591a971321086ba85a981a9a6b8a8b6219692a5a8958695a1956195986585946184985381436532a691a9718541432121303210219692a58695a195618498538143a971854143214296927692a586957695a195859472639853814375a1a971a27185414321429692767695a1958653814375a172a1a971a27154966495a1958594726398537691a971a671643154966395a1956195769364536532a9716395a19561526532a97185416390a195759354919051))).map Grid.toRows)
private def box18909_2_gram17_run0 : Option (Grid 12) := box18909_2_gram17_run0Rows.map Grid.ofRows
private theorem box18909_2_gram17_run0_eq : (box18909_2_gram13_right.bind (run row18909Orientation.signs 32 0xa8b6a895869598656532a6918591a971321086ba85a981a9a6b8a8b6219692a5a8958695a1956195986585946184985381436532a691a9718541432121303210219692a58695a195618498538143a971854143214296927692a586957695a195859472639853814375a1a971a27185414321429692767695a1958653814375a172a1a971a27154966495a1958594726398537691a971a671643154966395a1956195769364536532a9716395a19561526532a97185416390a195759354919051)) = box18909_2_gram17_run0 := by decide +kernel

private def box18909_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram17_run0.bind (run row18909Orientation.signs 32 0xa8b6a895869598656532a6918591a971321086ba85a981a9a6b8a8b6219692a5a8958695a1956195986585946184985381436532a691a9718541432121303210219692a58695a195618498538143a971854143214296927692a586957695a195859472639853814375a1a971a27185414321429692767695a1958653814375a1))).map Grid.toRows)
private def box18909_2_gram17_run32 : Option (Grid 12) := box18909_2_gram17_run32Rows.map Grid.ofRows
private theorem box18909_2_gram17_run32_eq : (box18909_2_gram17_run0.bind (run row18909Orientation.signs 32 0xa8b6a895869598656532a6918591a971321086ba85a981a9a6b8a8b6219692a5a8958695a1956195986585946184985381436532a691a9718541432121303210219692a58695a195618498538143a971854143214296927692a586957695a195859472639853814375a1a971a27185414321429692767695a1958653814375a1)) = box18909_2_gram17_run32 := by decide +kernel

private def box18909_2_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram17_run32.bind (run row18909Orientation.signs 32 0xa8b6a895869598656532a6918591a971321086ba85a981a9a6b8a8b6219692a5a8958695a1956195986585946184985381436532a691a9718541432121303210))).map Grid.toRows)
private def box18909_2_gram17_run64 : Option (Grid 12) := box18909_2_gram17_run64Rows.map Grid.ofRows
private theorem box18909_2_gram17_run64_eq : (box18909_2_gram17_run32.bind (run row18909Orientation.signs 32 0xa8b6a895869598656532a6918591a971321086ba85a981a9a6b8a8b6219692a5a8958695a1956195986585946184985381436532a691a9718541432121303210)) = box18909_2_gram17_run64 := by decide +kernel

private theorem box18909_2_gram17_run : box18909_2_gram13_right.bind (run row18909Orientation.signs 96 0xa8b6a895869598656532a6918591a971321086ba85a981a9a6b8a8b6219692a5a8958695a1956195986585946184985381436532a691a9718541432121303210219692a58695a195618498538143a971854143214296927692a586957695a195859472639853814375a1a971a27185414321429692767695a1958653814375a172a1a971a27154966495a1958594726398537691a971a671643154966395a1956195769364536532a9716395a19561526532a97185416390a195759354919051) = box18909_2_gram17_run64 :=
  run_from_eq row18909Orientation.signs 32 64 0xa8b6a895869598656532a6918591a971321086ba85a981a9a6b8a8b6219692a5a8958695a1956195986585946184985381436532a691a9718541432121303210219692a58695a195618498538143a971854143214296927692a586957695a195859472639853814375a1a971a27185414321429692767695a1958653814375a172a1a971a27154966495a1958594726398537691a971a671643154966395a1956195769364536532a9716395a19561526532a97185416390a195759354919051 box18909_2_gram17_run0_eq (run_from_eq row18909Orientation.signs 32 32 0xa8b6a895869598656532a6918591a971321086ba85a981a9a6b8a8b6219692a5a8958695a1956195986585946184985381436532a691a9718541432121303210219692a58695a195618498538143a971854143214296927692a586957695a195859472639853814375a1a971a27185414321429692767695a1958653814375a1 box18909_2_gram17_run32_eq (box18909_2_gram17_run64_eq))

def box18909_2_gram17 : Tree 12 := .close 96 0xa8b6a895869598656532a6918591a971321086ba85a981a9a6b8a8b6219692a5a8958695a1956195986585946184985381436532a691a9718541432121303210219692a58695a195618498538143a971854143214296927692a586957695a195859472639853814375a1a971a27185414321429692767695a1958653814375a172a1a971a27154966495a1958594726398537691a971a671643154966395a1956195769364536532a9716395a19561526532a97185416390a195759354919051
private theorem box18909_2_gram17_checked : box18909_2_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram17_run (by decide +kernel)

def box18909_2_gram13 : Tree 12 := .split 5 0xa9717296a17575939253 5 9 (26831028241381) box18909_2_gram14 box18909_2_gram17
private theorem box18909_2_gram13_checked : box18909_2_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram13_run box18909_2_gram13_left_eq box18909_2_gram13_right_eq box18909_2_gram14_checked box18909_2_gram17_checked

def box18909_2_gram9 : Tree 12 := .split 3 0x619475914391 3 9 (-136575829912752) box18909_2_gram10 box18909_2_gram13
private theorem box18909_2_gram9_checked : box18909_2_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram9_run box18909_2_gram9_left_eq box18909_2_gram9_right_eq box18909_2_gram10_checked box18909_2_gram13_checked

private def box18909_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram8_right.bind (run row18909Orientation.signs 25 0x6354546364536543639265325491539143919351435154316390321043956093925391532153905354915391935190519531))).map Grid.toRows)
private def box18909_2_gram18_run0 : Option (Grid 12) := box18909_2_gram18_run0Rows.map Grid.ofRows
private theorem box18909_2_gram18_run0_eq : (box18909_2_gram8_right.bind (run row18909Orientation.signs 25 0x6354546364536543639265325491539143919351435154316390321043956093925391532153905354915391935190519531)) = box18909_2_gram18_run0 := by decide +kernel

private theorem box18909_2_gram18_run : box18909_2_gram8_right.bind (run row18909Orientation.signs 25 0x6354546364536543639265325491539143919351435154316390321043956093925391532153905354915391935190519531) = box18909_2_gram18_run0 :=
  box18909_2_gram18_run0_eq

def box18909_2_gram18 : Tree 12 := .close 25 0x6354546364536543639265325491539143919351435154316390321043956093925391532153905354915391935190519531
private theorem box18909_2_gram18_checked : box18909_2_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram18_run (by decide +kernel)

def box18909_2_gram8 : Tree 12 := .split 1 0x9153 1 9 (60382190613101) box18909_2_gram9 box18909_2_gram18
private theorem box18909_2_gram8_checked : box18909_2_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram8_run box18909_2_gram8_left_eq box18909_2_gram8_right_eq box18909_2_gram9_checked box18909_2_gram18_checked

def box18909_2_gram2 : Tree 12 := .split 2 0x63979531 5 9 (3451068281735) box18909_2_gram3 box18909_2_gram8
theorem box18909_2_gram2_checked : box18909_2_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram2_run box18909_2_gram2_left_eq box18909_2_gram2_right_eq box18909_2_gram3_checked box18909_2_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
