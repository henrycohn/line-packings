module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

/-! # Gram checks for row 18909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram20_left.bind (run row18909Orientation.signs 3 0x925343515491))).map Grid.toRows)
private def box18909_1_gram21_run0 : Option (Grid 12) := box18909_1_gram21_run0Rows.map Grid.ofRows
private theorem box18909_1_gram21_run0_eq : (box18909_1_gram20_left.bind (run row18909Orientation.signs 3 0x925343515491)) = box18909_1_gram21_run0 := by decide +kernel

private theorem box18909_1_gram21_run : box18909_1_gram20_left.bind (run row18909Orientation.signs 3 0x925343515491) = box18909_1_gram21_run0 :=
  box18909_1_gram21_run0_eq

private def box18909_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram21_run0 0 0 3 9 (-56740196642837) false).map Grid.toRows)
private def box18909_1_gram21_left : Option (Grid 12) := box18909_1_gram21_leftRows.map Grid.ofRows
private theorem box18909_1_gram21_left_eq : splitChild? row18909Orientation.signs box18909_1_gram21_run0 0 0 3 9 (-56740196642837) false = box18909_1_gram21_left := by decide +kernel

private def box18909_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram21_run0 0 0 3 9 (-56740196642837) true).map Grid.toRows)
private def box18909_1_gram21_right : Option (Grid 12) := box18909_1_gram21_rightRows.map Grid.ofRows
private theorem box18909_1_gram21_right_eq : splitChild? row18909Orientation.signs box18909_1_gram21_run0 0 0 3 9 (-56740196642837) true = box18909_1_gram21_right := by decide +kernel

private def box18909_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram21_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_1_gram22_run0 : Option (Grid 12) := box18909_1_gram22_run0Rows.map Grid.ofRows
private theorem box18909_1_gram22_run0_eq : (box18909_1_gram21_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_1_gram22_run0 := by decide +kernel

private theorem box18909_1_gram22_run : box18909_1_gram21_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_1_gram22_run0 :=
  box18909_1_gram22_run0_eq

private def box18909_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram22_run0 0 0 1 9 (46793312921539) false).map Grid.toRows)
private def box18909_1_gram22_left : Option (Grid 12) := box18909_1_gram22_leftRows.map Grid.ofRows
private theorem box18909_1_gram22_left_eq : splitChild? row18909Orientation.signs box18909_1_gram22_run0 0 0 1 9 (46793312921539) false = box18909_1_gram22_left := by decide +kernel

private def box18909_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram22_run0 0 0 1 9 (46793312921539) true).map Grid.toRows)
private def box18909_1_gram22_right : Option (Grid 12) := box18909_1_gram22_rightRows.map Grid.ofRows
private theorem box18909_1_gram22_right_eq : splitChild? row18909Orientation.signs box18909_1_gram22_run0 0 0 1 9 (46793312921539) true = box18909_1_gram22_right := by decide +kernel

private def box18909_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram22_left.bind (run row18909Orientation.signs 8 0x60929253953261945391439172919031))).map Grid.toRows)
private def box18909_1_gram23_run0 : Option (Grid 12) := box18909_1_gram23_run0Rows.map Grid.ofRows
private theorem box18909_1_gram23_run0_eq : (box18909_1_gram22_left.bind (run row18909Orientation.signs 8 0x60929253953261945391439172919031)) = box18909_1_gram23_run0 := by decide +kernel

private theorem box18909_1_gram23_run : box18909_1_gram22_left.bind (run row18909Orientation.signs 8 0x60929253953261945391439172919031) = box18909_1_gram23_run0 :=
  box18909_1_gram23_run0_eq

private def box18909_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram23_run0 0 0 5 9 (-31016668113900) false).map Grid.toRows)
private def box18909_1_gram23_left : Option (Grid 12) := box18909_1_gram23_leftRows.map Grid.ofRows
private theorem box18909_1_gram23_left_eq : splitChild? row18909Orientation.signs box18909_1_gram23_run0 0 0 5 9 (-31016668113900) false = box18909_1_gram23_left := by decide +kernel

private def box18909_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram23_run0 0 0 5 9 (-31016668113900) true).map Grid.toRows)
private def box18909_1_gram23_right : Option (Grid 12) := box18909_1_gram23_rightRows.map Grid.ofRows
private theorem box18909_1_gram23_right_eq : splitChild? row18909Orientation.signs box18909_1_gram23_run0 0 0 5 9 (-31016668113900) true = box18909_1_gram23_right := by decide +kernel

private def box18909_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram23_left.bind (run row18909Orientation.signs 13 0x9652953265326591321021966372617276917291612021959253))).map Grid.toRows)
private def box18909_1_gram24_run0 : Option (Grid 12) := box18909_1_gram24_run0Rows.map Grid.ofRows
private theorem box18909_1_gram24_run0_eq : (box18909_1_gram23_left.bind (run row18909Orientation.signs 13 0x9652953265326591321021966372617276917291612021959253)) = box18909_1_gram24_run0 := by decide +kernel

private theorem box18909_1_gram24_run : box18909_1_gram23_left.bind (run row18909Orientation.signs 13 0x9652953265326591321021966372617276917291612021959253) = box18909_1_gram24_run0 :=
  box18909_1_gram24_run0_eq

def box18909_1_gram24 : Tree 12 := .close 13 0x9652953265326591321021966372617276917291612021959253
private theorem box18909_1_gram24_checked : box18909_1_gram24.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram24_run (by decide +kernel)

private def box18909_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram23_right.bind (run row18909Orientation.signs 25 0x6183814363524321213032104296219664956195645363526532659121303210219663726172769161207296605265916120))).map Grid.toRows)
private def box18909_1_gram25_run0 : Option (Grid 12) := box18909_1_gram25_run0Rows.map Grid.ofRows
private theorem box18909_1_gram25_run0_eq : (box18909_1_gram23_right.bind (run row18909Orientation.signs 25 0x6183814363524321213032104296219664956195645363526532659121303210219663726172769161207296605265916120)) = box18909_1_gram25_run0 := by decide +kernel

private theorem box18909_1_gram25_run : box18909_1_gram23_right.bind (run row18909Orientation.signs 25 0x6183814363524321213032104296219664956195645363526532659121303210219663726172769161207296605265916120) = box18909_1_gram25_run0 :=
  box18909_1_gram25_run0_eq

def box18909_1_gram25 : Tree 12 := .close 25 0x6183814363524321213032104296219664956195645363526532659121303210219663726172769161207296605265916120
private theorem box18909_1_gram25_checked : box18909_1_gram25.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram25_run (by decide +kernel)

def box18909_1_gram23 : Tree 12 := .split 8 0x60929253953261945391439172919031 5 9 (-31016668113900) box18909_1_gram24 box18909_1_gram25
private theorem box18909_1_gram23_checked : box18909_1_gram23.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram23_run box18909_1_gram23_left_eq box18909_1_gram23_right_eq box18909_1_gram24_checked box18909_1_gram25_checked

private def box18909_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram22_right.bind (run row18909Orientation.signs 25 0x7631762163212130321072962196619464937293619392537253639263903210439592532153905354915391935195319031))).map Grid.toRows)
private def box18909_1_gram26_run0 : Option (Grid 12) := box18909_1_gram26_run0Rows.map Grid.ofRows
private theorem box18909_1_gram26_run0_eq : (box18909_1_gram22_right.bind (run row18909Orientation.signs 25 0x7631762163212130321072962196619464937293619392537253639263903210439592532153905354915391935195319031)) = box18909_1_gram26_run0 := by decide +kernel

private theorem box18909_1_gram26_run : box18909_1_gram22_right.bind (run row18909Orientation.signs 25 0x7631762163212130321072962196619464937293619392537253639263903210439592532153905354915391935195319031) = box18909_1_gram26_run0 :=
  box18909_1_gram26_run0_eq

def box18909_1_gram26 : Tree 12 := .close 25 0x7631762163212130321072962196619464937293619392537253639263903210439592532153905354915391935195319031
private theorem box18909_1_gram26_checked : box18909_1_gram26.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram26_run (by decide +kernel)

def box18909_1_gram22 : Tree 12 := .split 1 0x6397 1 9 (46793312921539) box18909_1_gram23 box18909_1_gram26
private theorem box18909_1_gram22_checked : box18909_1_gram22.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram22_run box18909_1_gram22_left_eq box18909_1_gram22_right_eq box18909_1_gram23_checked box18909_1_gram26_checked

private def box18909_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram21_right.bind (run row18909Orientation.signs 17 0x61727296769161727691729676936493639263906120925360929532925395329031))).map Grid.toRows)
private def box18909_1_gram27_run0 : Option (Grid 12) := box18909_1_gram27_run0Rows.map Grid.ofRows
private theorem box18909_1_gram27_run0_eq : (box18909_1_gram21_right.bind (run row18909Orientation.signs 17 0x61727296769161727691729676936493639263906120925360929532925395329031)) = box18909_1_gram27_run0 := by decide +kernel

private theorem box18909_1_gram27_run : box18909_1_gram21_right.bind (run row18909Orientation.signs 17 0x61727296769161727691729676936493639263906120925360929532925395329031) = box18909_1_gram27_run0 :=
  box18909_1_gram27_run0_eq

private def box18909_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram27_run0 0 0 1 9 (46793312921539) false).map Grid.toRows)
private def box18909_1_gram27_left : Option (Grid 12) := box18909_1_gram27_leftRows.map Grid.ofRows
private theorem box18909_1_gram27_left_eq : splitChild? row18909Orientation.signs box18909_1_gram27_run0 0 0 1 9 (46793312921539) false = box18909_1_gram27_left := by decide +kernel

private def box18909_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram27_run0 0 0 1 9 (46793312921539) true).map Grid.toRows)
private def box18909_1_gram27_right : Option (Grid 12) := box18909_1_gram27_rightRows.map Grid.ofRows
private theorem box18909_1_gram27_right_eq : splitChild? row18909Orientation.signs box18909_1_gram27_run0 0 0 1 9 (46793312921539) true = box18909_1_gram27_right := by decide +kernel

private def box18909_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram27_left.bind (run row18909Orientation.signs 23 0x21303210219661727291213032107296219692536172953276917291213032102130321021966194617276917291))).map Grid.toRows)
private def box18909_1_gram28_run0 : Option (Grid 12) := box18909_1_gram28_run0Rows.map Grid.ofRows
private theorem box18909_1_gram28_run0_eq : (box18909_1_gram27_left.bind (run row18909Orientation.signs 23 0x21303210219661727291213032107296219692536172953276917291213032102130321021966194617276917291)) = box18909_1_gram28_run0 := by decide +kernel

private theorem box18909_1_gram28_run : box18909_1_gram27_left.bind (run row18909Orientation.signs 23 0x21303210219661727291213032107296219692536172953276917291213032102130321021966194617276917291) = box18909_1_gram28_run0 :=
  box18909_1_gram28_run0_eq

private def box18909_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram28_run0 0 0 3 9 (-37220440591951) false).map Grid.toRows)
private def box18909_1_gram28_left : Option (Grid 12) := box18909_1_gram28_leftRows.map Grid.ofRows
private theorem box18909_1_gram28_left_eq : splitChild? row18909Orientation.signs box18909_1_gram28_run0 0 0 3 9 (-37220440591951) false = box18909_1_gram28_left := by decide +kernel

private def box18909_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram28_run0 0 0 3 9 (-37220440591951) true).map Grid.toRows)
private def box18909_1_gram28_right : Option (Grid 12) := box18909_1_gram28_rightRows.map Grid.ofRows
private theorem box18909_1_gram28_right_eq : splitChild? row18909Orientation.signs box18909_1_gram28_run0 0 0 3 9 (-37220440591951) true = box18909_1_gram28_right := by decide +kernel

private def box18909_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram28_left.bind (run row18909Orientation.signs 32 0x219661839253814361727691534143212130321072964296219664956395647572939253617295326532543276916591749174612130321063977296429621967593729371939253617276916491549153914391729121303210))).map Grid.toRows)
private def box18909_1_gram29_run0 : Option (Grid 12) := box18909_1_gram29_run0Rows.map Grid.ofRows
private theorem box18909_1_gram29_run0_eq : (box18909_1_gram28_left.bind (run row18909Orientation.signs 32 0x219661839253814361727691534143212130321072964296219664956395647572939253617295326532543276916591749174612130321063977296429621967593729371939253617276916491549153914391729121303210)) = box18909_1_gram29_run0 := by decide +kernel

private def box18909_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram29_run0.bind (run row18909Orientation.signs 13 0x2196618392538143617276915341432121303210729642962196))).map Grid.toRows)
private def box18909_1_gram29_run32 : Option (Grid 12) := box18909_1_gram29_run32Rows.map Grid.ofRows
private theorem box18909_1_gram29_run32_eq : (box18909_1_gram29_run0.bind (run row18909Orientation.signs 13 0x2196618392538143617276915341432121303210729642962196)) = box18909_1_gram29_run32 := by decide +kernel

private theorem box18909_1_gram29_run : box18909_1_gram28_left.bind (run row18909Orientation.signs 45 0x219661839253814361727691534143212130321072964296219664956395647572939253617295326532543276916591749174612130321063977296429621967593729371939253617276916491549153914391729121303210) = box18909_1_gram29_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x219661839253814361727691534143212130321072964296219664956395647572939253617295326532543276916591749174612130321063977296429621967593729371939253617276916491549153914391729121303210 box18909_1_gram29_run0_eq (box18909_1_gram29_run32_eq)

def box18909_1_gram29 : Tree 12 := .close 45 0x219661839253814361727691534143212130321072964296219664956395647572939253617295326532543276916591749174612130321063977296429621967593729371939253617276916491549153914391729121303210
private theorem box18909_1_gram29_checked : box18909_1_gram29.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram29_run (by decide +kernel)

private def box18909_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram28_right.bind (run row18909Orientation.signs 3 0x619491736491))).map Grid.toRows)
private def box18909_1_gram30_run0 : Option (Grid 12) := box18909_1_gram30_run0Rows.map Grid.ofRows
private theorem box18909_1_gram30_run0_eq : (box18909_1_gram28_right.bind (run row18909Orientation.signs 3 0x619491736491)) = box18909_1_gram30_run0 := by decide +kernel

private theorem box18909_1_gram30_run : box18909_1_gram28_right.bind (run row18909Orientation.signs 3 0x619491736491) = box18909_1_gram30_run0 :=
  box18909_1_gram30_run0_eq

def box18909_1_gram30 : Tree 12 := .close 3 0x619491736491
private theorem box18909_1_gram30_checked : box18909_1_gram30.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram30_run (by decide +kernel)

def box18909_1_gram28 : Tree 12 := .split 23 0x21303210219661727291213032107296219692536172953276917291213032102130321021966194617276917291 3 9 (-37220440591951) box18909_1_gram29 box18909_1_gram30
private theorem box18909_1_gram28_checked : box18909_1_gram28.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram28_run box18909_1_gram28_left_eq box18909_1_gram28_right_eq box18909_1_gram29_checked box18909_1_gram30_checked

private def box18909_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram27_right.bind (run row18909Orientation.signs 15 0x312021966194649361936352659153913210219643959375619454915391))).map Grid.toRows)
private def box18909_1_gram31_run0 : Option (Grid 12) := box18909_1_gram31_run0Rows.map Grid.ofRows
private theorem box18909_1_gram31_run0_eq : (box18909_1_gram27_right.bind (run row18909Orientation.signs 15 0x312021966194649361936352659153913210219643959375619454915391)) = box18909_1_gram31_run0 := by decide +kernel

private theorem box18909_1_gram31_run : box18909_1_gram27_right.bind (run row18909Orientation.signs 15 0x312021966194649361936352659153913210219643959375619454915391) = box18909_1_gram31_run0 :=
  box18909_1_gram31_run0_eq

def box18909_1_gram31 : Tree 12 := .close 15 0x312021966194649361936352659153913210219643959375619454915391
private theorem box18909_1_gram31_checked : box18909_1_gram31.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram31_run (by decide +kernel)

def box18909_1_gram27 : Tree 12 := .split 17 0x61727296769161727691729676936493639263906120925360929532925395329031 1 9 (46793312921539) box18909_1_gram28 box18909_1_gram31
private theorem box18909_1_gram27_checked : box18909_1_gram27.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram27_run box18909_1_gram27_left_eq box18909_1_gram27_right_eq box18909_1_gram28_checked box18909_1_gram31_checked

def box18909_1_gram21 : Tree 12 := .split 3 0x925343515491 3 9 (-56740196642837) box18909_1_gram22 box18909_1_gram27
theorem box18909_1_gram21_checked : box18909_1_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram21_run box18909_1_gram21_left_eq box18909_1_gram21_right_eq box18909_1_gram22_checked box18909_1_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
