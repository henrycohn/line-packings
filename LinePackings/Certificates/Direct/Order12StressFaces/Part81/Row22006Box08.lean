module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22006_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box22006_8_start : Option (Grid 12) := box22006_8_startRows.map Grid.ofRows
private theorem box22006_8_start_eq : (some (angleStart row22006Pattern row22006Cuts (207482242207841, 207851678114774))) = box22006_8_start := by decide +kernel

private def box22006_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_start.bind (run row22006Orientation.signs 13 0x2153805150212130321021532130321073856185946021303210))).map Grid.toRows)
private def box22006_8_gram0_run0 : Option (Grid 12) := box22006_8_gram0_run0Rows.map Grid.ofRows
private theorem box22006_8_gram0_run0_eq : (box22006_8_start.bind (run row22006Orientation.signs 13 0x2153805150212130321021532130321073856185946021303210)) = box22006_8_gram0_run0 := by decide +kernel

private theorem box22006_8_gram0_run : box22006_8_start.bind (run row22006Orientation.signs 13 0x2153805150212130321021532130321073856185946021303210) = box22006_8_gram0_run0 :=
  box22006_8_gram0_run0_eq

private def box22006_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram0_run0 0 0 7 11 (-116128698489512) false).map Grid.toRows)
private def box22006_8_gram0_left : Option (Grid 12) := box22006_8_gram0_leftRows.map Grid.ofRows
private theorem box22006_8_gram0_left_eq : splitChild? row22006Orientation.signs box22006_8_gram0_run0 0 0 7 11 (-116128698489512) false = box22006_8_gram0_left := by decide +kernel

private def box22006_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram0_run0 0 0 7 11 (-116128698489512) true).map Grid.toRows)
private def box22006_8_gram0_right : Option (Grid 12) := box22006_8_gram0_rightRows.map Grid.ofRows
private theorem box22006_8_gram0_right_eq : splitChild? row22006Orientation.signs box22006_8_gram0_run0 0 0 7 11 (-116128698489512) true = box22006_8_gram0_right := by decide +kernel

private def box22006_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram0_left.bind (run row22006Orientation.signs 32 0x84a721a46072a84284919460742084a7a197427684759175719470646072753270329460742054203210a8b74276917571947064b083908380736072b7629460742042769175719470649083b2738073607294607420b38742769175719470646072b7627420427691757064b27360727420b3874276706460725021213074203210427670642153607221307420b4a77064703274903210718398738273825321537532713270322130321073b8a89798532153b7622130321074ba95b7b397b275))).map Grid.toRows)
private def box22006_8_gram1_run0 : Option (Grid 12) := box22006_8_gram1_run0Rows.map Grid.ofRows
private theorem box22006_8_gram1_run0_eq : (box22006_8_gram0_left.bind (run row22006Orientation.signs 32 0x84a721a46072a84284919460742084a7a197427684759175719470646072753270329460742054203210a8b74276917571947064b083908380736072b7629460742042769175719470649083b2738073607294607420b38742769175719470646072b7627420427691757064b27360727420b3874276706460725021213074203210427670642153607221307420b4a77064703274903210718398738273825321537532713270322130321073b8a89798532153b7622130321074ba95b7b397b275)) = box22006_8_gram1_run0 := by decide +kernel

private def box22006_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram1_run0.bind (run row22006Orientation.signs 32 0x84a721a46072a84284919460742084a7a197427684759175719470646072753270329460742054203210a8b74276917571947064b083908380736072b7629460742042769175719470649083b2738073607294607420b38742769175719470646072b7627420427691757064b27360727420b3874276706460725021213074203210))).map Grid.toRows)
private def box22006_8_gram1_run32 : Option (Grid 12) := box22006_8_gram1_run32Rows.map Grid.ofRows
private theorem box22006_8_gram1_run32_eq : (box22006_8_gram1_run0.bind (run row22006Orientation.signs 32 0x84a721a46072a84284919460742084a7a197427684759175719470646072753270329460742054203210a8b74276917571947064b083908380736072b7629460742042769175719470649083b2738073607294607420b38742769175719470646072b7627420427691757064b27360727420b3874276706460725021213074203210)) = box22006_8_gram1_run32 := by decide +kernel

private def box22006_8_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram1_run32.bind (run row22006Orientation.signs 32 0x84a721a46072a84284919460742084a7a197427684759175719470646072753270329460742054203210a8b74276917571947064b083908380736072b76294607420))).map Grid.toRows)
private def box22006_8_gram1_run64 : Option (Grid 12) := box22006_8_gram1_run64Rows.map Grid.ofRows
private theorem box22006_8_gram1_run64_eq : (box22006_8_gram1_run32.bind (run row22006Orientation.signs 32 0x84a721a46072a84284919460742084a7a197427684759175719470646072753270329460742054203210a8b74276917571947064b083908380736072b76294607420)) = box22006_8_gram1_run64 := by decide +kernel

private def box22006_8_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram1_run64.bind (run row22006Orientation.signs 1 0x84a7))).map Grid.toRows)
private def box22006_8_gram1_run96 : Option (Grid 12) := box22006_8_gram1_run96Rows.map Grid.ofRows
private theorem box22006_8_gram1_run96_eq : (box22006_8_gram1_run64.bind (run row22006Orientation.signs 1 0x84a7)) = box22006_8_gram1_run96 := by decide +kernel

private theorem box22006_8_gram1_run : box22006_8_gram0_left.bind (run row22006Orientation.signs 97 0x84a721a46072a84284919460742084a7a197427684759175719470646072753270329460742054203210a8b74276917571947064b083908380736072b7629460742042769175719470649083b2738073607294607420b38742769175719470646072b7627420427691757064b27360727420b3874276706460725021213074203210427670642153607221307420b4a77064703274903210718398738273825321537532713270322130321073b8a89798532153b7622130321074ba95b7b397b275) = box22006_8_gram1_run96 :=
  run_from_eq row22006Orientation.signs 32 65 0x84a721a46072a84284919460742084a7a197427684759175719470646072753270329460742054203210a8b74276917571947064b083908380736072b7629460742042769175719470649083b2738073607294607420b38742769175719470646072b7627420427691757064b27360727420b3874276706460725021213074203210427670642153607221307420b4a77064703274903210718398738273825321537532713270322130321073b8a89798532153b7622130321074ba95b7b397b275 box22006_8_gram1_run0_eq (run_from_eq row22006Orientation.signs 32 33 0x84a721a46072a84284919460742084a7a197427684759175719470646072753270329460742054203210a8b74276917571947064b083908380736072b7629460742042769175719470649083b2738073607294607420b38742769175719470646072b7627420427691757064b27360727420b3874276706460725021213074203210 box22006_8_gram1_run32_eq (run_from_eq row22006Orientation.signs 32 1 0x84a721a46072a84284919460742084a7a197427684759175719470646072753270329460742054203210a8b74276917571947064b083908380736072b76294607420 box22006_8_gram1_run64_eq (box22006_8_gram1_run96_eq)))

private def box22006_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram1_run96 0 0 6 11 (65038520031205) false).map Grid.toRows)
private def box22006_8_gram1_left : Option (Grid 12) := box22006_8_gram1_leftRows.map Grid.ofRows
private theorem box22006_8_gram1_left_eq : splitChild? row22006Orientation.signs box22006_8_gram1_run96 0 0 6 11 (65038520031205) false = box22006_8_gram1_left := by decide +kernel

private def box22006_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram1_run96 0 0 6 11 (65038520031205) true).map Grid.toRows)
private def box22006_8_gram1_right : Option (Grid 12) := box22006_8_gram1_rightRows.map Grid.ofRows
private theorem box22006_8_gram1_right_eq : splitChild? row22006Orientation.signs box22006_8_gram1_run96 0 0 6 11 (65038520031205) true = box22006_8_gram1_right := by decide +kernel

private def box22006_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram1_left.bind (run row22006Orientation.signs 5 0x74ba74b8b4a2b4608460))).map Grid.toRows)
private def box22006_8_gram2_run0 : Option (Grid 12) := box22006_8_gram2_run0Rows.map Grid.ofRows
private theorem box22006_8_gram2_run0_eq : (box22006_8_gram1_left.bind (run row22006Orientation.signs 5 0x74ba74b8b4a2b4608460)) = box22006_8_gram2_run0 := by decide +kernel

private theorem box22006_8_gram2_run : box22006_8_gram1_left.bind (run row22006Orientation.signs 5 0x74ba74b8b4a2b4608460) = box22006_8_gram2_run0 :=
  box22006_8_gram2_run0_eq

def box22006_8_gram2 : Tree 12 := .close 5 0x74ba74b8b4a2b4608460
private theorem box22006_8_gram2_checked : box22006_8_gram2.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box22006_8_gram2_run (by decide +kernel)

private def box22006_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram1_right.bind (run row22006Orientation.signs 9 0x3160613063b9618463726072703284603210))).map Grid.toRows)
private def box22006_8_gram3_run0 : Option (Grid 12) := box22006_8_gram3_run0Rows.map Grid.ofRows
private theorem box22006_8_gram3_run0_eq : (box22006_8_gram1_right.bind (run row22006Orientation.signs 9 0x3160613063b9618463726072703284603210)) = box22006_8_gram3_run0 := by decide +kernel

private theorem box22006_8_gram3_run : box22006_8_gram1_right.bind (run row22006Orientation.signs 9 0x3160613063b9618463726072703284603210) = box22006_8_gram3_run0 :=
  box22006_8_gram3_run0_eq

def box22006_8_gram3 : Tree 12 := .close 9 0x3160613063b9618463726072703284603210
private theorem box22006_8_gram3_checked : box22006_8_gram3.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box22006_8_gram3_run (by decide +kernel)

def box22006_8_gram1 : Tree 12 := .split 97 0x84a721a46072a84284919460742084a7a197427684759175719470646072753270329460742054203210a8b74276917571947064b083908380736072b7629460742042769175719470649083b2738073607294607420b38742769175719470646072b7627420427691757064b27360727420b3874276706460725021213074203210427670642153607221307420b4a77064703274903210718398738273825321537532713270322130321073b8a89798532153b7622130321074ba95b7b397b275 6 11 (65038520031205) box22006_8_gram2 box22006_8_gram3
private theorem box22006_8_gram1_checked : box22006_8_gram1.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box22006_8_gram1_run box22006_8_gram1_left_eq box22006_8_gram1_right_eq box22006_8_gram2_checked box22006_8_gram3_checked

private def box22006_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram0_right.bind (run row22006Orientation.signs 20 0x8253502121303210215321303210215321303210215321303210215321303210a8b7215321303210))).map Grid.toRows)
private def box22006_8_gram4_run0 : Option (Grid 12) := box22006_8_gram4_run0Rows.map Grid.ofRows
private theorem box22006_8_gram4_run0_eq : (box22006_8_gram0_right.bind (run row22006Orientation.signs 20 0x8253502121303210215321303210215321303210215321303210215321303210a8b7215321303210)) = box22006_8_gram4_run0 := by decide +kernel

private theorem box22006_8_gram4_run : box22006_8_gram0_right.bind (run row22006Orientation.signs 20 0x8253502121303210215321303210215321303210215321303210215321303210a8b7215321303210) = box22006_8_gram4_run0 :=
  box22006_8_gram4_run0_eq

private def box22006_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram4_run0 0 0 6 11 (98148889505491) false).map Grid.toRows)
private def box22006_8_gram4_left : Option (Grid 12) := box22006_8_gram4_leftRows.map Grid.ofRows
private theorem box22006_8_gram4_left_eq : splitChild? row22006Orientation.signs box22006_8_gram4_run0 0 0 6 11 (98148889505491) false = box22006_8_gram4_left := by decide +kernel

private def box22006_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram4_run0 0 0 6 11 (98148889505491) true).map Grid.toRows)
private def box22006_8_gram4_right : Option (Grid 12) := box22006_8_gram4_rightRows.map Grid.ofRows
private theorem box22006_8_gram4_right_eq : splitChild? row22006Orientation.signs box22006_8_gram4_run0 0 0 6 11 (98148889505491) true = box22006_8_gram4_right := by decide +kernel

private theorem box22006_8_gram5_run : box22006_8_gram4_left.bind (run row22006Orientation.signs 0 0x0) = box22006_8_gram4_left :=
  run_from_zero row22006Orientation.signs 0 box22006_8_gram4_left

private def box22006_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram4_left 0 0 7 11 (-70267208676881) false).map Grid.toRows)
private def box22006_8_gram5_left : Option (Grid 12) := box22006_8_gram5_leftRows.map Grid.ofRows
private theorem box22006_8_gram5_left_eq : splitChild? row22006Orientation.signs box22006_8_gram4_left 0 0 7 11 (-70267208676881) false = box22006_8_gram5_left := by decide +kernel

private def box22006_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram4_left 0 0 7 11 (-70267208676881) true).map Grid.toRows)
private def box22006_8_gram5_right : Option (Grid 12) := box22006_8_gram5_rightRows.map Grid.ofRows
private theorem box22006_8_gram5_right_eq : splitChild? row22006Orientation.signs box22006_8_gram4_left 0 0 7 11 (-70267208676881) true = box22006_8_gram5_right := by decide +kernel

private theorem box22006_8_gram6_run : box22006_8_gram5_left.bind (run row22006Orientation.signs 0 0x0) = box22006_8_gram5_left :=
  run_from_zero row22006Orientation.signs 0 box22006_8_gram5_left

private def box22006_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram5_left 0 0 6 11 (61277304184870) false).map Grid.toRows)
private def box22006_8_gram6_left : Option (Grid 12) := box22006_8_gram6_leftRows.map Grid.ofRows
private theorem box22006_8_gram6_left_eq : splitChild? row22006Orientation.signs box22006_8_gram5_left 0 0 6 11 (61277304184870) false = box22006_8_gram6_left := by decide +kernel

private def box22006_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram5_left 0 0 6 11 (61277304184870) true).map Grid.toRows)
private def box22006_8_gram6_right : Option (Grid 12) := box22006_8_gram6_rightRows.map Grid.ofRows
private theorem box22006_8_gram6_right_eq : splitChild? row22006Orientation.signs box22006_8_gram5_left 0 0 6 11 (61277304184870) true = box22006_8_gram6_right := by decide +kernel

private def box22006_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram6_left.bind (run row22006Orientation.signs 1 0xb096))).map Grid.toRows)
private def box22006_8_gram7_run0 : Option (Grid 12) := box22006_8_gram7_run0Rows.map Grid.ofRows
private theorem box22006_8_gram7_run0_eq : (box22006_8_gram6_left.bind (run row22006Orientation.signs 1 0xb096)) = box22006_8_gram7_run0 := by decide +kernel

private theorem box22006_8_gram7_run : box22006_8_gram6_left.bind (run row22006Orientation.signs 1 0xb096) = box22006_8_gram7_run0 :=
  box22006_8_gram7_run0_eq

private def box22006_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram7_run0 0 0 7 11 (-93197953583197) false).map Grid.toRows)
private def box22006_8_gram7_left : Option (Grid 12) := box22006_8_gram7_leftRows.map Grid.ofRows
private theorem box22006_8_gram7_left_eq : splitChild? row22006Orientation.signs box22006_8_gram7_run0 0 0 7 11 (-93197953583197) false = box22006_8_gram7_left := by decide +kernel

private def box22006_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram7_run0 0 0 7 11 (-93197953583197) true).map Grid.toRows)
private def box22006_8_gram7_right : Option (Grid 12) := box22006_8_gram7_rightRows.map Grid.ofRows
private theorem box22006_8_gram7_right_eq : splitChild? row22006Orientation.signs box22006_8_gram7_run0 0 0 7 11 (-93197953583197) true = box22006_8_gram7_right := by decide +kernel

private def box22006_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram7_left.bind (run row22006Orientation.signs 32 0x82418460824086a784a784b6427680648253b46021307420321074baa6b786a784a784b6b0864276218482536072a64270428061b460a64021307420321074ba84a7a08784b6b0864276618421846072a04270428061b460742074ba84a7a08784b6b08642766184607270428061b460742074ba84a784b6b08642766184806460727042b460742084a7b086427680647064742084a7709474ba84b674b6b460b086b083b38773b8a8b786b7b397))).map Grid.toRows)
private def box22006_8_gram8_run0 : Option (Grid 12) := box22006_8_gram8_run0Rows.map Grid.ofRows
private theorem box22006_8_gram8_run0_eq : (box22006_8_gram7_left.bind (run row22006Orientation.signs 32 0x82418460824086a784a784b6427680648253b46021307420321074baa6b786a784a784b6b0864276218482536072a64270428061b460a64021307420321074ba84a7a08784b6b0864276618421846072a04270428061b460742074ba84a7a08784b6b08642766184607270428061b460742074ba84a784b6b08642766184806460727042b460742084a7b086427680647064742084a7709474ba84b674b6b460b086b083b38773b8a8b786b7b397)) = box22006_8_gram8_run0 := by decide +kernel

private def box22006_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram8_run0.bind (run row22006Orientation.signs 32 0x82418460824086a784a784b6427680648253b46021307420321074baa6b786a784a784b6b0864276218482536072a64270428061b460a64021307420321074ba84a7a08784b6b0864276618421846072a04270428061b460742074ba84a7a08784b6b08642766184607270428061))).map Grid.toRows)
private def box22006_8_gram8_run32 : Option (Grid 12) := box22006_8_gram8_run32Rows.map Grid.ofRows
private theorem box22006_8_gram8_run32_eq : (box22006_8_gram8_run0.bind (run row22006Orientation.signs 32 0x82418460824086a784a784b6427680648253b46021307420321074baa6b786a784a784b6b0864276218482536072a64270428061b460a64021307420321074ba84a7a08784b6b0864276618421846072a04270428061b460742074ba84a7a08784b6b08642766184607270428061)) = box22006_8_gram8_run32 := by decide +kernel

private def box22006_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram8_run32.bind (run row22006Orientation.signs 23 0x82418460824086a784a784b6427680648253b46021307420321074baa6b786a784a784b6b0864276218482536072))).map Grid.toRows)
private def box22006_8_gram8_run64 : Option (Grid 12) := box22006_8_gram8_run64Rows.map Grid.ofRows
private theorem box22006_8_gram8_run64_eq : (box22006_8_gram8_run32.bind (run row22006Orientation.signs 23 0x82418460824086a784a784b6427680648253b46021307420321074baa6b786a784a784b6b0864276218482536072)) = box22006_8_gram8_run64 := by decide +kernel

private theorem box22006_8_gram8_run : box22006_8_gram7_left.bind (run row22006Orientation.signs 87 0x82418460824086a784a784b6427680648253b46021307420321074baa6b786a784a784b6b0864276218482536072a64270428061b460a64021307420321074ba84a7a08784b6b0864276618421846072a04270428061b460742074ba84a7a08784b6b08642766184607270428061b460742074ba84a784b6b08642766184806460727042b460742084a7b086427680647064742084a7709474ba84b674b6b460b086b083b38773b8a8b786b7b397) = box22006_8_gram8_run64 :=
  run_from_eq row22006Orientation.signs 32 55 0x82418460824086a784a784b6427680648253b46021307420321074baa6b786a784a784b6b0864276218482536072a64270428061b460a64021307420321074ba84a7a08784b6b0864276618421846072a04270428061b460742074ba84a7a08784b6b08642766184607270428061b460742074ba84a784b6b08642766184806460727042b460742084a7b086427680647064742084a7709474ba84b674b6b460b086b083b38773b8a8b786b7b397 box22006_8_gram8_run0_eq (run_from_eq row22006Orientation.signs 32 23 0x82418460824086a784a784b6427680648253b46021307420321074baa6b786a784a784b6b0864276218482536072a64270428061b460a64021307420321074ba84a7a08784b6b0864276618421846072a04270428061b460742074ba84a7a08784b6b08642766184607270428061 box22006_8_gram8_run32_eq (box22006_8_gram8_run64_eq))

def box22006_8_gram8 : Tree 12 := .close 87 0x82418460824086a784a784b6427680648253b46021307420321074baa6b786a784a784b6b0864276218482536072a64270428061b460a64021307420321074ba84a7a08784b6b0864276618421846072a04270428061b460742074ba84a7a08784b6b08642766184607270428061b460742074ba84a784b6b08642766184806460727042b460742084a7b086427680647064742084a7709474ba84b674b6b460b086b083b38773b8a8b786b7b397
private theorem box22006_8_gram8_checked : box22006_8_gram8.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box22006_8_gram8_run (by decide +kernel)

private def box22006_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram7_right.bind (run row22006Orientation.signs 5 0xb086b062a6b8a8b7b276))).map Grid.toRows)
private def box22006_8_gram9_run0 : Option (Grid 12) := box22006_8_gram9_run0Rows.map Grid.ofRows
private theorem box22006_8_gram9_run0_eq : (box22006_8_gram7_right.bind (run row22006Orientation.signs 5 0xb086b062a6b8a8b7b276)) = box22006_8_gram9_run0 := by decide +kernel

private theorem box22006_8_gram9_run : box22006_8_gram7_right.bind (run row22006Orientation.signs 5 0xb086b062a6b8a8b7b276) = box22006_8_gram9_run0 :=
  box22006_8_gram9_run0_eq

private def box22006_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram9_run0 0 0 6 11 (42841511524560) false).map Grid.toRows)
private def box22006_8_gram9_left : Option (Grid 12) := box22006_8_gram9_leftRows.map Grid.ofRows
private theorem box22006_8_gram9_left_eq : splitChild? row22006Orientation.signs box22006_8_gram9_run0 0 0 6 11 (42841511524560) false = box22006_8_gram9_left := by decide +kernel

private def box22006_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram9_run0 0 0 6 11 (42841511524560) true).map Grid.toRows)
private def box22006_8_gram9_right : Option (Grid 12) := box22006_8_gram9_rightRows.map Grid.ofRows
private theorem box22006_8_gram9_right_eq : splitChild? row22006Orientation.signs box22006_8_gram9_run0 0 0 6 11 (42841511524560) true = box22006_8_gram9_right := by decide +kernel

private def box22006_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram9_left.bind (run row22006Orientation.signs 24 0x82412130321084bab4a7427621848460742084ba74bab4a784b682b680b64276b460742074ba70b6b096b086b276b460))).map Grid.toRows)
private def box22006_8_gram10_run0 : Option (Grid 12) := box22006_8_gram10_run0Rows.map Grid.ofRows
private theorem box22006_8_gram10_run0_eq : (box22006_8_gram9_left.bind (run row22006Orientation.signs 24 0x82412130321084bab4a7427621848460742084ba74bab4a784b682b680b64276b460742074ba70b6b096b086b276b460)) = box22006_8_gram10_run0 := by decide +kernel

private theorem box22006_8_gram10_run : box22006_8_gram9_left.bind (run row22006Orientation.signs 24 0x82412130321084bab4a7427621848460742084ba74bab4a784b682b680b64276b460742074ba70b6b096b086b276b460) = box22006_8_gram10_run0 :=
  box22006_8_gram10_run0_eq

def box22006_8_gram10 : Tree 12 := .close 24 0x82412130321084bab4a7427621848460742084ba74bab4a784b682b680b64276b460742074ba70b6b096b086b276b460
private theorem box22006_8_gram10_checked : box22006_8_gram10.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box22006_8_gram10_run (by decide +kernel)

private def box22006_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram9_right.bind (run row22006Orientation.signs 32 0xa382a842a342843282a1a2818271432121307120321071bab1864276b17571a461842184a14243818421213074207120321074baa3b884a7b186427621848421b46021307420321074ba84a7b08642762184a182607270428421b46021307420321074ba84a7b086427621848064607270428421b460742074ba84a7b0864276806460727042b4608460742074ba84a7b0864276806460727042a190b4608460742084ba74bab4a784a7b0864276806484a2b46084ba74baa09782b6b086b460742070a986a784b6b086b065a06465b2a062a6b786b7a09797b670b6b276))).map Grid.toRows)
private def box22006_8_gram11_run0 : Option (Grid 12) := box22006_8_gram11_run0Rows.map Grid.ofRows
private theorem box22006_8_gram11_run0_eq : (box22006_8_gram9_right.bind (run row22006Orientation.signs 32 0xa382a842a342843282a1a2818271432121307120321071bab1864276b17571a461842184a14243818421213074207120321074baa3b884a7b186427621848421b46021307420321074ba84a7b08642762184a182607270428421b46021307420321074ba84a7b086427621848064607270428421b460742074ba84a7b0864276806460727042b4608460742074ba84a7b0864276806460727042a190b4608460742084ba74bab4a784a7b0864276806484a2b46084ba74baa09782b6b086b460742070a986a784b6b086b065a06465b2a062a6b786b7a09797b670b6b276)) = box22006_8_gram11_run0 := by decide +kernel

private def box22006_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram11_run0.bind (run row22006Orientation.signs 32 0xa382a842a342843282a1a2818271432121307120321071bab1864276b17571a461842184a14243818421213074207120321074baa3b884a7b186427621848421b46021307420321074ba84a7b08642762184a182607270428421b46021307420321074ba84a7b086427621848064607270428421b460742074ba84a7b0864276806460727042b4608460742074ba84a7b0864276806460727042a190b460))).map Grid.toRows)
private def box22006_8_gram11_run32 : Option (Grid 12) := box22006_8_gram11_run32Rows.map Grid.ofRows
private theorem box22006_8_gram11_run32_eq : (box22006_8_gram11_run0.bind (run row22006Orientation.signs 32 0xa382a842a342843282a1a2818271432121307120321071bab1864276b17571a461842184a14243818421213074207120321074baa3b884a7b186427621848421b46021307420321074ba84a7b08642762184a182607270428421b46021307420321074ba84a7b086427621848064607270428421b460742074ba84a7b0864276806460727042b4608460742074ba84a7b0864276806460727042a190b460)) = box22006_8_gram11_run32 := by decide +kernel

private def box22006_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram11_run32.bind (run row22006Orientation.signs 32 0xa382a842a342843282a1a2818271432121307120321071bab1864276b17571a461842184a14243818421213074207120321074baa3b884a7b186427621848421b46021307420321074ba84a7b08642762184a182607270428421b4602130))).map Grid.toRows)
private def box22006_8_gram11_run64 : Option (Grid 12) := box22006_8_gram11_run64Rows.map Grid.ofRows
private theorem box22006_8_gram11_run64_eq : (box22006_8_gram11_run32.bind (run row22006Orientation.signs 32 0xa382a842a342843282a1a2818271432121307120321071bab1864276b17571a461842184a14243818421213074207120321074baa3b884a7b186427621848421b46021307420321074ba84a7b08642762184a182607270428421b4602130)) = box22006_8_gram11_run64 := by decide +kernel

private def box22006_8_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram11_run64.bind (run row22006Orientation.signs 15 0xa382a842a342843282a1a2818271432121307120321071bab1864276b175))).map Grid.toRows)
private def box22006_8_gram11_run96 : Option (Grid 12) := box22006_8_gram11_run96Rows.map Grid.ofRows
private theorem box22006_8_gram11_run96_eq : (box22006_8_gram11_run64.bind (run row22006Orientation.signs 15 0xa382a842a342843282a1a2818271432121307120321071bab1864276b175)) = box22006_8_gram11_run96 := by decide +kernel

private theorem box22006_8_gram11_run : box22006_8_gram9_right.bind (run row22006Orientation.signs 111 0xa382a842a342843282a1a2818271432121307120321071bab1864276b17571a461842184a14243818421213074207120321074baa3b884a7b186427621848421b46021307420321074ba84a7b08642762184a182607270428421b46021307420321074ba84a7b086427621848064607270428421b460742074ba84a7b0864276806460727042b4608460742074ba84a7b0864276806460727042a190b4608460742084ba74bab4a784a7b0864276806484a2b46084ba74baa09782b6b086b460742070a986a784b6b086b065a06465b2a062a6b786b7a09797b670b6b276) = box22006_8_gram11_run96 :=
  run_from_eq row22006Orientation.signs 32 79 0xa382a842a342843282a1a2818271432121307120321071bab1864276b17571a461842184a14243818421213074207120321074baa3b884a7b186427621848421b46021307420321074ba84a7b08642762184a182607270428421b46021307420321074ba84a7b086427621848064607270428421b460742074ba84a7b0864276806460727042b4608460742074ba84a7b0864276806460727042a190b4608460742084ba74bab4a784a7b0864276806484a2b46084ba74baa09782b6b086b460742070a986a784b6b086b065a06465b2a062a6b786b7a09797b670b6b276 box22006_8_gram11_run0_eq (run_from_eq row22006Orientation.signs 32 47 0xa382a842a342843282a1a2818271432121307120321071bab1864276b17571a461842184a14243818421213074207120321074baa3b884a7b186427621848421b46021307420321074ba84a7b08642762184a182607270428421b46021307420321074ba84a7b086427621848064607270428421b460742074ba84a7b0864276806460727042b4608460742074ba84a7b0864276806460727042a190b460 box22006_8_gram11_run32_eq (run_from_eq row22006Orientation.signs 32 15 0xa382a842a342843282a1a2818271432121307120321071bab1864276b17571a461842184a14243818421213074207120321074baa3b884a7b186427621848421b46021307420321074ba84a7b08642762184a182607270428421b4602130 box22006_8_gram11_run64_eq (box22006_8_gram11_run96_eq)))

def box22006_8_gram11 : Tree 12 := .close 111 0xa382a842a342843282a1a2818271432121307120321071bab1864276b17571a461842184a14243818421213074207120321074baa3b884a7b186427621848421b46021307420321074ba84a7b08642762184a182607270428421b46021307420321074ba84a7b086427621848064607270428421b460742074ba84a7b0864276806460727042b4608460742074ba84a7b0864276806460727042a190b4608460742084ba74bab4a784a7b0864276806484a2b46084ba74baa09782b6b086b460742070a986a784b6b086b065a06465b2a062a6b786b7a09797b670b6b276
private theorem box22006_8_gram11_checked : box22006_8_gram11.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box22006_8_gram11_run (by decide +kernel)

def box22006_8_gram9 : Tree 12 := .split 5 0xb086b062a6b8a8b7b276 6 11 (42841511524560) box22006_8_gram10 box22006_8_gram11
private theorem box22006_8_gram9_checked : box22006_8_gram9.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box22006_8_gram9_run box22006_8_gram9_left_eq box22006_8_gram9_right_eq box22006_8_gram10_checked box22006_8_gram11_checked

def box22006_8_gram7 : Tree 12 := .split 1 0xb096 7 11 (-93197953583197) box22006_8_gram8 box22006_8_gram9
private theorem box22006_8_gram7_checked : box22006_8_gram7.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box22006_8_gram7_run box22006_8_gram7_left_eq box22006_8_gram7_right_eq box22006_8_gram8_checked box22006_8_gram9_checked

private def box22006_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram6_right.bind (run row22006Orientation.signs 3 0x706484b674b6))).map Grid.toRows)
private def box22006_8_gram12_run0 : Option (Grid 12) := box22006_8_gram12_run0Rows.map Grid.ofRows
private theorem box22006_8_gram12_run0_eq : (box22006_8_gram6_right.bind (run row22006Orientation.signs 3 0x706484b674b6)) = box22006_8_gram12_run0 := by decide +kernel

private theorem box22006_8_gram12_run : box22006_8_gram6_right.bind (run row22006Orientation.signs 3 0x706484b674b6) = box22006_8_gram12_run0 :=
  box22006_8_gram12_run0_eq

private def box22006_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram12_run0 0 0 7 11 (-93197953583197) false).map Grid.toRows)
private def box22006_8_gram12_left : Option (Grid 12) := box22006_8_gram12_leftRows.map Grid.ofRows
private theorem box22006_8_gram12_left_eq : splitChild? row22006Orientation.signs box22006_8_gram12_run0 0 0 7 11 (-93197953583197) false = box22006_8_gram12_left := by decide +kernel

private def box22006_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram12_run0 0 0 7 11 (-93197953583197) true).map Grid.toRows)
private def box22006_8_gram12_right : Option (Grid 12) := box22006_8_gram12_rightRows.map Grid.ofRows
private theorem box22006_8_gram12_right_eq : splitChild? row22006Orientation.signs box22006_8_gram12_run0 0 0 7 11 (-93197953583197) true = box22006_8_gram12_right := by decide +kernel

private def box22006_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram12_left.bind (run row22006Orientation.signs 18 0xb096b08661848064b0838460806484a7b3876372b04273b8a8b7b4a7b397b09774b6b276))).map Grid.toRows)
private def box22006_8_gram13_run0 : Option (Grid 12) := box22006_8_gram13_run0Rows.map Grid.ofRows
private theorem box22006_8_gram13_run0_eq : (box22006_8_gram12_left.bind (run row22006Orientation.signs 18 0xb096b08661848064b0838460806484a7b3876372b04273b8a8b7b4a7b397b09774b6b276)) = box22006_8_gram13_run0 := by decide +kernel

private theorem box22006_8_gram13_run : box22006_8_gram12_left.bind (run row22006Orientation.signs 18 0xb096b08661848064b0838460806484a7b3876372b04273b8a8b7b4a7b397b09774b6b276) = box22006_8_gram13_run0 :=
  box22006_8_gram13_run0_eq

private def box22006_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram13_run0 0 0 6 11 (79713096845180) false).map Grid.toRows)
private def box22006_8_gram13_left : Option (Grid 12) := box22006_8_gram13_leftRows.map Grid.ofRows
private theorem box22006_8_gram13_left_eq : splitChild? row22006Orientation.signs box22006_8_gram13_run0 0 0 6 11 (79713096845180) false = box22006_8_gram13_left := by decide +kernel

private def box22006_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram13_run0 0 0 6 11 (79713096845180) true).map Grid.toRows)
private def box22006_8_gram13_right : Option (Grid 12) := box22006_8_gram13_rightRows.map Grid.ofRows
private theorem box22006_8_gram13_right_eq : splitChild? row22006Orientation.signs box22006_8_gram13_run0 0 0 6 11 (79713096845180) true = box22006_8_gram13_right := by decide +kernel

private def box22006_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram13_left.bind (run row22006Orientation.signs 14 0x82412130321082a421848421824084a782b6427674ba74b6b276b460))).map Grid.toRows)
private def box22006_8_gram14_run0 : Option (Grid 12) := box22006_8_gram14_run0Rows.map Grid.ofRows
private theorem box22006_8_gram14_run0_eq : (box22006_8_gram13_left.bind (run row22006Orientation.signs 14 0x82412130321082a421848421824084a782b6427674ba74b6b276b460)) = box22006_8_gram14_run0 := by decide +kernel

private theorem box22006_8_gram14_run : box22006_8_gram13_left.bind (run row22006Orientation.signs 14 0x82412130321082a421848421824084a782b6427674ba74b6b276b460) = box22006_8_gram14_run0 :=
  box22006_8_gram14_run0_eq

def box22006_8_gram14 : Tree 12 := .close 14 0x82412130321082a421848421824084a782b6427674ba74b6b276b460
private theorem box22006_8_gram14_checked : box22006_8_gram14.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box22006_8_gram14_run (by decide +kernel)

private def box22006_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram13_right.bind (run row22006Orientation.signs 8 0xb062b0426031613063b9b096b386b276))).map Grid.toRows)
private def box22006_8_gram15_run0 : Option (Grid 12) := box22006_8_gram15_run0Rows.map Grid.ofRows
private theorem box22006_8_gram15_run0_eq : (box22006_8_gram13_right.bind (run row22006Orientation.signs 8 0xb062b0426031613063b9b096b386b276)) = box22006_8_gram15_run0 := by decide +kernel

private theorem box22006_8_gram15_run : box22006_8_gram13_right.bind (run row22006Orientation.signs 8 0xb062b0426031613063b9b096b386b276) = box22006_8_gram15_run0 :=
  box22006_8_gram15_run0_eq

def box22006_8_gram15 : Tree 12 := .close 8 0xb062b0426031613063b9b096b386b276
private theorem box22006_8_gram15_checked : box22006_8_gram15.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box22006_8_gram15_run (by decide +kernel)

def box22006_8_gram13 : Tree 12 := .split 18 0xb096b08661848064b0838460806484a7b3876372b04273b8a8b7b4a7b397b09774b6b276 6 11 (79713096845180) box22006_8_gram14 box22006_8_gram15
private theorem box22006_8_gram13_checked : box22006_8_gram13.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box22006_8_gram13_run box22006_8_gram13_left_eq box22006_8_gram13_right_eq box22006_8_gram14_checked box22006_8_gram15_checked

private def box22006_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram12_right.bind (run row22006Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box22006_8_gram16_run0 : Option (Grid 12) := box22006_8_gram16_run0Rows.map Grid.ofRows
private theorem box22006_8_gram16_run0_eq : (box22006_8_gram12_right.bind (run row22006Orientation.signs 1 0xa8b7)) = box22006_8_gram16_run0 := by decide +kernel

private theorem box22006_8_gram16_run : box22006_8_gram12_right.bind (run row22006Orientation.signs 1 0xa8b7) = box22006_8_gram16_run0 :=
  box22006_8_gram16_run0_eq

private def box22006_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram16_run0 0 0 6 11 (79713096845180) false).map Grid.toRows)
private def box22006_8_gram16_left : Option (Grid 12) := box22006_8_gram16_leftRows.map Grid.ofRows
private theorem box22006_8_gram16_left_eq : splitChild? row22006Orientation.signs box22006_8_gram16_run0 0 0 6 11 (79713096845180) false = box22006_8_gram16_left := by decide +kernel

private def box22006_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram16_run0 0 0 6 11 (79713096845180) true).map Grid.toRows)
private def box22006_8_gram16_right : Option (Grid 12) := box22006_8_gram16_rightRows.map Grid.ofRows
private theorem box22006_8_gram16_right_eq : splitChild? row22006Orientation.signs box22006_8_gram16_run0 0 0 6 11 (79713096845180) true = box22006_8_gram16_right := by decide +kernel

private def box22006_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram16_left.bind (run row22006Orientation.signs 4 0xa6b886b798a784a7))).map Grid.toRows)
private def box22006_8_gram17_run0 : Option (Grid 12) := box22006_8_gram17_run0Rows.map Grid.ofRows
private theorem box22006_8_gram17_run0_eq : (box22006_8_gram16_left.bind (run row22006Orientation.signs 4 0xa6b886b798a784a7)) = box22006_8_gram17_run0 := by decide +kernel

private theorem box22006_8_gram17_run : box22006_8_gram16_left.bind (run row22006Orientation.signs 4 0xa6b886b798a784a7) = box22006_8_gram17_run0 :=
  box22006_8_gram17_run0_eq

private def box22006_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram17_run0 0 0 7 11 (-81732581130039) false).map Grid.toRows)
private def box22006_8_gram17_left : Option (Grid 12) := box22006_8_gram17_leftRows.map Grid.ofRows
private theorem box22006_8_gram17_left_eq : splitChild? row22006Orientation.signs box22006_8_gram17_run0 0 0 7 11 (-81732581130039) false = box22006_8_gram17_left := by decide +kernel

private def box22006_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram17_run0 0 0 7 11 (-81732581130039) true).map Grid.toRows)
private def box22006_8_gram17_right : Option (Grid 12) := box22006_8_gram17_rightRows.map Grid.ofRows
private theorem box22006_8_gram17_right_eq : splitChild? row22006Orientation.signs box22006_8_gram17_run0 0 0 7 11 (-81732581130039) true = box22006_8_gram17_right := by decide +kernel

private def box22006_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram17_left.bind (run row22006Orientation.signs 32 0x82618241842182402130321084a774b6427661a421a4806474ba82b6a18642766184a190b460846086a784a774a6b096a276a0649083b052a8b798b7a6b7a09797b674b6b276))).map Grid.toRows)
private def box22006_8_gram18_run0 : Option (Grid 12) := box22006_8_gram18_run0Rows.map Grid.ofRows
private theorem box22006_8_gram18_run0_eq : (box22006_8_gram17_left.bind (run row22006Orientation.signs 32 0x82618241842182402130321084a774b6427661a421a4806474ba82b6a18642766184a190b460846086a784a774a6b096a276a0649083b052a8b798b7a6b7a09797b674b6b276)) = box22006_8_gram18_run0 := by decide +kernel

private def box22006_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram18_run0.bind (run row22006Orientation.signs 3 0x826182418421))).map Grid.toRows)
private def box22006_8_gram18_run32 : Option (Grid 12) := box22006_8_gram18_run32Rows.map Grid.ofRows
private theorem box22006_8_gram18_run32_eq : (box22006_8_gram18_run0.bind (run row22006Orientation.signs 3 0x826182418421)) = box22006_8_gram18_run32 := by decide +kernel

private theorem box22006_8_gram18_run : box22006_8_gram17_left.bind (run row22006Orientation.signs 35 0x82618241842182402130321084a774b6427661a421a4806474ba82b6a18642766184a190b460846086a784a774a6b096a276a0649083b052a8b798b7a6b7a09797b674b6b276) = box22006_8_gram18_run32 :=
  run_from_eq row22006Orientation.signs 32 3 0x82618241842182402130321084a774b6427661a421a4806474ba82b6a18642766184a190b460846086a784a774a6b096a276a0649083b052a8b798b7a6b7a09797b674b6b276 box22006_8_gram18_run0_eq (box22006_8_gram18_run32_eq)

def box22006_8_gram18 : Tree 12 := .close 35 0x82618241842182402130321084a774b6427661a421a4806474ba82b6a18642766184a190b460846086a784a774a6b096a276a0649083b052a8b798b7a6b7a09797b674b6b276
private theorem box22006_8_gram18_checked : box22006_8_gram18.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box22006_8_gram18_run (by decide +kernel)

private def box22006_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram17_right.bind (run row22006Orientation.signs 32 0xa382a34282a182414231842143212130321084a7a186427621a443a26182a1422130321074baa3b874b6b386a186218642766184a16484a26182b460213063103210b39898b674b6b096218642766184908384a2b460846086a774a6b096a2768064908384a2b052a8b798b7a6b782b797b6b276))).map Grid.toRows)
private def box22006_8_gram19_run0 : Option (Grid 12) := box22006_8_gram19_run0Rows.map Grid.ofRows
private theorem box22006_8_gram19_run0_eq : (box22006_8_gram17_right.bind (run row22006Orientation.signs 32 0xa382a34282a182414231842143212130321084a7a186427621a443a26182a1422130321074baa3b874b6b386a186218642766184a16484a26182b460213063103210b39898b674b6b096218642766184908384a2b460846086a774a6b096a2768064908384a2b052a8b798b7a6b782b797b6b276)) = box22006_8_gram19_run0 := by decide +kernel

private def box22006_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram19_run0.bind (run row22006Orientation.signs 26 0xa382a34282a182414231842143212130321084a7a186427621a443a26182a1422130321074baa3b874b6b386a186218642766184))).map Grid.toRows)
private def box22006_8_gram19_run32 : Option (Grid 12) := box22006_8_gram19_run32Rows.map Grid.ofRows
private theorem box22006_8_gram19_run32_eq : (box22006_8_gram19_run0.bind (run row22006Orientation.signs 26 0xa382a34282a182414231842143212130321084a7a186427621a443a26182a1422130321074baa3b874b6b386a186218642766184)) = box22006_8_gram19_run32 := by decide +kernel

private theorem box22006_8_gram19_run : box22006_8_gram17_right.bind (run row22006Orientation.signs 58 0xa382a34282a182414231842143212130321084a7a186427621a443a26182a1422130321074baa3b874b6b386a186218642766184a16484a26182b460213063103210b39898b674b6b096218642766184908384a2b460846086a774a6b096a2768064908384a2b052a8b798b7a6b782b797b6b276) = box22006_8_gram19_run32 :=
  run_from_eq row22006Orientation.signs 32 26 0xa382a34282a182414231842143212130321084a7a186427621a443a26182a1422130321074baa3b874b6b386a186218642766184a16484a26182b460213063103210b39898b674b6b096218642766184908384a2b460846086a774a6b096a2768064908384a2b052a8b798b7a6b782b797b6b276 box22006_8_gram19_run0_eq (box22006_8_gram19_run32_eq)

def box22006_8_gram19 : Tree 12 := .close 58 0xa382a34282a182414231842143212130321084a7a186427621a443a26182a1422130321074baa3b874b6b386a186218642766184a16484a26182b460213063103210b39898b674b6b096218642766184908384a2b460846086a774a6b096a2768064908384a2b052a8b798b7a6b782b797b6b276
private theorem box22006_8_gram19_checked : box22006_8_gram19.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box22006_8_gram19_run (by decide +kernel)

def box22006_8_gram17 : Tree 12 := .split 4 0xa6b886b798a784a7 7 11 (-81732581130039) box22006_8_gram18 box22006_8_gram19
private theorem box22006_8_gram17_checked : box22006_8_gram17.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box22006_8_gram17_run box22006_8_gram17_left_eq box22006_8_gram17_right_eq box22006_8_gram18_checked box22006_8_gram19_checked

private def box22006_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram16_right.bind (run row22006Orientation.signs 16 0x924094a29460908398b680647064b052846086b798a784a797b674b692b6b276))).map Grid.toRows)
private def box22006_8_gram20_run0 : Option (Grid 12) := box22006_8_gram20_run0Rows.map Grid.ofRows
private theorem box22006_8_gram20_run0_eq : (box22006_8_gram16_right.bind (run row22006Orientation.signs 16 0x924094a29460908398b680647064b052846086b798a784a797b674b692b6b276)) = box22006_8_gram20_run0 := by decide +kernel

private theorem box22006_8_gram20_run : box22006_8_gram16_right.bind (run row22006Orientation.signs 16 0x924094a29460908398b680647064b052846086b798a784a797b674b692b6b276) = box22006_8_gram20_run0 :=
  box22006_8_gram20_run0_eq

private def box22006_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram20_run0 0 0 7 11 (-81732581130039) false).map Grid.toRows)
private def box22006_8_gram20_left : Option (Grid 12) := box22006_8_gram20_leftRows.map Grid.ofRows
private theorem box22006_8_gram20_left_eq : splitChild? row22006Orientation.signs box22006_8_gram20_run0 0 0 7 11 (-81732581130039) false = box22006_8_gram20_left := by decide +kernel

private def box22006_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram20_run0 0 0 7 11 (-81732581130039) true).map Grid.toRows)
private def box22006_8_gram20_right : Option (Grid 12) := box22006_8_gram20_rightRows.map Grid.ofRows
private theorem box22006_8_gram20_right_eq : splitChild? row22006Orientation.signs box22006_8_gram20_run0 0 0 7 11 (-81732581130039) true = box22006_8_gram20_right := by decide +kernel

private def box22006_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram20_left.bind (run row22006Orientation.signs 32 0x7092706260316130631063b960b970b6b096b386618460b26372b0428460b24060b973b8b4a784a774b6b496b096b386908394a26352b042a9b7a8b798b786b765b7b4a7a29797b674b692b6b276))).map Grid.toRows)
private def box22006_8_gram21_run0 : Option (Grid 12) := box22006_8_gram21_run0Rows.map Grid.ofRows
private theorem box22006_8_gram21_run0_eq : (box22006_8_gram20_left.bind (run row22006Orientation.signs 32 0x7092706260316130631063b960b970b6b096b386618460b26372b0428460b24060b973b8b4a784a774b6b496b096b386908394a26352b042a9b7a8b798b786b765b7b4a7a29797b674b692b6b276)) = box22006_8_gram21_run0 := by decide +kernel

private def box22006_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram21_run0.bind (run row22006Orientation.signs 7 0x7092706260316130631063b960b9))).map Grid.toRows)
private def box22006_8_gram21_run32 : Option (Grid 12) := box22006_8_gram21_run32Rows.map Grid.ofRows
private theorem box22006_8_gram21_run32_eq : (box22006_8_gram21_run0.bind (run row22006Orientation.signs 7 0x7092706260316130631063b960b9)) = box22006_8_gram21_run32 := by decide +kernel

private theorem box22006_8_gram21_run : box22006_8_gram20_left.bind (run row22006Orientation.signs 39 0x7092706260316130631063b960b970b6b096b386618460b26372b0428460b24060b973b8b4a784a774b6b496b096b386908394a26352b042a9b7a8b798b786b765b7b4a7a29797b674b692b6b276) = box22006_8_gram21_run32 :=
  run_from_eq row22006Orientation.signs 32 7 0x7092706260316130631063b960b970b6b096b386618460b26372b0428460b24060b973b8b4a784a774b6b496b096b386908394a26352b042a9b7a8b798b786b765b7b4a7a29797b674b692b6b276 box22006_8_gram21_run0_eq (box22006_8_gram21_run32_eq)

def box22006_8_gram21 : Tree 12 := .close 39 0x7092706260316130631063b960b970b6b096b386618460b26372b0428460b24060b973b8b4a784a774b6b496b096b386908394a26352b042a9b7a8b798b786b765b7b4a7a29797b674b692b6b276
private theorem box22006_8_gram21_checked : box22006_8_gram21.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box22006_8_gram21_run (by decide +kernel)

private def box22006_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram20_right.bind (run row22006Orientation.signs 32 0x8261824184212130321021a461848421a1902130321082b784a7a186a086427621a46184806484ba74bab4a774b682a6a186a276a042b460a6b7b0966184a0649083b0528460a6b8a9b7a8b798b7a6b786b7a09797b6b276))).map Grid.toRows)
private def box22006_8_gram22_run0 : Option (Grid 12) := box22006_8_gram22_run0Rows.map Grid.ofRows
private theorem box22006_8_gram22_run0_eq : (box22006_8_gram20_right.bind (run row22006Orientation.signs 32 0x8261824184212130321021a461848421a1902130321082b784a7a186a086427621a46184806484ba74bab4a774b682a6a186a276a042b460a6b7b0966184a0649083b0528460a6b8a9b7a8b798b7a6b786b7a09797b6b276)) = box22006_8_gram22_run0 := by decide +kernel

private def box22006_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram22_run0.bind (run row22006Orientation.signs 12 0x8261824184212130321021a461848421a1902130321082b7))).map Grid.toRows)
private def box22006_8_gram22_run32 : Option (Grid 12) := box22006_8_gram22_run32Rows.map Grid.ofRows
private theorem box22006_8_gram22_run32_eq : (box22006_8_gram22_run0.bind (run row22006Orientation.signs 12 0x8261824184212130321021a461848421a1902130321082b7)) = box22006_8_gram22_run32 := by decide +kernel

private theorem box22006_8_gram22_run : box22006_8_gram20_right.bind (run row22006Orientation.signs 44 0x8261824184212130321021a461848421a1902130321082b784a7a186a086427621a46184806484ba74bab4a774b682a6a186a276a042b460a6b7b0966184a0649083b0528460a6b8a9b7a8b798b7a6b786b7a09797b6b276) = box22006_8_gram22_run32 :=
  run_from_eq row22006Orientation.signs 32 12 0x8261824184212130321021a461848421a1902130321082b784a7a186a086427621a46184806484ba74bab4a774b682a6a186a276a042b460a6b7b0966184a0649083b0528460a6b8a9b7a8b798b7a6b786b7a09797b6b276 box22006_8_gram22_run0_eq (box22006_8_gram22_run32_eq)

def box22006_8_gram22 : Tree 12 := .close 44 0x8261824184212130321021a461848421a1902130321082b784a7a186a086427621a46184806484ba74bab4a774b682a6a186a276a042b460a6b7b0966184a0649083b0528460a6b8a9b7a8b798b7a6b786b7a09797b6b276
private theorem box22006_8_gram22_checked : box22006_8_gram22.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box22006_8_gram22_run (by decide +kernel)

def box22006_8_gram20 : Tree 12 := .split 16 0x924094a29460908398b680647064b052846086b798a784a797b674b692b6b276 7 11 (-81732581130039) box22006_8_gram21 box22006_8_gram22
private theorem box22006_8_gram20_checked : box22006_8_gram20.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box22006_8_gram20_run box22006_8_gram20_left_eq box22006_8_gram20_right_eq box22006_8_gram21_checked box22006_8_gram22_checked

def box22006_8_gram16 : Tree 12 := .split 1 0xa8b7 6 11 (79713096845180) box22006_8_gram17 box22006_8_gram20
private theorem box22006_8_gram16_checked : box22006_8_gram16.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box22006_8_gram16_run box22006_8_gram16_left_eq box22006_8_gram16_right_eq box22006_8_gram17_checked box22006_8_gram20_checked

def box22006_8_gram12 : Tree 12 := .split 3 0x706484b674b6 7 11 (-93197953583197) box22006_8_gram13 box22006_8_gram16
private theorem box22006_8_gram12_checked : box22006_8_gram12.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box22006_8_gram12_run box22006_8_gram12_left_eq box22006_8_gram12_right_eq box22006_8_gram13_checked box22006_8_gram16_checked

def box22006_8_gram6 : Tree 12 := .split 0 0x0 6 11 (61277304184870) box22006_8_gram7 box22006_8_gram12
private theorem box22006_8_gram6_checked : box22006_8_gram6.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box22006_8_gram6_run box22006_8_gram6_left_eq box22006_8_gram6_right_eq box22006_8_gram7_checked box22006_8_gram12_checked

private def box22006_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram5_right.bind (run row22006Orientation.signs 20 0xa6b8b7a8a8b7b7a8a8b786b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7))).map Grid.toRows)
private def box22006_8_gram23_run0 : Option (Grid 12) := box22006_8_gram23_run0Rows.map Grid.ofRows
private theorem box22006_8_gram23_run0_eq : (box22006_8_gram5_right.bind (run row22006Orientation.signs 20 0xa6b8b7a8a8b7b7a8a8b786b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7)) = box22006_8_gram23_run0 := by decide +kernel

private theorem box22006_8_gram23_run : box22006_8_gram5_right.bind (run row22006Orientation.signs 20 0xa6b8b7a8a8b7b7a8a8b786b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7) = box22006_8_gram23_run0 :=
  box22006_8_gram23_run0_eq

private def box22006_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram23_run0 0 0 6 11 (61277304184870) false).map Grid.toRows)
private def box22006_8_gram23_left : Option (Grid 12) := box22006_8_gram23_leftRows.map Grid.ofRows
private theorem box22006_8_gram23_left_eq : splitChild? row22006Orientation.signs box22006_8_gram23_run0 0 0 6 11 (61277304184870) false = box22006_8_gram23_left := by decide +kernel

private def box22006_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram23_run0 0 0 6 11 (61277304184870) true).map Grid.toRows)
private def box22006_8_gram23_right : Option (Grid 12) := box22006_8_gram23_rightRows.map Grid.ofRows
private theorem box22006_8_gram23_right_eq : splitChild? row22006Orientation.signs box22006_8_gram23_run0 0 0 6 11 (61277304184870) true = box22006_8_gram23_right := by decide +kernel

private def box22006_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram23_left.bind (run row22006Orientation.signs 23 0xa26442a3a283a382a3428241432121303210a3b8a6b742862186a276618484a28460a6b8a6b786b782b7b27684a2))).map Grid.toRows)
private def box22006_8_gram24_run0 : Option (Grid 12) := box22006_8_gram24_run0Rows.map Grid.ofRows
private theorem box22006_8_gram24_run0_eq : (box22006_8_gram23_left.bind (run row22006Orientation.signs 23 0xa26442a3a283a382a3428241432121303210a3b8a6b742862186a276618484a28460a6b8a6b786b782b7b27684a2)) = box22006_8_gram24_run0 := by decide +kernel

private theorem box22006_8_gram24_run : box22006_8_gram23_left.bind (run row22006Orientation.signs 23 0xa26442a3a283a382a3428241432121303210a3b8a6b742862186a276618484a28460a6b8a6b786b782b7b27684a2) = box22006_8_gram24_run0 :=
  box22006_8_gram24_run0_eq

def box22006_8_gram24 : Tree 12 := .close 23 0xa26442a3a283a382a3428241432121303210a3b8a6b742862186a276618484a28460a6b8a6b786b782b7b27684a2
private theorem box22006_8_gram24_checked : box22006_8_gram24.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box22006_8_gram24_run (by decide +kernel)

private def box22006_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram23_right.bind (run row22006Orientation.signs 32 0x762121307120321070a971a861a871a421a461a2a142a04221303210a1862186a08642766184a164a064806484a261822130321086a774a682a62186a276618484a2a6b786b782b7b276))).map Grid.toRows)
private def box22006_8_gram25_run0 : Option (Grid 12) := box22006_8_gram25_run0Rows.map Grid.ofRows
private theorem box22006_8_gram25_run0_eq : (box22006_8_gram23_right.bind (run row22006Orientation.signs 32 0x762121307120321070a971a861a871a421a461a2a142a04221303210a1862186a08642766184a164a064806484a261822130321086a774a682a62186a276618484a2a6b786b782b7b276)) = box22006_8_gram25_run0 := by decide +kernel

private def box22006_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram25_run0.bind (run row22006Orientation.signs 5 0x762121307120321070a9))).map Grid.toRows)
private def box22006_8_gram25_run32 : Option (Grid 12) := box22006_8_gram25_run32Rows.map Grid.ofRows
private theorem box22006_8_gram25_run32_eq : (box22006_8_gram25_run0.bind (run row22006Orientation.signs 5 0x762121307120321070a9)) = box22006_8_gram25_run32 := by decide +kernel

private theorem box22006_8_gram25_run : box22006_8_gram23_right.bind (run row22006Orientation.signs 37 0x762121307120321070a971a861a871a421a461a2a142a04221303210a1862186a08642766184a164a064806484a261822130321086a774a682a62186a276618484a2a6b786b782b7b276) = box22006_8_gram25_run32 :=
  run_from_eq row22006Orientation.signs 32 5 0x762121307120321070a971a861a871a421a461a2a142a04221303210a1862186a08642766184a164a064806484a261822130321086a774a682a62186a276618484a2a6b786b782b7b276 box22006_8_gram25_run0_eq (box22006_8_gram25_run32_eq)

def box22006_8_gram25 : Tree 12 := .close 37 0x762121307120321070a971a861a871a421a461a2a142a04221303210a1862186a08642766184a164a064806484a261822130321086a774a682a62186a276618484a2a6b786b782b7b276
private theorem box22006_8_gram25_checked : box22006_8_gram25.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box22006_8_gram25_run (by decide +kernel)

def box22006_8_gram23 : Tree 12 := .split 20 0xa6b8b7a8a8b7b7a8a8b786b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7 6 11 (61277304184870) box22006_8_gram24 box22006_8_gram25
private theorem box22006_8_gram23_checked : box22006_8_gram23.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box22006_8_gram23_run box22006_8_gram23_left_eq box22006_8_gram23_right_eq box22006_8_gram24_checked box22006_8_gram25_checked

def box22006_8_gram5 : Tree 12 := .split 0 0x0 7 11 (-70267208676881) box22006_8_gram6 box22006_8_gram23
private theorem box22006_8_gram5_checked : box22006_8_gram5.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box22006_8_gram5_run box22006_8_gram5_left_eq box22006_8_gram5_right_eq box22006_8_gram6_checked box22006_8_gram23_checked

private def box22006_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram4_right.bind (run row22006Orientation.signs 4 0x6532658163b9b386))).map Grid.toRows)
private def box22006_8_gram26_run0 : Option (Grid 12) := box22006_8_gram26_run0Rows.map Grid.ofRows
private theorem box22006_8_gram26_run0_eq : (box22006_8_gram4_right.bind (run row22006Orientation.signs 4 0x6532658163b9b386)) = box22006_8_gram26_run0 := by decide +kernel

private theorem box22006_8_gram26_run : box22006_8_gram4_right.bind (run row22006Orientation.signs 4 0x6532658163b9b386) = box22006_8_gram26_run0 :=
  box22006_8_gram26_run0_eq

private def box22006_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram26_run0 0 0 7 11 (-70267208676881) false).map Grid.toRows)
private def box22006_8_gram26_left : Option (Grid 12) := box22006_8_gram26_leftRows.map Grid.ofRows
private theorem box22006_8_gram26_left_eq : splitChild? row22006Orientation.signs box22006_8_gram26_run0 0 0 7 11 (-70267208676881) false = box22006_8_gram26_left := by decide +kernel

private def box22006_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_8_gram26_run0 0 0 7 11 (-70267208676881) true).map Grid.toRows)
private def box22006_8_gram26_right : Option (Grid 12) := box22006_8_gram26_rightRows.map Grid.ofRows
private theorem box22006_8_gram26_right_eq : splitChild? row22006Orientation.signs box22006_8_gram26_run0 0 0 7 11 (-70267208676881) true = box22006_8_gram26_right := by decide +kernel

private def box22006_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram26_left.bind (run row22006Orientation.signs 10 0x3160613063b9b3866184635265b784a784b674b6))).map Grid.toRows)
private def box22006_8_gram27_run0 : Option (Grid 12) := box22006_8_gram27_run0Rows.map Grid.ofRows
private theorem box22006_8_gram27_run0_eq : (box22006_8_gram26_left.bind (run row22006Orientation.signs 10 0x3160613063b9b3866184635265b784a784b674b6)) = box22006_8_gram27_run0 := by decide +kernel

private theorem box22006_8_gram27_run : box22006_8_gram26_left.bind (run row22006Orientation.signs 10 0x3160613063b9b3866184635265b784a784b674b6) = box22006_8_gram27_run0 :=
  box22006_8_gram27_run0_eq

def box22006_8_gram27 : Tree 12 := .close 10 0x3160613063b9b3866184635265b784a784b674b6
private theorem box22006_8_gram27_checked : box22006_8_gram27.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box22006_8_gram27_run (by decide +kernel)

private def box22006_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_8_gram26_right.bind (run row22006Orientation.signs 25 0x1063614363a243a24361613063b9a3b8a8b7a6b7b396b386b675618463a2a3b8b7a8a8b7a6b784a784b674b6b675b7a8a8b7))).map Grid.toRows)
private def box22006_8_gram28_run0 : Option (Grid 12) := box22006_8_gram28_run0Rows.map Grid.ofRows
private theorem box22006_8_gram28_run0_eq : (box22006_8_gram26_right.bind (run row22006Orientation.signs 25 0x1063614363a243a24361613063b9a3b8a8b7a6b7b396b386b675618463a2a3b8b7a8a8b7a6b784a784b674b6b675b7a8a8b7)) = box22006_8_gram28_run0 := by decide +kernel

private theorem box22006_8_gram28_run : box22006_8_gram26_right.bind (run row22006Orientation.signs 25 0x1063614363a243a24361613063b9a3b8a8b7a6b7b396b386b675618463a2a3b8b7a8a8b7a6b784a784b674b6b675b7a8a8b7) = box22006_8_gram28_run0 :=
  box22006_8_gram28_run0_eq

def box22006_8_gram28 : Tree 12 := .close 25 0x1063614363a243a24361613063b9a3b8a8b7a6b7b396b386b675618463a2a3b8b7a8a8b7a6b784a784b674b6b675b7a8a8b7
private theorem box22006_8_gram28_checked : box22006_8_gram28.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box22006_8_gram28_run (by decide +kernel)

def box22006_8_gram26 : Tree 12 := .split 4 0x6532658163b9b386 7 11 (-70267208676881) box22006_8_gram27 box22006_8_gram28
private theorem box22006_8_gram26_checked : box22006_8_gram26.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box22006_8_gram26_run box22006_8_gram26_left_eq box22006_8_gram26_right_eq box22006_8_gram27_checked box22006_8_gram28_checked

def box22006_8_gram4 : Tree 12 := .split 20 0x8253502121303210215321303210215321303210215321303210215321303210a8b7215321303210 6 11 (98148889505491) box22006_8_gram5 box22006_8_gram26
private theorem box22006_8_gram4_checked : box22006_8_gram4.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box22006_8_gram4_run box22006_8_gram4_left_eq box22006_8_gram4_right_eq box22006_8_gram5_checked box22006_8_gram26_checked

def box22006_8_gram0 : Tree 12 := .split 13 0x2153805150212130321021532130321073856185946021303210 7 11 (-116128698489512) box22006_8_gram1 box22006_8_gram4
private theorem box22006_8_gram0_checked : box22006_8_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_8_start = true :=
  Tree.checkToFrom_split_eq box22006_8_gram0_run box22006_8_gram0_left_eq box22006_8_gram0_right_eq box22006_8_gram1_checked box22006_8_gram4_checked

def box22006_8 : CoherenceTree 12 := .box box22006_8_gram0

theorem box22006_8_checked : box22006_8.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box22006_8_gram0)
    box22006_8_start_eq box22006_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
