module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_8_gram65_run : box18909_8_gram47_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram47_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram47_right

private def box18909_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram47_right 0 0 1 9 (52557062044436) false).map Grid.toRows)
private def box18909_8_gram65_left : Option (Grid 12) := box18909_8_gram65_leftRows.map Grid.ofRows
private theorem box18909_8_gram65_left_eq : splitChild? row18909Orientation.signs box18909_8_gram47_right 0 0 1 9 (52557062044436) false = box18909_8_gram65_left := by decide +kernel

private def box18909_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram47_right 0 0 1 9 (52557062044436) true).map Grid.toRows)
private def box18909_8_gram65_right : Option (Grid 12) := box18909_8_gram65_rightRows.map Grid.ofRows
private theorem box18909_8_gram65_right_eq : splitChild? row18909Orientation.signs box18909_8_gram47_right 0 0 1 9 (52557062044436) true = box18909_8_gram65_right := by decide +kernel

private def box18909_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram65_left.bind (run row18909Orientation.signs 3 0x619474914391))).map Grid.toRows)
private def box18909_8_gram66_run0 : Option (Grid 12) := box18909_8_gram66_run0Rows.map Grid.ofRows
private theorem box18909_8_gram66_run0_eq : (box18909_8_gram65_left.bind (run row18909Orientation.signs 3 0x619474914391)) = box18909_8_gram66_run0 := by decide +kernel

private theorem box18909_8_gram66_run : box18909_8_gram65_left.bind (run row18909Orientation.signs 3 0x619474914391) = box18909_8_gram66_run0 :=
  box18909_8_gram66_run0_eq

private def box18909_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram66_run0 0 0 3 9 (-80182426820811) false).map Grid.toRows)
private def box18909_8_gram66_left : Option (Grid 12) := box18909_8_gram66_leftRows.map Grid.ofRows
private theorem box18909_8_gram66_left_eq : splitChild? row18909Orientation.signs box18909_8_gram66_run0 0 0 3 9 (-80182426820811) false = box18909_8_gram66_left := by decide +kernel

private def box18909_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram66_run0 0 0 3 9 (-80182426820811) true).map Grid.toRows)
private def box18909_8_gram66_right : Option (Grid 12) := box18909_8_gram66_rightRows.map Grid.ofRows
private theorem box18909_8_gram66_right_eq : splitChild? row18909Orientation.signs box18909_8_gram66_run0 0 0 3 9 (-80182426820811) true = box18909_8_gram66_right := by decide +kernel

private def box18909_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram66_left.bind (run row18909Orientation.signs 6 0x63906397a175759371939031))).map Grid.toRows)
private def box18909_8_gram67_run0 : Option (Grid 12) := box18909_8_gram67_run0Rows.map Grid.ofRows
private theorem box18909_8_gram67_run0_eq : (box18909_8_gram66_left.bind (run row18909Orientation.signs 6 0x63906397a175759371939031)) = box18909_8_gram67_run0 := by decide +kernel

private theorem box18909_8_gram67_run : box18909_8_gram66_left.bind (run row18909Orientation.signs 6 0x63906397a175759371939031) = box18909_8_gram67_run0 :=
  box18909_8_gram67_run0_eq

private def box18909_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram67_run0 0 0 5 9 (44794367495975) false).map Grid.toRows)
private def box18909_8_gram67_left : Option (Grid 12) := box18909_8_gram67_leftRows.map Grid.ofRows
private theorem box18909_8_gram67_left_eq : splitChild? row18909Orientation.signs box18909_8_gram67_run0 0 0 5 9 (44794367495975) false = box18909_8_gram67_left := by decide +kernel

private def box18909_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram67_run0 0 0 5 9 (44794367495975) true).map Grid.toRows)
private def box18909_8_gram67_right : Option (Grid 12) := box18909_8_gram67_rightRows.map Grid.ofRows
private theorem box18909_8_gram67_right_eq : splitChild? row18909Orientation.signs box18909_8_gram67_run0 0 0 5 9 (44794367495975) true = box18909_8_gram67_right := by decide +kernel

private def box18909_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram67_left.bind (run row18909Orientation.signs 32 0x54962196649561959253653232105496213032102196a19592536532a9712130321021966493925343802130321021966395a19592536532a971405150212130321021966395a195619561526532659392536390321054915391a9719051))).map Grid.toRows)
private def box18909_8_gram68_run0 : Option (Grid 12) := box18909_8_gram68_run0Rows.map Grid.ofRows
private theorem box18909_8_gram68_run0_eq : (box18909_8_gram67_left.bind (run row18909Orientation.signs 32 0x54962196649561959253653232105496213032102196a19592536532a9712130321021966493925343802130321021966395a19592536532a971405150212130321021966395a195619561526532659392536390321054915391a9719051)) = box18909_8_gram68_run0 := by decide +kernel

private def box18909_8_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram68_run0.bind (run row18909Orientation.signs 15 0x54962196649561959253653232105496213032102196a19592536532a971))).map Grid.toRows)
private def box18909_8_gram68_run32 : Option (Grid 12) := box18909_8_gram68_run32Rows.map Grid.ofRows
private theorem box18909_8_gram68_run32_eq : (box18909_8_gram68_run0.bind (run row18909Orientation.signs 15 0x54962196649561959253653232105496213032102196a19592536532a971)) = box18909_8_gram68_run32 := by decide +kernel

private theorem box18909_8_gram68_run : box18909_8_gram67_left.bind (run row18909Orientation.signs 47 0x54962196649561959253653232105496213032102196a19592536532a9712130321021966493925343802130321021966395a19592536532a971405150212130321021966395a195619561526532659392536390321054915391a9719051) = box18909_8_gram68_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x54962196649561959253653232105496213032102196a19592536532a9712130321021966493925343802130321021966395a19592536532a971405150212130321021966395a195619561526532659392536390321054915391a9719051 box18909_8_gram68_run0_eq (box18909_8_gram68_run32_eq)

private def box18909_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram68_run32 0 0 1 9 (37394048221264) false).map Grid.toRows)
private def box18909_8_gram68_left : Option (Grid 12) := box18909_8_gram68_leftRows.map Grid.ofRows
private theorem box18909_8_gram68_left_eq : splitChild? row18909Orientation.signs box18909_8_gram68_run32 0 0 1 9 (37394048221264) false = box18909_8_gram68_left := by decide +kernel

private def box18909_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram68_run32 0 0 1 9 (37394048221264) true).map Grid.toRows)
private def box18909_8_gram68_right : Option (Grid 12) := box18909_8_gram68_rightRows.map Grid.ofRows
private theorem box18909_8_gram68_right_eq : splitChild? row18909Orientation.signs box18909_8_gram68_run32 0 0 1 9 (37394048221264) true = box18909_8_gram68_right := by decide +kernel

private def box18909_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram68_left.bind (run row18909Orientation.signs 32 0x63baa6b8b3a8a8b6a8958695a3956395986585949853865365325432a691a391a97185414321984021303210429621966495a195619561947193925381436532549153914391a971925140519031))).map Grid.toRows)
private def box18909_8_gram69_run0 : Option (Grid 12) := box18909_8_gram69_run0Rows.map Grid.ofRows
private theorem box18909_8_gram69_run0_eq : (box18909_8_gram68_left.bind (run row18909Orientation.signs 32 0x63baa6b8b3a8a8b6a8958695a3956395986585949853865365325432a691a391a97185414321984021303210429621966495a195619561947193925381436532549153914391a971925140519031)) = box18909_8_gram69_run0 := by decide +kernel

private def box18909_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram69_run0.bind (run row18909Orientation.signs 7 0x63baa6b8b3a8a8b6a8958695a395))).map Grid.toRows)
private def box18909_8_gram69_run32 : Option (Grid 12) := box18909_8_gram69_run32Rows.map Grid.ofRows
private theorem box18909_8_gram69_run32_eq : (box18909_8_gram69_run0.bind (run row18909Orientation.signs 7 0x63baa6b8b3a8a8b6a8958695a395)) = box18909_8_gram69_run32 := by decide +kernel

private theorem box18909_8_gram69_run : box18909_8_gram68_left.bind (run row18909Orientation.signs 39 0x63baa6b8b3a8a8b6a8958695a3956395986585949853865365325432a691a391a97185414321984021303210429621966495a195619561947193925381436532549153914391a971925140519031) = box18909_8_gram69_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x63baa6b8b3a8a8b6a8958695a3956395986585949853865365325432a691a391a97185414321984021303210429621966495a195619561947193925381436532549153914391a971925140519031 box18909_8_gram69_run0_eq (box18909_8_gram69_run32_eq)

def box18909_8_gram69 : Tree 12 := .close 39 0x63baa6b8b3a8a8b6a8958695a3956395986585949853865365325432a691a391a97185414321984021303210429621966495a195619561947193925381436532549153914391a971925140519031
private theorem box18909_8_gram69_checked : box18909_8_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram68_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram69_run (by decide +kernel)

private def box18909_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram68_right.bind (run row18909Orientation.signs 11 0x21959265916521656594619492536532549153913210))).map Grid.toRows)
private def box18909_8_gram70_run0 : Option (Grid 12) := box18909_8_gram70_run0Rows.map Grid.ofRows
private theorem box18909_8_gram70_run0_eq : (box18909_8_gram68_right.bind (run row18909Orientation.signs 11 0x21959265916521656594619492536532549153913210)) = box18909_8_gram70_run0 := by decide +kernel

private theorem box18909_8_gram70_run : box18909_8_gram68_right.bind (run row18909Orientation.signs 11 0x21959265916521656594619492536532549153913210) = box18909_8_gram70_run0 :=
  box18909_8_gram70_run0_eq

def box18909_8_gram70 : Tree 12 := .close 11 0x21959265916521656594619492536532549153913210
private theorem box18909_8_gram70_checked : box18909_8_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram68_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram70_run (by decide +kernel)

def box18909_8_gram68 : Tree 12 := .split 47 0x54962196649561959253653232105496213032102196a19592536532a9712130321021966493925343802130321021966395a19592536532a971405150212130321021966395a195619561526532659392536390321054915391a9719051 1 9 (37394048221264) box18909_8_gram69 box18909_8_gram70
private theorem box18909_8_gram68_checked : box18909_8_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram67_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram68_run box18909_8_gram68_left_eq box18909_8_gram68_right_eq box18909_8_gram69_checked box18909_8_gram70_checked

private def box18909_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram67_right.bind (run row18909Orientation.signs 28 0xa195619521536532a971213032106395a1959253a971438021303210a195215361526532a971405121303210a1956593215354915391a971))).map Grid.toRows)
private def box18909_8_gram71_run0 : Option (Grid 12) := box18909_8_gram71_run0Rows.map Grid.ofRows
private theorem box18909_8_gram71_run0_eq : (box18909_8_gram67_right.bind (run row18909Orientation.signs 28 0xa195619521536532a971213032106395a1959253a971438021303210a195215361526532a971405121303210a1956593215354915391a971)) = box18909_8_gram71_run0 := by decide +kernel

private theorem box18909_8_gram71_run : box18909_8_gram67_right.bind (run row18909Orientation.signs 28 0xa195619521536532a971213032106395a1959253a971438021303210a195215361526532a971405121303210a1956593215354915391a971) = box18909_8_gram71_run0 :=
  box18909_8_gram71_run0_eq

private def box18909_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram71_run0 0 0 1 9 (37394048221264) false).map Grid.toRows)
private def box18909_8_gram71_left : Option (Grid 12) := box18909_8_gram71_leftRows.map Grid.ofRows
private theorem box18909_8_gram71_left_eq : splitChild? row18909Orientation.signs box18909_8_gram71_run0 0 0 1 9 (37394048221264) false = box18909_8_gram71_left := by decide +kernel

private def box18909_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram71_run0 0 0 1 9 (37394048221264) true).map Grid.toRows)
private def box18909_8_gram71_right : Option (Grid 12) := box18909_8_gram71_rightRows.map Grid.ofRows
private theorem box18909_8_gram71_right_eq : splitChild? row18909Orientation.signs box18909_8_gram71_run0 0 0 1 9 (37394048221264) true = box18909_8_gram71_right := by decide +kernel

private def box18909_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram71_left.bind (run row18909Orientation.signs 32 0x9853986292518631923182312130321086ba85a981a9a8b682b6b296a8956395a195b265859498538653925321536172653272a1a6917691a2917291a9718541984021303210b5a66395a195859461947193215381436172653272a1a6917691549153914391a2917291a9719251905198319031502121303210))).map Grid.toRows)
private def box18909_8_gram72_run0 : Option (Grid 12) := box18909_8_gram72_run0Rows.map Grid.ofRows
private theorem box18909_8_gram72_run0_eq : (box18909_8_gram71_left.bind (run row18909Orientation.signs 32 0x9853986292518631923182312130321086ba85a981a9a8b682b6b296a8956395a195b265859498538653925321536172653272a1a6917691a2917291a9718541984021303210b5a66395a195859461947193215381436172653272a1a6917691549153914391a2917291a9719251905198319031502121303210)) = box18909_8_gram72_run0 := by decide +kernel

private def box18909_8_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram72_run0.bind (run row18909Orientation.signs 29 0x9853986292518631923182312130321086ba85a981a9a8b682b6b296a8956395a195b265859498538653925321536172653272a1a6917691a291))).map Grid.toRows)
private def box18909_8_gram72_run32 : Option (Grid 12) := box18909_8_gram72_run32Rows.map Grid.ofRows
private theorem box18909_8_gram72_run32_eq : (box18909_8_gram72_run0.bind (run row18909Orientation.signs 29 0x9853986292518631923182312130321086ba85a981a9a8b682b6b296a8956395a195b265859498538653925321536172653272a1a6917691a291)) = box18909_8_gram72_run32 := by decide +kernel

private theorem box18909_8_gram72_run : box18909_8_gram71_left.bind (run row18909Orientation.signs 61 0x9853986292518631923182312130321086ba85a981a9a8b682b6b296a8956395a195b265859498538653925321536172653272a1a6917691a2917291a9718541984021303210b5a66395a195859461947193215381436172653272a1a6917691549153914391a2917291a9719251905198319031502121303210) = box18909_8_gram72_run32 :=
  run_from_eq row18909Orientation.signs 32 29 0x9853986292518631923182312130321086ba85a981a9a8b682b6b296a8956395a195b265859498538653925321536172653272a1a6917691a2917291a9718541984021303210b5a66395a195859461947193215381436172653272a1a6917691549153914391a2917291a9719251905198319031502121303210 box18909_8_gram72_run0_eq (box18909_8_gram72_run32_eq)

def box18909_8_gram72 : Tree 12 := .close 61 0x9853986292518631923182312130321086ba85a981a9a8b682b6b296a8956395a195b265859498538653925321536172653272a1a6917691a2917291a9718541984021303210b5a66395a195859461947193215381436172653272a1a6917691549153914391a2917291a9719251905198319031502121303210
private theorem box18909_8_gram72_checked : box18909_8_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram71_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram72_run (by decide +kernel)

private def box18909_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram71_right.bind (run row18909Orientation.signs 8 0x21966195619464539253549153919251))).map Grid.toRows)
private def box18909_8_gram73_run0 : Option (Grid 12) := box18909_8_gram73_run0Rows.map Grid.ofRows
private theorem box18909_8_gram73_run0_eq : (box18909_8_gram71_right.bind (run row18909Orientation.signs 8 0x21966195619464539253549153919251)) = box18909_8_gram73_run0 := by decide +kernel

private theorem box18909_8_gram73_run : box18909_8_gram71_right.bind (run row18909Orientation.signs 8 0x21966195619464539253549153919251) = box18909_8_gram73_run0 :=
  box18909_8_gram73_run0_eq

def box18909_8_gram73 : Tree 12 := .close 8 0x21966195619464539253549153919251
private theorem box18909_8_gram73_checked : box18909_8_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram71_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram73_run (by decide +kernel)

def box18909_8_gram71 : Tree 12 := .split 28 0xa195619521536532a971213032106395a1959253a971438021303210a195215361526532a971405121303210a1956593215354915391a971 1 9 (37394048221264) box18909_8_gram72 box18909_8_gram73
private theorem box18909_8_gram71_checked : box18909_8_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram67_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram71_run box18909_8_gram71_left_eq box18909_8_gram71_right_eq box18909_8_gram72_checked box18909_8_gram73_checked

def box18909_8_gram67 : Tree 12 := .split 6 0x63906397a175759371939031 5 9 (44794367495975) box18909_8_gram68 box18909_8_gram71
private theorem box18909_8_gram67_checked : box18909_8_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram67_run box18909_8_gram67_left_eq box18909_8_gram67_right_eq box18909_8_gram68_checked box18909_8_gram71_checked

private def box18909_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram66_right.bind (run row18909Orientation.signs 32 0x21536172769121303210213032106395619572939253215361526532213032107693659321536392639092536052729190515021213032109253215353919031))).map Grid.toRows)
private def box18909_8_gram74_run0 : Option (Grid 12) := box18909_8_gram74_run0Rows.map Grid.ofRows
private theorem box18909_8_gram74_run0_eq : (box18909_8_gram66_right.bind (run row18909Orientation.signs 32 0x21536172769121303210213032106395619572939253215361526532213032107693659321536392639092536052729190515021213032109253215353919031)) = box18909_8_gram74_run0 := by decide +kernel

private theorem box18909_8_gram74_run : box18909_8_gram66_right.bind (run row18909Orientation.signs 32 0x21536172769121303210213032106395619572939253215361526532213032107693659321536392639092536052729190515021213032109253215353919031) = box18909_8_gram74_run0 :=
  box18909_8_gram74_run0_eq

private def box18909_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram74_run0 0 0 5 9 (44794367495975) false).map Grid.toRows)
private def box18909_8_gram74_left : Option (Grid 12) := box18909_8_gram74_leftRows.map Grid.ofRows
private theorem box18909_8_gram74_left_eq : splitChild? row18909Orientation.signs box18909_8_gram74_run0 0 0 5 9 (44794367495975) false = box18909_8_gram74_left := by decide +kernel

private def box18909_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram74_run0 0 0 5 9 (44794367495975) true).map Grid.toRows)
private def box18909_8_gram74_right : Option (Grid 12) := box18909_8_gram74_rightRows.map Grid.ofRows
private theorem box18909_8_gram74_right_eq : splitChild? row18909Orientation.signs box18909_8_gram74_run0 0 0 5 9 (44794367495975) true = box18909_8_gram74_right := by decide +kernel

private def box18909_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram74_left.bind (run row18909Orientation.signs 32 0x2196925332104296647276914251213032107296429621967293925364726172769142512130321072964296219672939253213032102196619564939253653254915391))).map Grid.toRows)
private def box18909_8_gram75_run0 : Option (Grid 12) := box18909_8_gram75_run0Rows.map Grid.ofRows
private theorem box18909_8_gram75_run0_eq : (box18909_8_gram74_left.bind (run row18909Orientation.signs 32 0x2196925332104296647276914251213032107296429621967293925364726172769142512130321072964296219672939253213032102196619564939253653254915391)) = box18909_8_gram75_run0 := by decide +kernel

private def box18909_8_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram75_run0.bind (run row18909Orientation.signs 2 0x21969253))).map Grid.toRows)
private def box18909_8_gram75_run32 : Option (Grid 12) := box18909_8_gram75_run32Rows.map Grid.ofRows
private theorem box18909_8_gram75_run32_eq : (box18909_8_gram75_run0.bind (run row18909Orientation.signs 2 0x21969253)) = box18909_8_gram75_run32 := by decide +kernel

private theorem box18909_8_gram75_run : box18909_8_gram74_left.bind (run row18909Orientation.signs 34 0x2196925332104296647276914251213032107296429621967293925364726172769142512130321072964296219672939253213032102196619564939253653254915391) = box18909_8_gram75_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x2196925332104296647276914251213032107296429621967293925364726172769142512130321072964296219672939253213032102196619564939253653254915391 box18909_8_gram75_run0_eq (box18909_8_gram75_run32_eq)

private def box18909_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram75_run32 0 0 1 9 (37394048221264) false).map Grid.toRows)
private def box18909_8_gram75_left : Option (Grid 12) := box18909_8_gram75_leftRows.map Grid.ofRows
private theorem box18909_8_gram75_left_eq : splitChild? row18909Orientation.signs box18909_8_gram75_run32 0 0 1 9 (37394048221264) false = box18909_8_gram75_left := by decide +kernel

private def box18909_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram75_run32 0 0 1 9 (37394048221264) true).map Grid.toRows)
private def box18909_8_gram75_right : Option (Grid 12) := box18909_8_gram75_rightRows.map Grid.ofRows
private theorem box18909_8_gram75_right_eq : splitChild? row18909Orientation.signs box18909_8_gram75_run32 0 0 1 9 (37394048221264) true = box18909_8_gram75_right := by decide +kernel

private def box18909_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram75_left.bind (run row18909Orientation.signs 32 0x9286985386538543639265325432435192518541923182315421532143212130321082964296219664956194985381436532649154915391925185419231432121303210))).map Grid.toRows)
private def box18909_8_gram76_run0 : Option (Grid 12) := box18909_8_gram76_run0Rows.map Grid.ofRows
private theorem box18909_8_gram76_run0_eq : (box18909_8_gram75_left.bind (run row18909Orientation.signs 32 0x9286985386538543639265325432435192518541923182315421532143212130321082964296219664956194985381436532649154915391925185419231432121303210)) = box18909_8_gram76_run0 := by decide +kernel

private def box18909_8_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram76_run0.bind (run row18909Orientation.signs 2 0x92869853))).map Grid.toRows)
private def box18909_8_gram76_run32 : Option (Grid 12) := box18909_8_gram76_run32Rows.map Grid.ofRows
private theorem box18909_8_gram76_run32_eq : (box18909_8_gram76_run0.bind (run row18909Orientation.signs 2 0x92869853)) = box18909_8_gram76_run32 := by decide +kernel

private theorem box18909_8_gram76_run : box18909_8_gram75_left.bind (run row18909Orientation.signs 34 0x9286985386538543639265325432435192518541923182315421532143212130321082964296219664956194985381436532649154915391925185419231432121303210) = box18909_8_gram76_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x9286985386538543639265325432435192518541923182315421532143212130321082964296219664956194985381436532649154915391925185419231432121303210 box18909_8_gram76_run0_eq (box18909_8_gram76_run32_eq)

def box18909_8_gram76 : Tree 12 := .close 34 0x9286985386538543639265325432435192518541923182315421532143212130321082964296219664956194985381436532649154915391925185419231432121303210
private theorem box18909_8_gram76_checked : box18909_8_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram75_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram76_run (by decide +kernel)

private def box18909_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram75_right.bind (run row18909Orientation.signs 9 0x217621656594619464536532549153913210))).map Grid.toRows)
private def box18909_8_gram77_run0 : Option (Grid 12) := box18909_8_gram77_run0Rows.map Grid.ofRows
private theorem box18909_8_gram77_run0_eq : (box18909_8_gram75_right.bind (run row18909Orientation.signs 9 0x217621656594619464536532549153913210)) = box18909_8_gram77_run0 := by decide +kernel

private theorem box18909_8_gram77_run : box18909_8_gram75_right.bind (run row18909Orientation.signs 9 0x217621656594619464536532549153913210) = box18909_8_gram77_run0 :=
  box18909_8_gram77_run0_eq

def box18909_8_gram77 : Tree 12 := .close 9 0x217621656594619464536532549153913210
private theorem box18909_8_gram77_checked : box18909_8_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram75_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram77_run (by decide +kernel)

def box18909_8_gram75 : Tree 12 := .split 34 0x2196925332104296647276914251213032107296429621967293925364726172769142512130321072964296219672939253213032102196619564939253653254915391 1 9 (37394048221264) box18909_8_gram76 box18909_8_gram77
private theorem box18909_8_gram75_checked : box18909_8_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram74_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram75_run box18909_8_gram75_left_eq box18909_8_gram75_right_eq box18909_8_gram76_checked box18909_8_gram77_checked

private def box18909_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram74_right.bind (run row18909Orientation.signs 32 0x5342329142515341542143214380428021303210829692869853865392532153853221303210829698538653925321534051854182312130321021538143653254324321213032104296639592532153647265327691925142312130321042967293925321536472617276919251423143802130321042967293925321536472617276919251405142315031213032104296649372939253215361727691549153917291925121303210))).map Grid.toRows)
private def box18909_8_gram78_run0 : Option (Grid 12) := box18909_8_gram78_run0Rows.map Grid.ofRows
private theorem box18909_8_gram78_run0_eq : (box18909_8_gram74_right.bind (run row18909Orientation.signs 32 0x5342329142515341542143214380428021303210829692869853865392532153853221303210829698538653925321534051854182312130321021538143653254324321213032104296639592532153647265327691925142312130321042967293925321536472617276919251423143802130321042967293925321536472617276919251405142315031213032104296649372939253215361727691549153917291925121303210)) = box18909_8_gram78_run0 := by decide +kernel

private def box18909_8_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram78_run0.bind (run row18909Orientation.signs 32 0x53423291425153415421432143804280213032108296928698538653925321538532213032108296985386539253215340518541823121303210215381436532543243212130321042966395925321536472653276919251423121303210429672939253215364726172))).map Grid.toRows)
private def box18909_8_gram78_run32 : Option (Grid 12) := box18909_8_gram78_run32Rows.map Grid.ofRows
private theorem box18909_8_gram78_run32_eq : (box18909_8_gram78_run0.bind (run row18909Orientation.signs 32 0x53423291425153415421432143804280213032108296928698538653925321538532213032108296985386539253215340518541823121303210215381436532543243212130321042966395925321536472653276919251423121303210429672939253215364726172)) = box18909_8_gram78_run32 := by decide +kernel

private def box18909_8_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram78_run32.bind (run row18909Orientation.signs 21 0x534232914251534154214321438042802130321082969286985386539253215385322130321082969853))).map Grid.toRows)
private def box18909_8_gram78_run64 : Option (Grid 12) := box18909_8_gram78_run64Rows.map Grid.ofRows
private theorem box18909_8_gram78_run64_eq : (box18909_8_gram78_run32.bind (run row18909Orientation.signs 21 0x534232914251534154214321438042802130321082969286985386539253215385322130321082969853)) = box18909_8_gram78_run64 := by decide +kernel

private theorem box18909_8_gram78_run : box18909_8_gram74_right.bind (run row18909Orientation.signs 85 0x5342329142515341542143214380428021303210829692869853865392532153853221303210829698538653925321534051854182312130321021538143653254324321213032104296639592532153647265327691925142312130321042967293925321536472617276919251423143802130321042967293925321536472617276919251405142315031213032104296649372939253215361727691549153917291925121303210) = box18909_8_gram78_run64 :=
  run_from_eq row18909Orientation.signs 32 53 0x5342329142515341542143214380428021303210829692869853865392532153853221303210829698538653925321534051854182312130321021538143653254324321213032104296639592532153647265327691925142312130321042967293925321536472617276919251423143802130321042967293925321536472617276919251405142315031213032104296649372939253215361727691549153917291925121303210 box18909_8_gram78_run0_eq (run_from_eq row18909Orientation.signs 32 21 0x53423291425153415421432143804280213032108296928698538653925321538532213032108296985386539253215340518541823121303210215381436532543243212130321042966395925321536472653276919251423121303210429672939253215364726172 box18909_8_gram78_run32_eq (box18909_8_gram78_run64_eq))

def box18909_8_gram78 : Tree 12 := .close 85 0x5342329142515341542143214380428021303210829692869853865392532153853221303210829698538653925321534051854182312130321021538143653254324321213032104296639592532153647265327691925142312130321042967293925321536472617276919251423143802130321042967293925321536472617276919251405142315031213032104296649372939253215361727691549153917291925121303210
private theorem box18909_8_gram78_checked : box18909_8_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram74_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram78_run (by decide +kernel)

def box18909_8_gram74 : Tree 12 := .split 32 0x21536172769121303210213032106395619572939253215361526532213032107693659321536392639092536052729190515021213032109253215353919031 5 9 (44794367495975) box18909_8_gram75 box18909_8_gram78
private theorem box18909_8_gram74_checked : box18909_8_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram66_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram74_run box18909_8_gram74_left_eq box18909_8_gram74_right_eq box18909_8_gram75_checked box18909_8_gram78_checked

def box18909_8_gram66 : Tree 12 := .split 3 0x619474914391 3 9 (-80182426820811) box18909_8_gram67 box18909_8_gram74
private theorem box18909_8_gram66_checked : box18909_8_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram66_run box18909_8_gram66_left_eq box18909_8_gram66_right_eq box18909_8_gram67_checked box18909_8_gram74_checked

private def box18909_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram65_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_8_gram79_run0 : Option (Grid 12) := box18909_8_gram79_run0Rows.map Grid.ofRows
private theorem box18909_8_gram79_run0_eq : (box18909_8_gram65_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_8_gram79_run0 := by decide +kernel

private theorem box18909_8_gram79_run : box18909_8_gram65_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_8_gram79_run0 :=
  box18909_8_gram79_run0_eq

private def box18909_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram79_run0 0 0 3 9 (-80182426820811) false).map Grid.toRows)
private def box18909_8_gram79_left : Option (Grid 12) := box18909_8_gram79_leftRows.map Grid.ofRows
private theorem box18909_8_gram79_left_eq : splitChild? row18909Orientation.signs box18909_8_gram79_run0 0 0 3 9 (-80182426820811) false = box18909_8_gram79_left := by decide +kernel

private def box18909_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram79_run0 0 0 3 9 (-80182426820811) true).map Grid.toRows)
private def box18909_8_gram79_right : Option (Grid 12) := box18909_8_gram79_rightRows.map Grid.ofRows
private theorem box18909_8_gram79_right_eq : splitChild? row18909Orientation.signs box18909_8_gram79_run0 0 0 3 9 (-80182426820811) true = box18909_8_gram79_right := by decide +kernel

private def box18909_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram79_left.bind (run row18909Orientation.signs 16 0x9261923121303210219661956194645392536152653263976593539143916390))).map Grid.toRows)
private def box18909_8_gram80_run0 : Option (Grid 12) := box18909_8_gram80_run0Rows.map Grid.ofRows
private theorem box18909_8_gram80_run0_eq : (box18909_8_gram79_left.bind (run row18909Orientation.signs 16 0x9261923121303210219661956194645392536152653263976593539143916390)) = box18909_8_gram80_run0 := by decide +kernel

private theorem box18909_8_gram80_run : box18909_8_gram79_left.bind (run row18909Orientation.signs 16 0x9261923121303210219661956194645392536152653263976593539143916390) = box18909_8_gram80_run0 :=
  box18909_8_gram80_run0_eq

def box18909_8_gram80 : Tree 12 := .close 16 0x9261923121303210219661956194645392536152653263976593539143916390
private theorem box18909_8_gram80_checked : box18909_8_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram79_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram80_run (by decide +kernel)

private def box18909_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram79_right.bind (run row18909Orientation.signs 2 0x53914391))).map Grid.toRows)
private def box18909_8_gram81_run0 : Option (Grid 12) := box18909_8_gram81_run0Rows.map Grid.ofRows
private theorem box18909_8_gram81_run0_eq : (box18909_8_gram79_right.bind (run row18909Orientation.signs 2 0x53914391)) = box18909_8_gram81_run0 := by decide +kernel

private theorem box18909_8_gram81_run : box18909_8_gram79_right.bind (run row18909Orientation.signs 2 0x53914391) = box18909_8_gram81_run0 :=
  box18909_8_gram81_run0_eq

private def box18909_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram81_run0 0 0 5 9 (44794367495975) false).map Grid.toRows)
private def box18909_8_gram81_left : Option (Grid 12) := box18909_8_gram81_leftRows.map Grid.ofRows
private theorem box18909_8_gram81_left_eq : splitChild? row18909Orientation.signs box18909_8_gram81_run0 0 0 5 9 (44794367495975) false = box18909_8_gram81_left := by decide +kernel

private def box18909_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram81_run0 0 0 5 9 (44794367495975) true).map Grid.toRows)
private def box18909_8_gram81_right : Option (Grid 12) := box18909_8_gram81_rightRows.map Grid.ofRows
private theorem box18909_8_gram81_right_eq : splitChild? row18909Orientation.signs box18909_8_gram81_run0 0 0 5 9 (44794367495975) true = box18909_8_gram81_right := by decide +kernel

private def box18909_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram81_left.bind (run row18909Orientation.signs 22 0x9165619464536152653263913210219661946593649361939253639263902130321092532153605250315391))).map Grid.toRows)
private def box18909_8_gram82_run0 : Option (Grid 12) := box18909_8_gram82_run0Rows.map Grid.ofRows
private theorem box18909_8_gram82_run0_eq : (box18909_8_gram81_left.bind (run row18909Orientation.signs 22 0x9165619464536152653263913210219661946593649361939253639263902130321092532153605250315391)) = box18909_8_gram82_run0 := by decide +kernel

private theorem box18909_8_gram82_run : box18909_8_gram81_left.bind (run row18909Orientation.signs 22 0x9165619464536152653263913210219661946593649361939253639263902130321092532153605250315391) = box18909_8_gram82_run0 :=
  box18909_8_gram82_run0_eq

def box18909_8_gram82 : Tree 12 := .close 22 0x9165619464536152653263913210219661946593649361939253639263902130321092532153605250315391
private theorem box18909_8_gram82_checked : box18909_8_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram81_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram82_run (by decide +kernel)

private def box18909_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram81_right.bind (run row18909Orientation.signs 16 0x3120219661956194645361526532639161946593649363926390609292539051))).map Grid.toRows)
private def box18909_8_gram83_run0 : Option (Grid 12) := box18909_8_gram83_run0Rows.map Grid.ofRows
private theorem box18909_8_gram83_run0_eq : (box18909_8_gram81_right.bind (run row18909Orientation.signs 16 0x3120219661956194645361526532639161946593649363926390609292539051)) = box18909_8_gram83_run0 := by decide +kernel

private theorem box18909_8_gram83_run : box18909_8_gram81_right.bind (run row18909Orientation.signs 16 0x3120219661956194645361526532639161946593649363926390609292539051) = box18909_8_gram83_run0 :=
  box18909_8_gram83_run0_eq

def box18909_8_gram83 : Tree 12 := .close 16 0x3120219661956194645361526532639161946593649363926390609292539051
private theorem box18909_8_gram83_checked : box18909_8_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram81_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram83_run (by decide +kernel)

def box18909_8_gram81 : Tree 12 := .split 2 0x53914391 5 9 (44794367495975) box18909_8_gram82 box18909_8_gram83
private theorem box18909_8_gram81_checked : box18909_8_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram79_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram81_run box18909_8_gram81_left_eq box18909_8_gram81_right_eq box18909_8_gram82_checked box18909_8_gram83_checked

def box18909_8_gram79 : Tree 12 := .split 3 0x435154919051 3 9 (-80182426820811) box18909_8_gram80 box18909_8_gram81
private theorem box18909_8_gram79_checked : box18909_8_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram65_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram79_run box18909_8_gram79_left_eq box18909_8_gram79_right_eq box18909_8_gram80_checked box18909_8_gram81_checked

def box18909_8_gram65 : Tree 12 := .split 0 0x0 1 9 (52557062044436) box18909_8_gram66 box18909_8_gram79
theorem box18909_8_gram65_checked : box18909_8_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram65_run box18909_8_gram65_left_eq box18909_8_gram65_right_eq box18909_8_gram66_checked box18909_8_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
