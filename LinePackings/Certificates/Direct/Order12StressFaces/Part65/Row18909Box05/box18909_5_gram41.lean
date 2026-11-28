module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram40_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_5_gram41_run0 : Option (Grid 12) := box18909_5_gram41_run0Rows.map Grid.ofRows
private theorem box18909_5_gram41_run0_eq : (box18909_5_gram40_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_5_gram41_run0 := by decide +kernel

private theorem box18909_5_gram41_run : box18909_5_gram40_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_5_gram41_run0 :=
  box18909_5_gram41_run0_eq

private def box18909_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram41_run0 0 0 1 9 (50091510373168) false).map Grid.toRows)
private def box18909_5_gram41_left : Option (Grid 12) := box18909_5_gram41_leftRows.map Grid.ofRows
private theorem box18909_5_gram41_left_eq : splitChild? row18909Orientation.signs box18909_5_gram41_run0 0 0 1 9 (50091510373168) false = box18909_5_gram41_left := by decide +kernel

private def box18909_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram41_run0 0 0 1 9 (50091510373168) true).map Grid.toRows)
private def box18909_5_gram41_right : Option (Grid 12) := box18909_5_gram41_rightRows.map Grid.ofRows
private theorem box18909_5_gram41_right_eq : splitChild? row18909Orientation.signs box18909_5_gram41_run0 0 0 1 9 (50091510373168) true = box18909_5_gram41_right := by decide +kernel

private def box18909_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram41_left.bind (run row18909Orientation.signs 2 0x61947491))).map Grid.toRows)
private def box18909_5_gram42_run0 : Option (Grid 12) := box18909_5_gram42_run0Rows.map Grid.ofRows
private theorem box18909_5_gram42_run0_eq : (box18909_5_gram41_left.bind (run row18909Orientation.signs 2 0x61947491)) = box18909_5_gram42_run0 := by decide +kernel

private theorem box18909_5_gram42_run : box18909_5_gram41_left.bind (run row18909Orientation.signs 2 0x61947491) = box18909_5_gram42_run0 :=
  box18909_5_gram42_run0_eq

private def box18909_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram42_run0 0 0 5 9 (25474531467689) false).map Grid.toRows)
private def box18909_5_gram42_left : Option (Grid 12) := box18909_5_gram42_leftRows.map Grid.ofRows
private theorem box18909_5_gram42_left_eq : splitChild? row18909Orientation.signs box18909_5_gram42_run0 0 0 5 9 (25474531467689) false = box18909_5_gram42_left := by decide +kernel

private def box18909_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram42_run0 0 0 5 9 (25474531467689) true).map Grid.toRows)
private def box18909_5_gram42_right : Option (Grid 12) := box18909_5_gram42_rightRows.map Grid.ofRows
private theorem box18909_5_gram42_right_eq : splitChild? row18909Orientation.signs box18909_5_gram42_run0 0 0 5 9 (25474531467689) true = box18909_5_gram42_right := by decide +kernel

private def box18909_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram42_left.bind (run row18909Orientation.signs 2 0x75915491))).map Grid.toRows)
private def box18909_5_gram43_run0 : Option (Grid 12) := box18909_5_gram43_run0Rows.map Grid.ofRows
private theorem box18909_5_gram43_run0_eq : (box18909_5_gram42_left.bind (run row18909Orientation.signs 2 0x75915491)) = box18909_5_gram43_run0 := by decide +kernel

private theorem box18909_5_gram43_run : box18909_5_gram42_left.bind (run row18909Orientation.signs 2 0x75915491) = box18909_5_gram43_run0 :=
  box18909_5_gram43_run0_eq

private def box18909_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram43_run0 0 0 3 9 (-78141298826699) false).map Grid.toRows)
private def box18909_5_gram43_left : Option (Grid 12) := box18909_5_gram43_leftRows.map Grid.ofRows
private theorem box18909_5_gram43_left_eq : splitChild? row18909Orientation.signs box18909_5_gram43_run0 0 0 3 9 (-78141298826699) false = box18909_5_gram43_left := by decide +kernel

private def box18909_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram43_run0 0 0 3 9 (-78141298826699) true).map Grid.toRows)
private def box18909_5_gram43_right : Option (Grid 12) := box18909_5_gram43_rightRows.map Grid.ofRows
private theorem box18909_5_gram43_right_eq : splitChild? row18909Orientation.signs box18909_5_gram43_run0 0 0 3 9 (-78141298826699) true = box18909_5_gram43_right := by decide +kernel

private def box18909_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram43_left.bind (run row18909Orientation.signs 32 0x7296a195729392532153a97121303210a1952153a97121303210a195a97121303210a195985321538591a971a195a971a195a971a1957693985372536052a9718541503163906397a195a975759371938143539143919031))).map Grid.toRows)
private def box18909_5_gram44_run0 : Option (Grid 12) := box18909_5_gram44_run0Rows.map Grid.ofRows
private theorem box18909_5_gram44_run0_eq : (box18909_5_gram43_left.bind (run row18909Orientation.signs 32 0x7296a195729392532153a97121303210a1952153a97121303210a195a97121303210a195985321538591a971a195a971a195a971a1957693985372536052a9718541503163906397a195a975759371938143539143919031)) = box18909_5_gram44_run0 := by decide +kernel

private def box18909_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram44_run0.bind (run row18909Orientation.signs 12 0x7296a195729392532153a97121303210a1952153a9712130))).map Grid.toRows)
private def box18909_5_gram44_run32 : Option (Grid 12) := box18909_5_gram44_run32Rows.map Grid.ofRows
private theorem box18909_5_gram44_run32_eq : (box18909_5_gram44_run0.bind (run row18909Orientation.signs 12 0x7296a195729392532153a97121303210a1952153a9712130)) = box18909_5_gram44_run32 := by decide +kernel

private theorem box18909_5_gram44_run : box18909_5_gram43_left.bind (run row18909Orientation.signs 44 0x7296a195729392532153a97121303210a1952153a97121303210a195a97121303210a195985321538591a971a195a971a195a971a1957693985372536052a9718541503163906397a195a975759371938143539143919031) = box18909_5_gram44_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x7296a195729392532153a97121303210a1952153a97121303210a195a97121303210a195985321538591a971a195a971a195a971a1957693985372536052a9718541503163906397a195a975759371938143539143919031 box18909_5_gram44_run0_eq (box18909_5_gram44_run32_eq)

private def box18909_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram44_run32 0 0 1 9 (34537532305427) false).map Grid.toRows)
private def box18909_5_gram44_left : Option (Grid 12) := box18909_5_gram44_leftRows.map Grid.ofRows
private theorem box18909_5_gram44_left_eq : splitChild? row18909Orientation.signs box18909_5_gram44_run32 0 0 1 9 (34537532305427) false = box18909_5_gram44_left := by decide +kernel

private def box18909_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram44_run32 0 0 1 9 (34537532305427) true).map Grid.toRows)
private def box18909_5_gram44_right : Option (Grid 12) := box18909_5_gram44_rightRows.map Grid.ofRows
private theorem box18909_5_gram44_right_eq : splitChild? row18909Orientation.signs box18909_5_gram44_run32 0 0 1 9 (34537532305427) true = box18909_5_gram44_right := by decide +kernel

private def box18909_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram44_left.bind (run row18909Orientation.signs 32 0x863282312130321086baa8b682b6b2962196b9a5a69586956395b2658594926398539253b56261526532a891a69165916391a9718541984021303210b2962196a195619471939263985381436372617276918591549153914391a97190519031213061203210))).map Grid.toRows)
private def box18909_5_gram45_run0 : Option (Grid 12) := box18909_5_gram45_run0Rows.map Grid.ofRows
private theorem box18909_5_gram45_run0_eq : (box18909_5_gram44_left.bind (run row18909Orientation.signs 32 0x863282312130321086baa8b682b6b2962196b9a5a69586956395b2658594926398539253b56261526532a891a69165916391a9718541984021303210b2962196a195619471939263985381436372617276918591549153914391a97190519031213061203210)) = box18909_5_gram45_run0 := by decide +kernel

private def box18909_5_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram45_run0.bind (run row18909Orientation.signs 19 0x863282312130321086baa8b682b6b2962196b9a5a69586956395b2658594926398539253b562))).map Grid.toRows)
private def box18909_5_gram45_run32 : Option (Grid 12) := box18909_5_gram45_run32Rows.map Grid.ofRows
private theorem box18909_5_gram45_run32_eq : (box18909_5_gram45_run0.bind (run row18909Orientation.signs 19 0x863282312130321086baa8b682b6b2962196b9a5a69586956395b2658594926398539253b562)) = box18909_5_gram45_run32 := by decide +kernel

private theorem box18909_5_gram45_run : box18909_5_gram44_left.bind (run row18909Orientation.signs 51 0x863282312130321086baa8b682b6b2962196b9a5a69586956395b2658594926398539253b56261526532a891a69165916391a9718541984021303210b2962196a195619471939263985381436372617276918591549153914391a97190519031213061203210) = box18909_5_gram45_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x863282312130321086baa8b682b6b2962196b9a5a69586956395b2658594926398539253b56261526532a891a69165916391a9718541984021303210b2962196a195619471939263985381436372617276918591549153914391a97190519031213061203210 box18909_5_gram45_run0_eq (box18909_5_gram45_run32_eq)

def box18909_5_gram45 : Tree 12 := .close 51 0x863282312130321086baa8b682b6b2962196b9a5a69586956395b2658594926398539253b56261526532a891a69165916391a9718541984021303210b2962196a195619471939263985381436372617276918591549153914391a97190519031213061203210
private theorem box18909_5_gram45_checked : box18909_5_gram45.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram44_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram45_run (by decide +kernel)

private def box18909_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram44_right.bind (run row18909Orientation.signs 20 0x31202196619464939263639263726172769161203210729643957193925321536092549153919031))).map Grid.toRows)
private def box18909_5_gram46_run0 : Option (Grid 12) := box18909_5_gram46_run0Rows.map Grid.ofRows
private theorem box18909_5_gram46_run0_eq : (box18909_5_gram44_right.bind (run row18909Orientation.signs 20 0x31202196619464939263639263726172769161203210729643957193925321536092549153919031)) = box18909_5_gram46_run0 := by decide +kernel

private theorem box18909_5_gram46_run : box18909_5_gram44_right.bind (run row18909Orientation.signs 20 0x31202196619464939263639263726172769161203210729643957193925321536092549153919031) = box18909_5_gram46_run0 :=
  box18909_5_gram46_run0_eq

def box18909_5_gram46 : Tree 12 := .close 20 0x31202196619464939263639263726172769161203210729643957193925321536092549153919031
private theorem box18909_5_gram46_checked : box18909_5_gram46.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram44_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram46_run (by decide +kernel)

def box18909_5_gram44 : Tree 12 := .split 44 0x7296a195729392532153a97121303210a1952153a97121303210a195a97121303210a195985321538591a971a195a971a195a971a1957693985372536052a9718541503163906397a195a975759371938143539143919031 1 9 (34537532305427) box18909_5_gram45 box18909_5_gram46
private theorem box18909_5_gram44_checked : box18909_5_gram44.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram43_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram44_run box18909_5_gram44_left_eq box18909_5_gram44_right_eq box18909_5_gram45_checked box18909_5_gram46_checked

private def box18909_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram43_right.bind (run row18909Orientation.signs 6 0x21303210b296925321535391))).map Grid.toRows)
private def box18909_5_gram47_run0 : Option (Grid 12) := box18909_5_gram47_run0Rows.map Grid.ofRows
private theorem box18909_5_gram47_run0_eq : (box18909_5_gram43_right.bind (run row18909Orientation.signs 6 0x21303210b296925321535391)) = box18909_5_gram47_run0 := by decide +kernel

private theorem box18909_5_gram47_run : box18909_5_gram43_right.bind (run row18909Orientation.signs 6 0x21303210b296925321535391) = box18909_5_gram47_run0 :=
  box18909_5_gram47_run0_eq

private def box18909_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram47_run0 0 0 1 9 (34537532305427) false).map Grid.toRows)
private def box18909_5_gram47_left : Option (Grid 12) := box18909_5_gram47_leftRows.map Grid.ofRows
private theorem box18909_5_gram47_left_eq : splitChild? row18909Orientation.signs box18909_5_gram47_run0 0 0 1 9 (34537532305427) false = box18909_5_gram47_left := by decide +kernel

private def box18909_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram47_run0 0 0 1 9 (34537532305427) true).map Grid.toRows)
private def box18909_5_gram47_right : Option (Grid 12) := box18909_5_gram47_rightRows.map Grid.ofRows
private theorem box18909_5_gram47_right_eq : splitChild? row18909Orientation.signs box18909_5_gram47_run0 0 0 1 9 (34537532305427) true = box18909_5_gram47_right := by decide +kernel

private def box18909_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram47_left.bind (run row18909Orientation.signs 32 0x6183617281328231865085402130321082b65496b29672962196b9a5b265819472938673b56398539253b562653261326032769165916491854121303210b2962196b9a5639561958194879398539253b56261526532a97185419840213032108194659398532153639290514051854150315021639021303210619471932153814354915391439172919031))).map Grid.toRows)
private def box18909_5_gram48_run0 : Option (Grid 12) := box18909_5_gram48_run0Rows.map Grid.ofRows
private theorem box18909_5_gram48_run0_eq : (box18909_5_gram47_left.bind (run row18909Orientation.signs 32 0x6183617281328231865085402130321082b65496b29672962196b9a5b265819472938673b56398539253b562653261326032769165916491854121303210b2962196b9a5639561958194879398539253b56261526532a97185419840213032108194659398532153639290514051854150315021639021303210619471932153814354915391439172919031)) = box18909_5_gram48_run0 := by decide +kernel

private def box18909_5_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram48_run0.bind (run row18909Orientation.signs 32 0x6183617281328231865085402130321082b65496b29672962196b9a5b265819472938673b56398539253b562653261326032769165916491854121303210b2962196b9a56395619581948793))).map Grid.toRows)
private def box18909_5_gram48_run32 : Option (Grid 12) := box18909_5_gram48_run32Rows.map Grid.ofRows
private theorem box18909_5_gram48_run32_eq : (box18909_5_gram48_run0.bind (run row18909Orientation.signs 32 0x6183617281328231865085402130321082b65496b29672962196b9a5b265819472938673b56398539253b562653261326032769165916491854121303210b2962196b9a56395619581948793)) = box18909_5_gram48_run32 := by decide +kernel

private def box18909_5_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram48_run32.bind (run row18909Orientation.signs 6 0x618361728132823186508540))).map Grid.toRows)
private def box18909_5_gram48_run64 : Option (Grid 12) := box18909_5_gram48_run64Rows.map Grid.ofRows
private theorem box18909_5_gram48_run64_eq : (box18909_5_gram48_run32.bind (run row18909Orientation.signs 6 0x618361728132823186508540)) = box18909_5_gram48_run64 := by decide +kernel

private theorem box18909_5_gram48_run : box18909_5_gram47_left.bind (run row18909Orientation.signs 70 0x6183617281328231865085402130321082b65496b29672962196b9a5b265819472938673b56398539253b562653261326032769165916491854121303210b2962196b9a5639561958194879398539253b56261526532a97185419840213032108194659398532153639290514051854150315021639021303210619471932153814354915391439172919031) = box18909_5_gram48_run64 :=
  run_from_eq row18909Orientation.signs 32 38 0x6183617281328231865085402130321082b65496b29672962196b9a5b265819472938673b56398539253b562653261326032769165916491854121303210b2962196b9a5639561958194879398539253b56261526532a97185419840213032108194659398532153639290514051854150315021639021303210619471932153814354915391439172919031 box18909_5_gram48_run0_eq (run_from_eq row18909Orientation.signs 32 6 0x6183617281328231865085402130321082b65496b29672962196b9a5b265819472938673b56398539253b562653261326032769165916491854121303210b2962196b9a56395619581948793 box18909_5_gram48_run32_eq (box18909_5_gram48_run64_eq))

def box18909_5_gram48 : Tree 12 := .close 70 0x6183617281328231865085402130321082b65496b29672962196b9a5b265819472938673b56398539253b562653261326032769165916491854121303210b2962196b9a5639561958194879398539253b56261526532a97185419840213032108194659398532153639290514051854150315021639021303210619471932153814354915391439172919031
private theorem box18909_5_gram48_checked : box18909_5_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram47_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram48_run (by decide +kernel)

private def box18909_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram47_right.bind (run row18909Orientation.signs 22 0x2196619464936193926363526591639132102196619465936493619363924391639043959253549153919031))).map Grid.toRows)
private def box18909_5_gram49_run0 : Option (Grid 12) := box18909_5_gram49_run0Rows.map Grid.ofRows
private theorem box18909_5_gram49_run0_eq : (box18909_5_gram47_right.bind (run row18909Orientation.signs 22 0x2196619464936193926363526591639132102196619465936493619363924391639043959253549153919031)) = box18909_5_gram49_run0 := by decide +kernel

private theorem box18909_5_gram49_run : box18909_5_gram47_right.bind (run row18909Orientation.signs 22 0x2196619464936193926363526591639132102196619465936493619363924391639043959253549153919031) = box18909_5_gram49_run0 :=
  box18909_5_gram49_run0_eq

def box18909_5_gram49 : Tree 12 := .close 22 0x2196619464936193926363526591639132102196619465936493619363924391639043959253549153919031
private theorem box18909_5_gram49_checked : box18909_5_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram47_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram49_run (by decide +kernel)

def box18909_5_gram47 : Tree 12 := .split 6 0x21303210b296925321535391 1 9 (34537532305427) box18909_5_gram48 box18909_5_gram49
private theorem box18909_5_gram47_checked : box18909_5_gram47.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram43_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram47_run box18909_5_gram47_left_eq box18909_5_gram47_right_eq box18909_5_gram48_checked box18909_5_gram49_checked

def box18909_5_gram43 : Tree 12 := .split 2 0x75915491 3 9 (-78141298826699) box18909_5_gram44 box18909_5_gram47
private theorem box18909_5_gram43_checked : box18909_5_gram43.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram43_run box18909_5_gram43_left_eq box18909_5_gram43_right_eq box18909_5_gram44_checked box18909_5_gram47_checked

private def box18909_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram42_right.bind (run row18909Orientation.signs 3 0xa17575915491))).map Grid.toRows)
private def box18909_5_gram50_run0 : Option (Grid 12) := box18909_5_gram50_run0Rows.map Grid.ofRows
private theorem box18909_5_gram50_run0_eq : (box18909_5_gram42_right.bind (run row18909Orientation.signs 3 0xa17575915491)) = box18909_5_gram50_run0 := by decide +kernel

private theorem box18909_5_gram50_run : box18909_5_gram42_right.bind (run row18909Orientation.signs 3 0xa17575915491) = box18909_5_gram50_run0 :=
  box18909_5_gram50_run0_eq

private def box18909_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram50_run0 0 0 3 9 (-78141298826699) false).map Grid.toRows)
private def box18909_5_gram50_left : Option (Grid 12) := box18909_5_gram50_leftRows.map Grid.ofRows
private theorem box18909_5_gram50_left_eq : splitChild? row18909Orientation.signs box18909_5_gram50_run0 0 0 3 9 (-78141298826699) false = box18909_5_gram50_left := by decide +kernel

private def box18909_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram50_run0 0 0 3 9 (-78141298826699) true).map Grid.toRows)
private def box18909_5_gram50_right : Option (Grid 12) := box18909_5_gram50_rightRows.map Grid.ofRows
private theorem box18909_5_gram50_right_eq : splitChild? row18909Orientation.signs box18909_5_gram50_run0 0 0 3 9 (-78141298826699) true = box18909_5_gram50_right := by decide +kernel

private def box18909_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram50_left.bind (run row18909Orientation.signs 10 0xa195a971a195a97163906397a1957193a9719031))).map Grid.toRows)
private def box18909_5_gram51_run0 : Option (Grid 12) := box18909_5_gram51_run0Rows.map Grid.ofRows
private theorem box18909_5_gram51_run0_eq : (box18909_5_gram50_left.bind (run row18909Orientation.signs 10 0xa195a971a195a97163906397a1957193a9719031)) = box18909_5_gram51_run0 := by decide +kernel

private theorem box18909_5_gram51_run : box18909_5_gram50_left.bind (run row18909Orientation.signs 10 0xa195a971a195a97163906397a1957193a9719031) = box18909_5_gram51_run0 :=
  box18909_5_gram51_run0_eq

private def box18909_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram51_run0 0 0 1 9 (34537532305427) false).map Grid.toRows)
private def box18909_5_gram51_left : Option (Grid 12) := box18909_5_gram51_leftRows.map Grid.ofRows
private theorem box18909_5_gram51_left_eq : splitChild? row18909Orientation.signs box18909_5_gram51_run0 0 0 1 9 (34537532305427) false = box18909_5_gram51_left := by decide +kernel

private def box18909_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram51_run0 0 0 1 9 (34537532305427) true).map Grid.toRows)
private def box18909_5_gram51_right : Option (Grid 12) := box18909_5_gram51_rightRows.map Grid.ofRows
private theorem box18909_5_gram51_right_eq : splitChild? row18909Orientation.signs box18909_5_gram51_run0 0 0 1 9 (34537532305427) true = box18909_5_gram51_right := by decide +kernel

private def box18909_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram51_left.bind (run row18909Orientation.signs 32 0x986298a1a97192518631923182312130321086ba81a9a8b682b6b2966395a195b265985386536532a891a691a971854192312130321021966395a19561958594619471939253814361526532549153914391a9719831))).map Grid.toRows)
private def box18909_5_gram52_run0 : Option (Grid 12) := box18909_5_gram52_run0Rows.map Grid.ofRows
private theorem box18909_5_gram52_run0_eq : (box18909_5_gram51_left.bind (run row18909Orientation.signs 32 0x986298a1a97192518631923182312130321086ba81a9a8b682b6b2966395a195b265985386536532a891a691a971854192312130321021966395a19561958594619471939253814361526532549153914391a9719831)) = box18909_5_gram52_run0 := by decide +kernel

private def box18909_5_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram52_run0.bind (run row18909Orientation.signs 11 0x986298a1a97192518631923182312130321086ba81a9))).map Grid.toRows)
private def box18909_5_gram52_run32 : Option (Grid 12) := box18909_5_gram52_run32Rows.map Grid.ofRows
private theorem box18909_5_gram52_run32_eq : (box18909_5_gram52_run0.bind (run row18909Orientation.signs 11 0x986298a1a97192518631923182312130321086ba81a9)) = box18909_5_gram52_run32 := by decide +kernel

private theorem box18909_5_gram52_run : box18909_5_gram51_left.bind (run row18909Orientation.signs 43 0x986298a1a97192518631923182312130321086ba81a9a8b682b6b2966395a195b265985386536532a891a691a971854192312130321021966395a19561958594619471939253814361526532549153914391a9719831) = box18909_5_gram52_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x986298a1a97192518631923182312130321086ba81a9a8b682b6b2966395a195b265985386536532a891a691a971854192312130321021966395a19561958594619471939253814361526532549153914391a9719831 box18909_5_gram52_run0_eq (box18909_5_gram52_run32_eq)

def box18909_5_gram52 : Tree 12 := .close 43 0x986298a1a97192518631923182312130321086ba81a9a8b682b6b2966395a195b265985386536532a891a691a971854192312130321021966395a19561958594619471939253814361526532549153914391a9719831
private theorem box18909_5_gram52_checked : box18909_5_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram52_run (by decide +kernel)

private def box18909_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram51_right.bind (run row18909Orientation.signs 13 0x2196619561946453925361526532659363905491539143919051))).map Grid.toRows)
private def box18909_5_gram53_run0 : Option (Grid 12) := box18909_5_gram53_run0Rows.map Grid.ofRows
private theorem box18909_5_gram53_run0_eq : (box18909_5_gram51_right.bind (run row18909Orientation.signs 13 0x2196619561946453925361526532659363905491539143919051)) = box18909_5_gram53_run0 := by decide +kernel

private theorem box18909_5_gram53_run : box18909_5_gram51_right.bind (run row18909Orientation.signs 13 0x2196619561946453925361526532659363905491539143919051) = box18909_5_gram53_run0 :=
  box18909_5_gram53_run0_eq

def box18909_5_gram53 : Tree 12 := .close 13 0x2196619561946453925361526532659363905491539143919051
private theorem box18909_5_gram53_checked : box18909_5_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram53_run (by decide +kernel)

def box18909_5_gram51 : Tree 12 := .split 10 0xa195a971a195a97163906397a1957193a9719031 1 9 (34537532305427) box18909_5_gram52 box18909_5_gram53
private theorem box18909_5_gram51_checked : box18909_5_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram51_run box18909_5_gram51_left_eq box18909_5_gram51_right_eq box18909_5_gram52_checked box18909_5_gram53_checked

private def box18909_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram50_right.bind (run row18909Orientation.signs 32 0x81434321213032104296219692536472769192314231213032107296429621967293925364726172769192312130321042962196729392536472423121303210729642962196729392536472617276919231423121303210729642962196729392536472617276919231423121303210729642962196729392536172769192312130321021966493729392532130321021966395619592536152653221303210769365936390438021537291905140515031502121303210925321535391))).map Grid.toRows)
private def box18909_5_gram54_run0 : Option (Grid 12) := box18909_5_gram54_run0Rows.map Grid.ofRows
private theorem box18909_5_gram54_run0_eq : (box18909_5_gram50_right.bind (run row18909Orientation.signs 32 0x81434321213032104296219692536472769192314231213032107296429621967293925364726172769192312130321042962196729392536472423121303210729642962196729392536472617276919231423121303210729642962196729392536472617276919231423121303210729642962196729392536172769192312130321021966493729392532130321021966395619592536152653221303210769365936390438021537291905140515031502121303210925321535391)) = box18909_5_gram54_run0 := by decide +kernel

private def box18909_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram54_run0.bind (run row18909Orientation.signs 32 0x814343212130321042962196925364727691923142312130321072964296219672939253647261727691923121303210429621967293925364724231213032107296429621967293925364726172769192314231213032107296429621967293925364726172769192314231213032107296429621967293925361727691))).map Grid.toRows)
private def box18909_5_gram54_run32 : Option (Grid 12) := box18909_5_gram54_run32Rows.map Grid.ofRows
private theorem box18909_5_gram54_run32_eq : (box18909_5_gram54_run0.bind (run row18909Orientation.signs 32 0x814343212130321042962196925364727691923142312130321072964296219672939253647261727691923121303210429621967293925364724231213032107296429621967293925364726172769192314231213032107296429621967293925364726172769192314231213032107296429621967293925361727691)) = box18909_5_gram54_run32 := by decide +kernel

private def box18909_5_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram54_run32.bind (run row18909Orientation.signs 31 0x8143432121303210429621969253647276919231423121303210729642962196729392536472617276919231213032104296219672939253647242312130))).map Grid.toRows)
private def box18909_5_gram54_run64 : Option (Grid 12) := box18909_5_gram54_run64Rows.map Grid.ofRows
private theorem box18909_5_gram54_run64_eq : (box18909_5_gram54_run32.bind (run row18909Orientation.signs 31 0x8143432121303210429621969253647276919231423121303210729642962196729392536472617276919231213032104296219672939253647242312130)) = box18909_5_gram54_run64 := by decide +kernel

private theorem box18909_5_gram54_run : box18909_5_gram50_right.bind (run row18909Orientation.signs 95 0x81434321213032104296219692536472769192314231213032107296429621967293925364726172769192312130321042962196729392536472423121303210729642962196729392536472617276919231423121303210729642962196729392536472617276919231423121303210729642962196729392536172769192312130321021966493729392532130321021966395619592536152653221303210769365936390438021537291905140515031502121303210925321535391) = box18909_5_gram54_run64 :=
  run_from_eq row18909Orientation.signs 32 63 0x81434321213032104296219692536472769192314231213032107296429621967293925364726172769192312130321042962196729392536472423121303210729642962196729392536472617276919231423121303210729642962196729392536472617276919231423121303210729642962196729392536172769192312130321021966493729392532130321021966395619592536152653221303210769365936390438021537291905140515031502121303210925321535391 box18909_5_gram54_run0_eq (run_from_eq row18909Orientation.signs 32 31 0x814343212130321042962196925364727691923142312130321072964296219672939253647261727691923121303210429621967293925364724231213032107296429621967293925364726172769192314231213032107296429621967293925364726172769192314231213032107296429621967293925361727691 box18909_5_gram54_run32_eq (box18909_5_gram54_run64_eq))

private def box18909_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram54_run64 0 0 1 9 (34537532305427) false).map Grid.toRows)
private def box18909_5_gram54_left : Option (Grid 12) := box18909_5_gram54_leftRows.map Grid.ofRows
private theorem box18909_5_gram54_left_eq : splitChild? row18909Orientation.signs box18909_5_gram54_run64 0 0 1 9 (34537532305427) false = box18909_5_gram54_left := by decide +kernel

private def box18909_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram54_run64 0 0 1 9 (34537532305427) true).map Grid.toRows)
private def box18909_5_gram54_right : Option (Grid 12) := box18909_5_gram54_rightRows.map Grid.ofRows
private theorem box18909_5_gram54_right_eq : splitChild? row18909Orientation.signs box18909_5_gram54_run64 0 0 1 9 (34537532305427) true = box18909_5_gram54_right := by decide +kernel

private def box18909_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram54_left.bind (run row18909Orientation.signs 32 0x9853854343729862953274917291925142518631923182315421532143212130321082b6b296729642962196b9766495869461949853639261726532769164915491539172919251854198319231))).map Grid.toRows)
private def box18909_5_gram55_run0 : Option (Grid 12) := box18909_5_gram55_run0Rows.map Grid.ofRows
private theorem box18909_5_gram55_run0_eq : (box18909_5_gram54_left.bind (run row18909Orientation.signs 32 0x9853854343729862953274917291925142518631923182315421532143212130321082b6b296729642962196b9766495869461949853639261726532769164915491539172919251854198319231)) = box18909_5_gram55_run0 := by decide +kernel

private def box18909_5_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram55_run0.bind (run row18909Orientation.signs 7 0x9853854343729862953274917291))).map Grid.toRows)
private def box18909_5_gram55_run32 : Option (Grid 12) := box18909_5_gram55_run32Rows.map Grid.ofRows
private theorem box18909_5_gram55_run32_eq : (box18909_5_gram55_run0.bind (run row18909Orientation.signs 7 0x9853854343729862953274917291)) = box18909_5_gram55_run32 := by decide +kernel

private theorem box18909_5_gram55_run : box18909_5_gram54_left.bind (run row18909Orientation.signs 39 0x9853854343729862953274917291925142518631923182315421532143212130321082b6b296729642962196b9766495869461949853639261726532769164915491539172919251854198319231) = box18909_5_gram55_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x9853854343729862953274917291925142518631923182315421532143212130321082b6b296729642962196b9766495869461949853639261726532769164915491539172919251854198319231 box18909_5_gram55_run0_eq (box18909_5_gram55_run32_eq)

def box18909_5_gram55 : Tree 12 := .close 39 0x9853854343729862953274917291925142518631923182315421532143212130321082b6b296729642962196b9766495869461949853639261726532769164915491539172919251854198319231
private theorem box18909_5_gram55_checked : box18909_5_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram55_run (by decide +kernel)

private def box18909_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram54_right.bind (run row18909Orientation.signs 2 0x21966194))).map Grid.toRows)
private def box18909_5_gram56_run0 : Option (Grid 12) := box18909_5_gram56_run0Rows.map Grid.ofRows
private theorem box18909_5_gram56_run0_eq : (box18909_5_gram54_right.bind (run row18909Orientation.signs 2 0x21966194)) = box18909_5_gram56_run0 := by decide +kernel

private theorem box18909_5_gram56_run : box18909_5_gram54_right.bind (run row18909Orientation.signs 2 0x21966194) = box18909_5_gram56_run0 :=
  box18909_5_gram56_run0_eq

def box18909_5_gram56 : Tree 12 := .close 2 0x21966194
private theorem box18909_5_gram56_checked : box18909_5_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram56_run (by decide +kernel)

def box18909_5_gram54 : Tree 12 := .split 95 0x81434321213032104296219692536472769192314231213032107296429621967293925364726172769192312130321042962196729392536472423121303210729642962196729392536472617276919231423121303210729642962196729392536472617276919231423121303210729642962196729392536172769192312130321021966493729392532130321021966395619592536152653221303210769365936390438021537291905140515031502121303210925321535391 1 9 (34537532305427) box18909_5_gram55 box18909_5_gram56
private theorem box18909_5_gram54_checked : box18909_5_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram54_run box18909_5_gram54_left_eq box18909_5_gram54_right_eq box18909_5_gram55_checked box18909_5_gram56_checked

def box18909_5_gram50 : Tree 12 := .split 3 0xa17575915491 3 9 (-78141298826699) box18909_5_gram51 box18909_5_gram54
private theorem box18909_5_gram50_checked : box18909_5_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram42_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram50_run box18909_5_gram50_left_eq box18909_5_gram50_right_eq box18909_5_gram51_checked box18909_5_gram54_checked

def box18909_5_gram42 : Tree 12 := .split 2 0x61947491 5 9 (25474531467689) box18909_5_gram43 box18909_5_gram50
private theorem box18909_5_gram42_checked : box18909_5_gram42.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram42_run box18909_5_gram42_left_eq box18909_5_gram42_right_eq box18909_5_gram43_checked box18909_5_gram50_checked

private def box18909_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram41_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_5_gram57_run0 : Option (Grid 12) := box18909_5_gram57_run0Rows.map Grid.ofRows
private theorem box18909_5_gram57_run0_eq : (box18909_5_gram41_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_5_gram57_run0 := by decide +kernel

private theorem box18909_5_gram57_run : box18909_5_gram41_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_5_gram57_run0 :=
  box18909_5_gram57_run0_eq

private def box18909_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram57_run0 0 0 5 9 (25474531467689) false).map Grid.toRows)
private def box18909_5_gram57_left : Option (Grid 12) := box18909_5_gram57_leftRows.map Grid.ofRows
private theorem box18909_5_gram57_left_eq : splitChild? row18909Orientation.signs box18909_5_gram57_run0 0 0 5 9 (25474531467689) false = box18909_5_gram57_left := by decide +kernel

private def box18909_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram57_run0 0 0 5 9 (25474531467689) true).map Grid.toRows)
private def box18909_5_gram57_right : Option (Grid 12) := box18909_5_gram57_rightRows.map Grid.ofRows
private theorem box18909_5_gram57_right_eq : splitChild? row18909Orientation.signs box18909_5_gram57_run0 0 0 5 9 (25474531467689) true = box18909_5_gram57_right := by decide +kernel

private def box18909_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram57_left.bind (run row18909Orientation.signs 10 0x6092925321534351905150313210215354915391))).map Grid.toRows)
private def box18909_5_gram58_run0 : Option (Grid 12) := box18909_5_gram58_run0Rows.map Grid.ofRows
private theorem box18909_5_gram58_run0_eq : (box18909_5_gram57_left.bind (run row18909Orientation.signs 10 0x6092925321534351905150313210215354915391)) = box18909_5_gram58_run0 := by decide +kernel

private theorem box18909_5_gram58_run : box18909_5_gram57_left.bind (run row18909Orientation.signs 10 0x6092925321534351905150313210215354915391) = box18909_5_gram58_run0 :=
  box18909_5_gram58_run0_eq

private def box18909_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram58_run0 0 0 3 9 (-78141298826699) false).map Grid.toRows)
private def box18909_5_gram58_left : Option (Grid 12) := box18909_5_gram58_leftRows.map Grid.ofRows
private theorem box18909_5_gram58_left_eq : splitChild? row18909Orientation.signs box18909_5_gram58_run0 0 0 3 9 (-78141298826699) false = box18909_5_gram58_left := by decide +kernel

private def box18909_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram58_run0 0 0 3 9 (-78141298826699) true).map Grid.toRows)
private def box18909_5_gram58_right : Option (Grid 12) := box18909_5_gram58_rightRows.map Grid.ofRows
private theorem box18909_5_gram58_right_eq : splitChild? row18909Orientation.signs box18909_5_gram58_run0 0 0 3 9 (-78141298826699) true = box18909_5_gram58_right := by decide +kernel

private def box18909_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram58_left.bind (run row18909Orientation.signs 12 0x653263916594619464936392543163909253539143919031))).map Grid.toRows)
private def box18909_5_gram59_run0 : Option (Grid 12) := box18909_5_gram59_run0Rows.map Grid.ofRows
private theorem box18909_5_gram59_run0_eq : (box18909_5_gram58_left.bind (run row18909Orientation.signs 12 0x653263916594619464936392543163909253539143919031)) = box18909_5_gram59_run0 := by decide +kernel

private theorem box18909_5_gram59_run : box18909_5_gram58_left.bind (run row18909Orientation.signs 12 0x653263916594619464936392543163909253539143919031) = box18909_5_gram59_run0 :=
  box18909_5_gram59_run0_eq

def box18909_5_gram59 : Tree 12 := .close 12 0x653263916594619464936392543163909253539143919031
private theorem box18909_5_gram59_checked : box18909_5_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram58_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram59_run (by decide +kernel)

private def box18909_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram58_right.bind (run row18909Orientation.signs 17 0x10636352615260526532659163913210619465936493619363924391639021303210))).map Grid.toRows)
private def box18909_5_gram60_run0 : Option (Grid 12) := box18909_5_gram60_run0Rows.map Grid.ofRows
private theorem box18909_5_gram60_run0_eq : (box18909_5_gram58_right.bind (run row18909Orientation.signs 17 0x10636352615260526532659163913210619465936493619363924391639021303210)) = box18909_5_gram60_run0 := by decide +kernel

private theorem box18909_5_gram60_run : box18909_5_gram58_right.bind (run row18909Orientation.signs 17 0x10636352615260526532659163913210619465936493619363924391639021303210) = box18909_5_gram60_run0 :=
  box18909_5_gram60_run0_eq

def box18909_5_gram60 : Tree 12 := .close 17 0x10636352615260526532659163913210619465936493619363924391639021303210
private theorem box18909_5_gram60_checked : box18909_5_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram58_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram60_run (by decide +kernel)

def box18909_5_gram58 : Tree 12 := .split 10 0x6092925321534351905150313210215354915391 3 9 (-78141298826699) box18909_5_gram59 box18909_5_gram60
private theorem box18909_5_gram58_checked : box18909_5_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram57_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram58_run box18909_5_gram58_left_eq box18909_5_gram58_right_eq box18909_5_gram59_checked box18909_5_gram60_checked

private def box18909_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram57_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_5_gram61_run0 : Option (Grid 12) := box18909_5_gram61_run0Rows.map Grid.ofRows
private theorem box18909_5_gram61_run0_eq : (box18909_5_gram57_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_5_gram61_run0 := by decide +kernel

private theorem box18909_5_gram61_run : box18909_5_gram57_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_5_gram61_run0 :=
  box18909_5_gram61_run0_eq

private def box18909_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram61_run0 0 0 3 9 (-78141298826699) false).map Grid.toRows)
private def box18909_5_gram61_left : Option (Grid 12) := box18909_5_gram61_leftRows.map Grid.ofRows
private theorem box18909_5_gram61_left_eq : splitChild? row18909Orientation.signs box18909_5_gram61_run0 0 0 3 9 (-78141298826699) false = box18909_5_gram61_left := by decide +kernel

private def box18909_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram61_run0 0 0 3 9 (-78141298826699) true).map Grid.toRows)
private def box18909_5_gram61_right : Option (Grid 12) := box18909_5_gram61_rightRows.map Grid.ofRows
private theorem box18909_5_gram61_right_eq : splitChild? row18909Orientation.signs box18909_5_gram61_run0 0 0 3 9 (-78141298826699) true = box18909_5_gram61_right := by decide +kernel

private def box18909_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram61_left.bind (run row18909Orientation.signs 13 0x3120219661956194645392536152653263976593539143916390))).map Grid.toRows)
private def box18909_5_gram62_run0 : Option (Grid 12) := box18909_5_gram62_run0Rows.map Grid.ofRows
private theorem box18909_5_gram62_run0_eq : (box18909_5_gram61_left.bind (run row18909Orientation.signs 13 0x3120219661956194645392536152653263976593539143916390)) = box18909_5_gram62_run0 := by decide +kernel

private theorem box18909_5_gram62_run : box18909_5_gram61_left.bind (run row18909Orientation.signs 13 0x3120219661956194645392536152653263976593539143916390) = box18909_5_gram62_run0 :=
  box18909_5_gram62_run0_eq

def box18909_5_gram62 : Tree 12 := .close 13 0x3120219661956194645392536152653263976593539143916390
private theorem box18909_5_gram62_checked : box18909_5_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram61_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram62_run (by decide +kernel)

private def box18909_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram61_right.bind (run row18909Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18909_5_gram63_run0 : Option (Grid 12) := box18909_5_gram63_run0Rows.map Grid.ofRows
private theorem box18909_5_gram63_run0_eq : (box18909_5_gram61_right.bind (run row18909Orientation.signs 1 0x6390)) = box18909_5_gram63_run0 := by decide +kernel

private theorem box18909_5_gram63_run : box18909_5_gram61_right.bind (run row18909Orientation.signs 1 0x6390) = box18909_5_gram63_run0 :=
  box18909_5_gram63_run0_eq

private def box18909_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram63_run0 0 0 1 9 (65645488440909) false).map Grid.toRows)
private def box18909_5_gram63_left : Option (Grid 12) := box18909_5_gram63_leftRows.map Grid.ofRows
private theorem box18909_5_gram63_left_eq : splitChild? row18909Orientation.signs box18909_5_gram63_run0 0 0 1 9 (65645488440909) false = box18909_5_gram63_left := by decide +kernel

private def box18909_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram63_run0 0 0 1 9 (65645488440909) true).map Grid.toRows)
private def box18909_5_gram63_right : Option (Grid 12) := box18909_5_gram63_rightRows.map Grid.ofRows
private theorem box18909_5_gram63_right_eq : splitChild? row18909Orientation.signs box18909_5_gram63_run0 0 0 1 9 (65645488440909) true = box18909_5_gram63_right := by decide +kernel

private def box18909_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram63_left.bind (run row18909Orientation.signs 17 0x91626152653265916391213032102196619464936193639263909253539143919051))).map Grid.toRows)
private def box18909_5_gram64_run0 : Option (Grid 12) := box18909_5_gram64_run0Rows.map Grid.ofRows
private theorem box18909_5_gram64_run0_eq : (box18909_5_gram63_left.bind (run row18909Orientation.signs 17 0x91626152653265916391213032102196619464936193639263909253539143919051)) = box18909_5_gram64_run0 := by decide +kernel

private theorem box18909_5_gram64_run : box18909_5_gram63_left.bind (run row18909Orientation.signs 17 0x91626152653265916391213032102196619464936193639263909253539143919051) = box18909_5_gram64_run0 :=
  box18909_5_gram64_run0_eq

def box18909_5_gram64 : Tree 12 := .close 17 0x91626152653265916391213032102196619464936193639263909253539143919051
private theorem box18909_5_gram64_checked : box18909_5_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram63_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram64_run (by decide +kernel)

private def box18909_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram63_right.bind (run row18909Orientation.signs 12 0x916565946194645361526532639161946593649353914391))).map Grid.toRows)
private def box18909_5_gram65_run0 : Option (Grid 12) := box18909_5_gram65_run0Rows.map Grid.ofRows
private theorem box18909_5_gram65_run0_eq : (box18909_5_gram63_right.bind (run row18909Orientation.signs 12 0x916565946194645361526532639161946593649353914391)) = box18909_5_gram65_run0 := by decide +kernel

private theorem box18909_5_gram65_run : box18909_5_gram63_right.bind (run row18909Orientation.signs 12 0x916565946194645361526532639161946593649353914391) = box18909_5_gram65_run0 :=
  box18909_5_gram65_run0_eq

def box18909_5_gram65 : Tree 12 := .close 12 0x916565946194645361526532639161946593649353914391
private theorem box18909_5_gram65_checked : box18909_5_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram65_run (by decide +kernel)

def box18909_5_gram63 : Tree 12 := .split 1 0x6390 1 9 (65645488440909) box18909_5_gram64 box18909_5_gram65
private theorem box18909_5_gram63_checked : box18909_5_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram61_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram63_run box18909_5_gram63_left_eq box18909_5_gram63_right_eq box18909_5_gram64_checked box18909_5_gram65_checked

def box18909_5_gram61 : Tree 12 := .split 3 0x435154919051 3 9 (-78141298826699) box18909_5_gram62 box18909_5_gram63
private theorem box18909_5_gram61_checked : box18909_5_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram57_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram61_run box18909_5_gram61_left_eq box18909_5_gram61_right_eq box18909_5_gram62_checked box18909_5_gram63_checked

def box18909_5_gram57 : Tree 12 := .split 1 0x9031 5 9 (25474531467689) box18909_5_gram58 box18909_5_gram61
private theorem box18909_5_gram57_checked : box18909_5_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram57_run box18909_5_gram57_left_eq box18909_5_gram57_right_eq box18909_5_gram58_checked box18909_5_gram61_checked

def box18909_5_gram41 : Tree 12 := .split 1 0x6397 1 9 (50091510373168) box18909_5_gram42 box18909_5_gram57
theorem box18909_5_gram41_checked : box18909_5_gram41.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram41_run box18909_5_gram41_left_eq box18909_5_gram41_right_eq box18909_5_gram42_checked box18909_5_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
