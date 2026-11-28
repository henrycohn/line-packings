module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_15_gram95_run : box18909_15_gram67_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram67_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram67_right

private def box18909_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram67_right 0 0 1 9 (58270804257926) false).map Grid.toRows)
private def box18909_15_gram95_left : Option (Grid 12) := box18909_15_gram95_leftRows.map Grid.ofRows
private theorem box18909_15_gram95_left_eq : splitChild? row18909Orientation.signs box18909_15_gram67_right 0 0 1 9 (58270804257926) false = box18909_15_gram95_left := by decide +kernel

private def box18909_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram67_right 0 0 1 9 (58270804257926) true).map Grid.toRows)
private def box18909_15_gram95_right : Option (Grid 12) := box18909_15_gram95_rightRows.map Grid.ofRows
private theorem box18909_15_gram95_right_eq : splitChild? row18909Orientation.signs box18909_15_gram67_right 0 0 1 9 (58270804257926) true = box18909_15_gram95_right := by decide +kernel

private def box18909_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram95_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_15_gram96_run0 : Option (Grid 12) := box18909_15_gram96_run0Rows.map Grid.ofRows
private theorem box18909_15_gram96_run0_eq : (box18909_15_gram95_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_15_gram96_run0 := by decide +kernel

private theorem box18909_15_gram96_run : box18909_15_gram95_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_15_gram96_run0 :=
  box18909_15_gram96_run0_eq

private def box18909_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram96_run0 0 0 3 9 (-84258631829563) false).map Grid.toRows)
private def box18909_15_gram96_left : Option (Grid 12) := box18909_15_gram96_leftRows.map Grid.ofRows
private theorem box18909_15_gram96_left_eq : splitChild? row18909Orientation.signs box18909_15_gram96_run0 0 0 3 9 (-84258631829563) false = box18909_15_gram96_left := by decide +kernel

private def box18909_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram96_run0 0 0 3 9 (-84258631829563) true).map Grid.toRows)
private def box18909_15_gram96_right : Option (Grid 12) := box18909_15_gram96_rightRows.map Grid.ofRows
private theorem box18909_15_gram96_right_eq : splitChild? row18909Orientation.signs box18909_15_gram96_run0 0 0 3 9 (-84258631829563) true = box18909_15_gram96_right := by decide +kernel

private def box18909_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram96_left.bind (run row18909Orientation.signs 8 0x63956532639565326593639063979031))).map Grid.toRows)
private def box18909_15_gram97_run0 : Option (Grid 12) := box18909_15_gram97_run0Rows.map Grid.ofRows
private theorem box18909_15_gram97_run0_eq : (box18909_15_gram96_left.bind (run row18909Orientation.signs 8 0x63956532639565326593639063979031)) = box18909_15_gram97_run0 := by decide +kernel

private theorem box18909_15_gram97_run : box18909_15_gram96_left.bind (run row18909Orientation.signs 8 0x63956532639565326593639063979031) = box18909_15_gram97_run0 :=
  box18909_15_gram97_run0_eq

private def box18909_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram97_run0 0 0 5 9 (56195342058047) false).map Grid.toRows)
private def box18909_15_gram97_left : Option (Grid 12) := box18909_15_gram97_leftRows.map Grid.ofRows
private theorem box18909_15_gram97_left_eq : splitChild? row18909Orientation.signs box18909_15_gram97_run0 0 0 5 9 (56195342058047) false = box18909_15_gram97_left := by decide +kernel

private def box18909_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram97_run0 0 0 5 9 (56195342058047) true).map Grid.toRows)
private def box18909_15_gram97_right : Option (Grid 12) := box18909_15_gram97_rightRows.map Grid.ofRows
private theorem box18909_15_gram97_right_eq : splitChild? row18909Orientation.signs box18909_15_gram97_run0 0 0 5 9 (56195342058047) true = box18909_15_gram97_right := by decide +kernel

private def box18909_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram97_left.bind (run row18909Orientation.signs 29 0x63956532213032102153438021303210215321303210215332102130321021532130321021534051502121303210a17521536152759154915391))).map Grid.toRows)
private def box18909_15_gram98_run0 : Option (Grid 12) := box18909_15_gram98_run0Rows.map Grid.ofRows
private theorem box18909_15_gram98_run0_eq : (box18909_15_gram97_left.bind (run row18909Orientation.signs 29 0x63956532213032102153438021303210215321303210215332102130321021532130321021534051502121303210a17521536152759154915391)) = box18909_15_gram98_run0 := by decide +kernel

private theorem box18909_15_gram98_run : box18909_15_gram97_left.bind (run row18909Orientation.signs 29 0x63956532213032102153438021303210215321303210215332102130321021532130321021534051502121303210a17521536152759154915391) = box18909_15_gram98_run0 :=
  box18909_15_gram98_run0_eq

private def box18909_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram98_run0 0 0 1 9 (44073588105764) false).map Grid.toRows)
private def box18909_15_gram98_left : Option (Grid 12) := box18909_15_gram98_leftRows.map Grid.ofRows
private theorem box18909_15_gram98_left_eq : splitChild? row18909Orientation.signs box18909_15_gram98_run0 0 0 1 9 (44073588105764) false = box18909_15_gram98_left := by decide +kernel

private def box18909_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram98_run0 0 0 1 9 (44073588105764) true).map Grid.toRows)
private def box18909_15_gram98_right : Option (Grid 12) := box18909_15_gram98_rightRows.map Grid.ofRows
private theorem box18909_15_gram98_right_eq : splitChild? row18909Orientation.signs box18909_15_gram98_run0 0 0 1 9 (44073588105764) true = box18909_15_gram98_right := by decide +kernel

private def box18909_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram98_left.bind (run row18909Orientation.signs 32 0x215321303210a1952153a97121303210a195a971a1952153a971a195a97121303210a195a971854121303210a19521538143a971438021303210a195a97140515031619471932153549153914391))).map Grid.toRows)
private def box18909_15_gram99_run0 : Option (Grid 12) := box18909_15_gram99_run0Rows.map Grid.ofRows
private theorem box18909_15_gram99_run0_eq : (box18909_15_gram98_left.bind (run row18909Orientation.signs 32 0x215321303210a1952153a97121303210a195a971a1952153a971a195a97121303210a195a971854121303210a19521538143a971438021303210a195a97140515031619471932153549153914391)) = box18909_15_gram99_run0 := by decide +kernel

private def box18909_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram99_run0.bind (run row18909Orientation.signs 7 0x215321303210a1952153a9712130))).map Grid.toRows)
private def box18909_15_gram99_run32 : Option (Grid 12) := box18909_15_gram99_run32Rows.map Grid.ofRows
private theorem box18909_15_gram99_run32_eq : (box18909_15_gram99_run0.bind (run row18909Orientation.signs 7 0x215321303210a1952153a9712130)) = box18909_15_gram99_run32 := by decide +kernel

private theorem box18909_15_gram99_run : box18909_15_gram98_left.bind (run row18909Orientation.signs 39 0x215321303210a1952153a97121303210a195a971a1952153a971a195a97121303210a195a971854121303210a19521538143a971438021303210a195a97140515031619471932153549153914391) = box18909_15_gram99_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x215321303210a1952153a97121303210a195a971a1952153a971a195a97121303210a195a971854121303210a19521538143a971438021303210a195a97140515031619471932153549153914391 box18909_15_gram99_run0_eq (box18909_15_gram99_run32_eq)

private def box18909_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram99_run32 0 0 3 9 (-93322341808890) false).map Grid.toRows)
private def box18909_15_gram99_left : Option (Grid 12) := box18909_15_gram99_leftRows.map Grid.ofRows
private theorem box18909_15_gram99_left_eq : splitChild? row18909Orientation.signs box18909_15_gram99_run32 0 0 3 9 (-93322341808890) false = box18909_15_gram99_left := by decide +kernel

private def box18909_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram99_run32 0 0 3 9 (-93322341808890) true).map Grid.toRows)
private def box18909_15_gram99_right : Option (Grid 12) := box18909_15_gram99_rightRows.map Grid.ofRows
private theorem box18909_15_gram99_right_eq : splitChild? row18909Orientation.signs box18909_15_gram99_run32 0 0 3 9 (-93322341808890) true = box18909_15_gram99_right := by decide +kernel

private def box18909_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram99_left.bind (run row18909Orientation.signs 32 0x65838563859186ba85a981a9a6b8a8b6986586536532a891a691a971321086baa8b66395a19561959853865321536532a891a691a971854132106397639561957193985321538143653253914391))).map Grid.toRows)
private def box18909_15_gram100_run0 : Option (Grid 12) := box18909_15_gram100_run0Rows.map Grid.ofRows
private theorem box18909_15_gram100_run0_eq : (box18909_15_gram99_left.bind (run row18909Orientation.signs 32 0x65838563859186ba85a981a9a6b8a8b6986586536532a891a691a971321086baa8b66395a19561959853865321536532a891a691a971854132106397639561957193985321538143653253914391)) = box18909_15_gram100_run0 := by decide +kernel

private def box18909_15_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram100_run0.bind (run row18909Orientation.signs 7 0x65838563859186ba85a981a9a6b8))).map Grid.toRows)
private def box18909_15_gram100_run32 : Option (Grid 12) := box18909_15_gram100_run32Rows.map Grid.ofRows
private theorem box18909_15_gram100_run32_eq : (box18909_15_gram100_run0.bind (run row18909Orientation.signs 7 0x65838563859186ba85a981a9a6b8)) = box18909_15_gram100_run32 := by decide +kernel

private theorem box18909_15_gram100_run : box18909_15_gram99_left.bind (run row18909Orientation.signs 39 0x65838563859186ba85a981a9a6b8a8b6986586536532a891a691a971321086baa8b66395a19561959853865321536532a891a691a971854132106397639561957193985321538143653253914391) = box18909_15_gram100_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x65838563859186ba85a981a9a6b8a8b6986586536532a891a691a971321086baa8b66395a19561959853865321536532a891a691a971854132106397639561957193985321538143653253914391 box18909_15_gram100_run0_eq (box18909_15_gram100_run32_eq)

def box18909_15_gram100 : Tree 12 := .close 39 0x65838563859186ba85a981a9a6b8a8b6986586536532a891a691a971321086baa8b66395a19561959853865321536532a891a691a971854132106397639561957193985321538143653253914391
private theorem box18909_15_gram100_checked : box18909_15_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram100_run (by decide +kernel)

private def box18909_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram99_right.bind (run row18909Orientation.signs 32 0x6580856086ba85a9a6b860a8a8b6a8959865a0739853865365326032a691a391a971a671321086ba85a9a8b66395a195986570938653215361726532a891a6917691a971a671854198402130321086ba85a9a8b66395a1957293865392532153814361726532a891a6917691a971a67192519051502143809840213032106395a19561957293925321536532a97192519051405150315021213032107193985321535391903121303210))).map Grid.toRows)
private def box18909_15_gram101_run0 : Option (Grid 12) := box18909_15_gram101_run0Rows.map Grid.ofRows
private theorem box18909_15_gram101_run0_eq : (box18909_15_gram99_right.bind (run row18909Orientation.signs 32 0x6580856086ba85a9a6b860a8a8b6a8959865a0739853865365326032a691a391a971a671321086ba85a9a8b66395a195986570938653215361726532a891a6917691a971a671854198402130321086ba85a9a8b66395a1957293865392532153814361726532a891a6917691a971a67192519051502143809840213032106395a19561957293925321536532a97192519051405150315021213032107193985321535391903121303210)) = box18909_15_gram101_run0 := by decide +kernel

private def box18909_15_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram101_run0.bind (run row18909Orientation.signs 32 0x6580856086ba85a9a6b860a8a8b6a8959865a0739853865365326032a691a391a971a671321086ba85a9a8b66395a195986570938653215361726532a891a6917691a971a671854198402130321086ba85a9a8b66395a1957293865392532153814361726532a891a691))).map Grid.toRows)
private def box18909_15_gram101_run32 : Option (Grid 12) := box18909_15_gram101_run32Rows.map Grid.ofRows
private theorem box18909_15_gram101_run32_eq : (box18909_15_gram101_run0.bind (run row18909Orientation.signs 32 0x6580856086ba85a9a6b860a8a8b6a8959865a0739853865365326032a691a391a971a671321086ba85a9a8b66395a195986570938653215361726532a891a6917691a971a671854198402130321086ba85a9a8b66395a1957293865392532153814361726532a891a691)) = box18909_15_gram101_run32 := by decide +kernel

private def box18909_15_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram101_run32.bind (run row18909Orientation.signs 21 0x6580856086ba85a9a6b860a8a8b6a8959865a0739853865365326032a691a391a971a671321086ba85a9))).map Grid.toRows)
private def box18909_15_gram101_run64 : Option (Grid 12) := box18909_15_gram101_run64Rows.map Grid.ofRows
private theorem box18909_15_gram101_run64_eq : (box18909_15_gram101_run32.bind (run row18909Orientation.signs 21 0x6580856086ba85a9a6b860a8a8b6a8959865a0739853865365326032a691a391a971a671321086ba85a9)) = box18909_15_gram101_run64 := by decide +kernel

private theorem box18909_15_gram101_run : box18909_15_gram99_right.bind (run row18909Orientation.signs 85 0x6580856086ba85a9a6b860a8a8b6a8959865a0739853865365326032a691a391a971a671321086ba85a9a8b66395a195986570938653215361726532a891a6917691a971a671854198402130321086ba85a9a8b66395a1957293865392532153814361726532a891a6917691a971a67192519051502143809840213032106395a19561957293925321536532a97192519051405150315021213032107193985321535391903121303210) = box18909_15_gram101_run64 :=
  run_from_eq row18909Orientation.signs 32 53 0x6580856086ba85a9a6b860a8a8b6a8959865a0739853865365326032a691a391a971a671321086ba85a9a8b66395a195986570938653215361726532a891a6917691a971a671854198402130321086ba85a9a8b66395a1957293865392532153814361726532a891a6917691a971a67192519051502143809840213032106395a19561957293925321536532a97192519051405150315021213032107193985321535391903121303210 box18909_15_gram101_run0_eq (run_from_eq row18909Orientation.signs 32 21 0x6580856086ba85a9a6b860a8a8b6a8959865a0739853865365326032a691a391a971a671321086ba85a9a8b66395a195986570938653215361726532a891a6917691a971a671854198402130321086ba85a9a8b66395a1957293865392532153814361726532a891a691 box18909_15_gram101_run32_eq (box18909_15_gram101_run64_eq))

def box18909_15_gram101 : Tree 12 := .close 85 0x6580856086ba85a9a6b860a8a8b6a8959865a0739853865365326032a691a391a971a671321086ba85a9a8b66395a195986570938653215361726532a891a6917691a971a671854198402130321086ba85a9a8b66395a1957293865392532153814361726532a891a6917691a971a67192519051502143809840213032106395a19561957293925321536532a97192519051405150315021213032107193985321535391903121303210
private theorem box18909_15_gram101_checked : box18909_15_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram101_run (by decide +kernel)

def box18909_15_gram99 : Tree 12 := .split 39 0x215321303210a1952153a97121303210a195a971a1952153a971a195a97121303210a195a971854121303210a19521538143a971438021303210a195a97140515031619471932153549153914391 3 9 (-93322341808890) box18909_15_gram100 box18909_15_gram101
private theorem box18909_15_gram99_checked : box18909_15_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram99_run box18909_15_gram99_left_eq box18909_15_gram99_right_eq box18909_15_gram100_checked box18909_15_gram101_checked

private def box18909_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram98_right.bind (run row18909Orientation.signs 14 0x92619251213032102196619565946194645392536532549153914391))).map Grid.toRows)
private def box18909_15_gram102_run0 : Option (Grid 12) := box18909_15_gram102_run0Rows.map Grid.ofRows
private theorem box18909_15_gram102_run0_eq : (box18909_15_gram98_right.bind (run row18909Orientation.signs 14 0x92619251213032102196619565946194645392536532549153914391)) = box18909_15_gram102_run0 := by decide +kernel

private theorem box18909_15_gram102_run : box18909_15_gram98_right.bind (run row18909Orientation.signs 14 0x92619251213032102196619565946194645392536532549153914391) = box18909_15_gram102_run0 :=
  box18909_15_gram102_run0_eq

def box18909_15_gram102 : Tree 12 := .close 14 0x92619251213032102196619565946194645392536532549153914391
private theorem box18909_15_gram102_checked : box18909_15_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram102_run (by decide +kernel)

def box18909_15_gram98 : Tree 12 := .split 29 0x63956532213032102153438021303210215321303210215332102130321021532130321021534051502121303210a17521536152759154915391 1 9 (44073588105764) box18909_15_gram99 box18909_15_gram102
private theorem box18909_15_gram98_checked : box18909_15_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram98_run box18909_15_gram98_left_eq box18909_15_gram98_right_eq box18909_15_gram99_checked box18909_15_gram102_checked

private def box18909_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram97_right.bind (run row18909Orientation.signs 1 0x4380))).map Grid.toRows)
private def box18909_15_gram103_run0 : Option (Grid 12) := box18909_15_gram103_run0Rows.map Grid.ofRows
private theorem box18909_15_gram103_run0_eq : (box18909_15_gram97_right.bind (run row18909Orientation.signs 1 0x4380)) = box18909_15_gram103_run0 := by decide +kernel

private theorem box18909_15_gram103_run : box18909_15_gram97_right.bind (run row18909Orientation.signs 1 0x4380) = box18909_15_gram103_run0 :=
  box18909_15_gram103_run0_eq

private def box18909_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram103_run0 0 0 1 9 (44073588105764) false).map Grid.toRows)
private def box18909_15_gram103_left : Option (Grid 12) := box18909_15_gram103_leftRows.map Grid.ofRows
private theorem box18909_15_gram103_left_eq : splitChild? row18909Orientation.signs box18909_15_gram103_run0 0 0 1 9 (44073588105764) false = box18909_15_gram103_left := by decide +kernel

private def box18909_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram103_run0 0 0 1 9 (44073588105764) true).map Grid.toRows)
private def box18909_15_gram103_right : Option (Grid 12) := box18909_15_gram103_rightRows.map Grid.ofRows
private theorem box18909_15_gram103_right_eq : splitChild? row18909Orientation.signs box18909_15_gram103_run0 0 0 1 9 (44073588105764) true = box18909_15_gram103_right := by decide +kernel

private def box18909_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram103_left.bind (run row18909Orientation.signs 32 0xa97121303210a195619521536532a9713210a1952153a971854121303210a19521538143a971438021303210a1954051503121303210719321536152549153914391))).map Grid.toRows)
private def box18909_15_gram104_run0 : Option (Grid 12) := box18909_15_gram104_run0Rows.map Grid.ofRows
private theorem box18909_15_gram104_run0_eq : (box18909_15_gram103_left.bind (run row18909Orientation.signs 32 0xa97121303210a195619521536532a9713210a1952153a971854121303210a19521538143a971438021303210a1954051503121303210719321536152549153914391)) = box18909_15_gram104_run0 := by decide +kernel

private def box18909_15_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram104_run0.bind (run row18909Orientation.signs 1 0xa971))).map Grid.toRows)
private def box18909_15_gram104_run32 : Option (Grid 12) := box18909_15_gram104_run32Rows.map Grid.ofRows
private theorem box18909_15_gram104_run32_eq : (box18909_15_gram104_run0.bind (run row18909Orientation.signs 1 0xa971)) = box18909_15_gram104_run32 := by decide +kernel

private theorem box18909_15_gram104_run : box18909_15_gram103_left.bind (run row18909Orientation.signs 33 0xa97121303210a195619521536532a9713210a1952153a971854121303210a19521538143a971438021303210a1954051503121303210719321536152549153914391) = box18909_15_gram104_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0xa97121303210a195619521536532a9713210a1952153a971854121303210a19521538143a971438021303210a1954051503121303210719321536152549153914391 box18909_15_gram104_run0_eq (box18909_15_gram104_run32_eq)

private def box18909_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram104_run32 0 0 3 9 (-93322341808890) false).map Grid.toRows)
private def box18909_15_gram104_left : Option (Grid 12) := box18909_15_gram104_leftRows.map Grid.ofRows
private theorem box18909_15_gram104_left_eq : splitChild? row18909Orientation.signs box18909_15_gram104_run32 0 0 3 9 (-93322341808890) false = box18909_15_gram104_left := by decide +kernel

private def box18909_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram104_run32 0 0 3 9 (-93322341808890) true).map Grid.toRows)
private def box18909_15_gram104_right : Option (Grid 12) := box18909_15_gram104_rightRows.map Grid.ofRows
private theorem box18909_15_gram104_right_eq : splitChild? row18909Orientation.signs box18909_15_gram104_run32 0 0 3 9 (-93322341808890) true = box18909_15_gram104_right := by decide +kernel

private def box18909_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram104_left.bind (run row18909Orientation.signs 32 0x61bab19881a7a8b6b986b1a5a895b195a1959865876587a386536532b9a175a1a6917691a391a971321086baa8b6b5a66395a195619586536532a891a691a971854121303210a39763976395719398532153814353914391))).map Grid.toRows)
private def box18909_15_gram105_run0 : Option (Grid 12) := box18909_15_gram105_run0Rows.map Grid.ofRows
private theorem box18909_15_gram105_run0_eq : (box18909_15_gram104_left.bind (run row18909Orientation.signs 32 0x61bab19881a7a8b6b986b1a5a895b195a1959865876587a386536532b9a175a1a6917691a391a971321086baa8b6b5a66395a195619586536532a891a691a971854121303210a39763976395719398532153814353914391)) = box18909_15_gram105_run0 := by decide +kernel

private def box18909_15_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram105_run0.bind (run row18909Orientation.signs 12 0x61bab19881a7a8b6b986b1a5a895b195a1959865876587a3))).map Grid.toRows)
private def box18909_15_gram105_run32 : Option (Grid 12) := box18909_15_gram105_run32Rows.map Grid.ofRows
private theorem box18909_15_gram105_run32_eq : (box18909_15_gram105_run0.bind (run row18909Orientation.signs 12 0x61bab19881a7a8b6b986b1a5a895b195a1959865876587a3)) = box18909_15_gram105_run32 := by decide +kernel

private theorem box18909_15_gram105_run : box18909_15_gram104_left.bind (run row18909Orientation.signs 44 0x61bab19881a7a8b6b986b1a5a895b195a1959865876587a386536532b9a175a1a6917691a391a971321086baa8b6b5a66395a195619586536532a891a691a971854121303210a39763976395719398532153814353914391) = box18909_15_gram105_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x61bab19881a7a8b6b986b1a5a895b195a1959865876587a386536532b9a175a1a6917691a391a971321086baa8b6b5a66395a195619586536532a891a691a971854121303210a39763976395719398532153814353914391 box18909_15_gram105_run0_eq (box18909_15_gram105_run32_eq)

def box18909_15_gram105 : Tree 12 := .close 44 0x61bab19881a7a8b6b986b1a5a895b195a1959865876587a386536532b9a175a1a6917691a391a971321086baa8b6b5a66395a195619586536532a891a691a971854121303210a39763976395719398532153814353914391
private theorem box18909_15_gram105_checked : box18909_15_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram104_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram105_run (by decide +kernel)

private def box18909_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram104_right.bind (run row18909Orientation.signs 32 0x61baa6b8b198b1a7a8b6b986a895a1956195b7657593b183865363929862b362653275a1a6917691a971a671925192318231532198402130321086ba85a9a8b682b6b5a6b296a195b26521938653639261726532a891a6917691a9719251905140519231503150219840723021303210b5a661957293719321937093985361926532a691639153919251905192319031502121303210))).map Grid.toRows)
private def box18909_15_gram106_run0 : Option (Grid 12) := box18909_15_gram106_run0Rows.map Grid.ofRows
private theorem box18909_15_gram106_run0_eq : (box18909_15_gram104_right.bind (run row18909Orientation.signs 32 0x61baa6b8b198b1a7a8b6b986a895a1956195b7657593b183865363929862b362653275a1a6917691a971a671925192318231532198402130321086ba85a9a8b682b6b5a6b296a195b26521938653639261726532a891a6917691a9719251905140519231503150219840723021303210b5a661957293719321937093985361926532a691639153919251905192319031502121303210)) = box18909_15_gram106_run0 := by decide +kernel

private def box18909_15_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram106_run0.bind (run row18909Orientation.signs 32 0x61baa6b8b198b1a7a8b6b986a895a1956195b7657593b183865363929862b362653275a1a6917691a971a671925192318231532198402130321086ba85a9a8b682b6b5a6b296a195b26521938653639261726532a891))).map Grid.toRows)
private def box18909_15_gram106_run32 : Option (Grid 12) := box18909_15_gram106_run32Rows.map Grid.ofRows
private theorem box18909_15_gram106_run32_eq : (box18909_15_gram106_run0.bind (run row18909Orientation.signs 32 0x61baa6b8b198b1a7a8b6b986a895a1956195b7657593b183865363929862b362653275a1a6917691a971a671925192318231532198402130321086ba85a9a8b682b6b5a6b296a195b26521938653639261726532a891)) = box18909_15_gram106_run32 := by decide +kernel

private def box18909_15_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram106_run32.bind (run row18909Orientation.signs 11 0x61baa6b8b198b1a7a8b6b986a895a1956195b7657593))).map Grid.toRows)
private def box18909_15_gram106_run64 : Option (Grid 12) := box18909_15_gram106_run64Rows.map Grid.ofRows
private theorem box18909_15_gram106_run64_eq : (box18909_15_gram106_run32.bind (run row18909Orientation.signs 11 0x61baa6b8b198b1a7a8b6b986a895a1956195b7657593)) = box18909_15_gram106_run64 := by decide +kernel

private theorem box18909_15_gram106_run : box18909_15_gram104_right.bind (run row18909Orientation.signs 75 0x61baa6b8b198b1a7a8b6b986a895a1956195b7657593b183865363929862b362653275a1a6917691a971a671925192318231532198402130321086ba85a9a8b682b6b5a6b296a195b26521938653639261726532a891a6917691a9719251905140519231503150219840723021303210b5a661957293719321937093985361926532a691639153919251905192319031502121303210) = box18909_15_gram106_run64 :=
  run_from_eq row18909Orientation.signs 32 43 0x61baa6b8b198b1a7a8b6b986a895a1956195b7657593b183865363929862b362653275a1a6917691a971a671925192318231532198402130321086ba85a9a8b682b6b5a6b296a195b26521938653639261726532a891a6917691a9719251905140519231503150219840723021303210b5a661957293719321937093985361926532a691639153919251905192319031502121303210 box18909_15_gram106_run0_eq (run_from_eq row18909Orientation.signs 32 11 0x61baa6b8b198b1a7a8b6b986a895a1956195b7657593b183865363929862b362653275a1a6917691a971a671925192318231532198402130321086ba85a9a8b682b6b5a6b296a195b26521938653639261726532a891 box18909_15_gram106_run32_eq (box18909_15_gram106_run64_eq))

def box18909_15_gram106 : Tree 12 := .close 75 0x61baa6b8b198b1a7a8b6b986a895a1956195b7657593b183865363929862b362653275a1a6917691a971a671925192318231532198402130321086ba85a9a8b682b6b5a6b296a195b26521938653639261726532a891a6917691a9719251905140519231503150219840723021303210b5a661957293719321937093985361926532a691639153919251905192319031502121303210
private theorem box18909_15_gram106_checked : box18909_15_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram106_run (by decide +kernel)

def box18909_15_gram104 : Tree 12 := .split 33 0xa97121303210a195619521536532a9713210a1952153a971854121303210a19521538143a971438021303210a1954051503121303210719321536152549153914391 3 9 (-93322341808890) box18909_15_gram105 box18909_15_gram106
private theorem box18909_15_gram104_checked : box18909_15_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram104_run box18909_15_gram104_left_eq box18909_15_gram104_right_eq box18909_15_gram105_checked box18909_15_gram106_checked

private def box18909_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram103_right.bind (run row18909Orientation.signs 31 0x3120219661946453925353626591632121303210219661956194645392536532639143512130321021966395619561946453925361526532549153914391))).map Grid.toRows)
private def box18909_15_gram107_run0 : Option (Grid 12) := box18909_15_gram107_run0Rows.map Grid.ofRows
private theorem box18909_15_gram107_run0_eq : (box18909_15_gram103_right.bind (run row18909Orientation.signs 31 0x3120219661946453925353626591632121303210219661956194645392536532639143512130321021966395619561946453925361526532549153914391)) = box18909_15_gram107_run0 := by decide +kernel

private theorem box18909_15_gram107_run : box18909_15_gram103_right.bind (run row18909Orientation.signs 31 0x3120219661946453925353626591632121303210219661956194645392536532639143512130321021966395619561946453925361526532549153914391) = box18909_15_gram107_run0 :=
  box18909_15_gram107_run0_eq

def box18909_15_gram107 : Tree 12 := .close 31 0x3120219661946453925353626591632121303210219661956194645392536532639143512130321021966395619561946453925361526532549153914391
private theorem box18909_15_gram107_checked : box18909_15_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram103_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram107_run (by decide +kernel)

def box18909_15_gram103 : Tree 12 := .split 1 0x4380 1 9 (44073588105764) box18909_15_gram104 box18909_15_gram107
private theorem box18909_15_gram103_checked : box18909_15_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram97_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram103_run box18909_15_gram103_left_eq box18909_15_gram103_right_eq box18909_15_gram104_checked box18909_15_gram107_checked

def box18909_15_gram97 : Tree 12 := .split 8 0x63956532639565326593639063979031 5 9 (56195342058047) box18909_15_gram98 box18909_15_gram103
private theorem box18909_15_gram97_checked : box18909_15_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram97_run box18909_15_gram97_left_eq box18909_15_gram97_right_eq box18909_15_gram98_checked box18909_15_gram103_checked

private def box18909_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram96_right.bind (run row18909Orientation.signs 5 0x21303210215353919031))).map Grid.toRows)
private def box18909_15_gram108_run0 : Option (Grid 12) := box18909_15_gram108_run0Rows.map Grid.ofRows
private theorem box18909_15_gram108_run0_eq : (box18909_15_gram96_right.bind (run row18909Orientation.signs 5 0x21303210215353919031)) = box18909_15_gram108_run0 := by decide +kernel

private theorem box18909_15_gram108_run : box18909_15_gram96_right.bind (run row18909Orientation.signs 5 0x21303210215353919031) = box18909_15_gram108_run0 :=
  box18909_15_gram108_run0_eq

private def box18909_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram108_run0 0 0 5 9 (56195342058047) false).map Grid.toRows)
private def box18909_15_gram108_left : Option (Grid 12) := box18909_15_gram108_leftRows.map Grid.ofRows
private theorem box18909_15_gram108_left_eq : splitChild? row18909Orientation.signs box18909_15_gram108_run0 0 0 5 9 (56195342058047) false = box18909_15_gram108_left := by decide +kernel

private def box18909_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram108_run0 0 0 5 9 (56195342058047) true).map Grid.toRows)
private def box18909_15_gram108_right : Option (Grid 12) := box18909_15_gram108_rightRows.map Grid.ofRows
private theorem box18909_15_gram108_right_eq : splitChild? row18909Orientation.signs box18909_15_gram108_run0 0 0 5 9 (56195342058047) true = box18909_15_gram108_right := by decide +kernel

private def box18909_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram108_left.bind (run row18909Orientation.signs 15 0x659321536392925163902130321092532153605253919051502121303210))).map Grid.toRows)
private def box18909_15_gram109_run0 : Option (Grid 12) := box18909_15_gram109_run0Rows.map Grid.ofRows
private theorem box18909_15_gram109_run0_eq : (box18909_15_gram108_left.bind (run row18909Orientation.signs 15 0x659321536392925163902130321092532153605253919051502121303210)) = box18909_15_gram109_run0 := by decide +kernel

private theorem box18909_15_gram109_run : box18909_15_gram108_left.bind (run row18909Orientation.signs 15 0x659321536392925163902130321092532153605253919051502121303210) = box18909_15_gram109_run0 :=
  box18909_15_gram109_run0_eq

private def box18909_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram109_run0 0 0 1 9 (44073588105764) false).map Grid.toRows)
private def box18909_15_gram109_left : Option (Grid 12) := box18909_15_gram109_leftRows.map Grid.ofRows
private theorem box18909_15_gram109_left_eq : splitChild? row18909Orientation.signs box18909_15_gram109_run0 0 0 1 9 (44073588105764) false = box18909_15_gram109_left := by decide +kernel

private def box18909_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram109_run0 0 0 1 9 (44073588105764) true).map Grid.toRows)
private def box18909_15_gram109_right : Option (Grid 12) := box18909_15_gram109_rightRows.map Grid.ofRows
private theorem box18909_15_gram109_right_eq : splitChild? row18909Orientation.signs box18909_15_gram109_run0 0 0 1 9 (44073588105764) true = box18909_15_gram109_right := by decide +kernel

private def box18909_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram109_left.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198b2968296b9869286a895b1958593985398628532a291a971854192318231542142802130321082969286a195985386538532a9718231213032108296a19598538653215385419231814343212130321042966495639521536472653276917291a9719251425192314380213032104296a195729321536472617276917291a97192514251405121303210a195a9756194759364937293719392532153639261526532759174915491539143919251438021303210))).map Grid.toRows)
private def box18909_15_gram110_run0 : Option (Grid 12) := box18909_15_gram110_run0Rows.map Grid.ofRows
private theorem box18909_15_gram110_run0_eq : (box18909_15_gram109_left.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198b2968296b9869286a895b1958593985398628532a291a971854192318231542142802130321082969286a195985386538532a9718231213032108296a19598538653215385419231814343212130321042966495639521536472653276917291a9719251425192314380213032104296a195729321536472617276917291a97192514251405121303210a195a9756194759364937293719392532153639261526532759174915491539143919251438021303210)) = box18909_15_gram110_run0 := by decide +kernel

private def box18909_15_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram110_run0.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198b2968296b9869286a895b1958593985398628532a291a971854192318231542142802130321082969286a195985386538532a9718231213032108296a19598538653215385419231814343212130321042966495639521536472653276917291a9719251425192314380213032104296a1957293))).map Grid.toRows)
private def box18909_15_gram110_run32 : Option (Grid 12) := box18909_15_gram110_run32Rows.map Grid.ofRows
private theorem box18909_15_gram110_run32_eq : (box18909_15_gram110_run0.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198b2968296b9869286a895b1958593985398628532a291a971854192318231542142802130321082969286a195985386538532a9718231213032108296a19598538653215385419231814343212130321042966495639521536472653276917291a9719251425192314380213032104296a1957293)) = box18909_15_gram110_run32 := by decide +kernel

private def box18909_15_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram110_run32.bind (run row18909Orientation.signs 30 0x21baa2b8b298b198b2968296b9869286a895b1958593985398628532a291a971854192318231542142802130321082969286a195985386538532a971))).map Grid.toRows)
private def box18909_15_gram110_run64 : Option (Grid 12) := box18909_15_gram110_run64Rows.map Grid.ofRows
private theorem box18909_15_gram110_run64_eq : (box18909_15_gram110_run32.bind (run row18909Orientation.signs 30 0x21baa2b8b298b198b2968296b9869286a895b1958593985398628532a291a971854192318231542142802130321082969286a195985386538532a971)) = box18909_15_gram110_run64 := by decide +kernel

private theorem box18909_15_gram110_run : box18909_15_gram109_left.bind (run row18909Orientation.signs 94 0x21baa2b8b298b198b2968296b9869286a895b1958593985398628532a291a971854192318231542142802130321082969286a195985386538532a9718231213032108296a19598538653215385419231814343212130321042966495639521536472653276917291a9719251425192314380213032104296a195729321536472617276917291a97192514251405121303210a195a9756194759364937293719392532153639261526532759174915491539143919251438021303210) = box18909_15_gram110_run64 :=
  run_from_eq row18909Orientation.signs 32 62 0x21baa2b8b298b198b2968296b9869286a895b1958593985398628532a291a971854192318231542142802130321082969286a195985386538532a9718231213032108296a19598538653215385419231814343212130321042966495639521536472653276917291a9719251425192314380213032104296a195729321536472617276917291a97192514251405121303210a195a9756194759364937293719392532153639261526532759174915491539143919251438021303210 box18909_15_gram110_run0_eq (run_from_eq row18909Orientation.signs 32 30 0x21baa2b8b298b198b2968296b9869286a895b1958593985398628532a291a971854192318231542142802130321082969286a195985386538532a9718231213032108296a19598538653215385419231814343212130321042966495639521536472653276917291a9719251425192314380213032104296a1957293 box18909_15_gram110_run32_eq (box18909_15_gram110_run64_eq))

def box18909_15_gram110 : Tree 12 := .close 94 0x21baa2b8b298b198b2968296b9869286a895b1958593985398628532a291a971854192318231542142802130321082969286a195985386538532a9718231213032108296a19598538653215385419231814343212130321042966495639521536472653276917291a9719251425192314380213032104296a195729321536472617276917291a97192514251405121303210a195a9756194759364937293719392532153639261526532759174915491539143919251438021303210
private theorem box18909_15_gram110_checked : box18909_15_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram109_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram110_run (by decide +kernel)

private def box18909_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram109_right.bind (run row18909Orientation.signs 23 0x21966195619464539253639265322130321021964395619561946453925363926152653254915391439192513210))).map Grid.toRows)
private def box18909_15_gram111_run0 : Option (Grid 12) := box18909_15_gram111_run0Rows.map Grid.ofRows
private theorem box18909_15_gram111_run0_eq : (box18909_15_gram109_right.bind (run row18909Orientation.signs 23 0x21966195619464539253639265322130321021964395619561946453925363926152653254915391439192513210)) = box18909_15_gram111_run0 := by decide +kernel

private theorem box18909_15_gram111_run : box18909_15_gram109_right.bind (run row18909Orientation.signs 23 0x21966195619464539253639265322130321021964395619561946453925363926152653254915391439192513210) = box18909_15_gram111_run0 :=
  box18909_15_gram111_run0_eq

def box18909_15_gram111 : Tree 12 := .close 23 0x21966195619464539253639265322130321021964395619561946453925363926152653254915391439192513210
private theorem box18909_15_gram111_checked : box18909_15_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram111_run (by decide +kernel)

def box18909_15_gram109 : Tree 12 := .split 15 0x659321536392925163902130321092532153605253919051502121303210 1 9 (44073588105764) box18909_15_gram110 box18909_15_gram111
private theorem box18909_15_gram109_checked : box18909_15_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram108_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram109_run box18909_15_gram109_left_eq box18909_15_gram109_right_eq box18909_15_gram110_checked box18909_15_gram111_checked

private def box18909_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram108_right.bind (run row18909Orientation.signs 8 0x92532153213032106593215353916390))).map Grid.toRows)
private def box18909_15_gram112_run0 : Option (Grid 12) := box18909_15_gram112_run0Rows.map Grid.ofRows
private theorem box18909_15_gram112_run0_eq : (box18909_15_gram108_right.bind (run row18909Orientation.signs 8 0x92532153213032106593215353916390)) = box18909_15_gram112_run0 := by decide +kernel

private theorem box18909_15_gram112_run : box18909_15_gram108_right.bind (run row18909Orientation.signs 8 0x92532153213032106593215353916390) = box18909_15_gram112_run0 :=
  box18909_15_gram112_run0_eq

private def box18909_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram112_run0 0 0 1 9 (44073588105764) false).map Grid.toRows)
private def box18909_15_gram112_left : Option (Grid 12) := box18909_15_gram112_leftRows.map Grid.ofRows
private theorem box18909_15_gram112_left_eq : splitChild? row18909Orientation.signs box18909_15_gram112_run0 0 0 1 9 (44073588105764) false = box18909_15_gram112_left := by decide +kernel

private def box18909_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram112_run0 0 0 1 9 (44073588105764) true).map Grid.toRows)
private def box18909_15_gram112_right : Option (Grid 12) := box18909_15_gram112_rightRows.map Grid.ofRows
private theorem box18909_15_gram112_right_eq : splitChild? row18909Orientation.signs box18909_15_gram112_run0 0 0 1 9 (44073588105764) true = box18909_15_gram112_right := by decide +kernel

private def box18909_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram112_left.bind (run row18909Orientation.signs 29 0x61838143639261929152329192519231932143212130321042966195219564919251923121303210219361926152653232919251923121303210))).map Grid.toRows)
private def box18909_15_gram113_run0 : Option (Grid 12) := box18909_15_gram113_run0Rows.map Grid.ofRows
private theorem box18909_15_gram113_run0_eq : (box18909_15_gram112_left.bind (run row18909Orientation.signs 29 0x61838143639261929152329192519231932143212130321042966195219564919251923121303210219361926152653232919251923121303210)) = box18909_15_gram113_run0 := by decide +kernel

private theorem box18909_15_gram113_run : box18909_15_gram112_left.bind (run row18909Orientation.signs 29 0x61838143639261929152329192519231932143212130321042966195219564919251923121303210219361926152653232919251923121303210) = box18909_15_gram113_run0 :=
  box18909_15_gram113_run0_eq

def box18909_15_gram113 : Tree 12 := .close 29 0x61838143639261929152329192519231932143212130321042966195219564919251923121303210219361926152653232919251923121303210
private theorem box18909_15_gram113_checked : box18909_15_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram113_run (by decide +kernel)

private def box18909_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram112_right.bind (run row18909Orientation.signs 31 0x3120219661956194925364726532769174916391729142312130321042962196439561956194729371936453925363926152653254915391439192513210))).map Grid.toRows)
private def box18909_15_gram114_run0 : Option (Grid 12) := box18909_15_gram114_run0Rows.map Grid.ofRows
private theorem box18909_15_gram114_run0_eq : (box18909_15_gram112_right.bind (run row18909Orientation.signs 31 0x3120219661956194925364726532769174916391729142312130321042962196439561956194729371936453925363926152653254915391439192513210)) = box18909_15_gram114_run0 := by decide +kernel

private theorem box18909_15_gram114_run : box18909_15_gram112_right.bind (run row18909Orientation.signs 31 0x3120219661956194925364726532769174916391729142312130321042962196439561956194729371936453925363926152653254915391439192513210) = box18909_15_gram114_run0 :=
  box18909_15_gram114_run0_eq

def box18909_15_gram114 : Tree 12 := .close 31 0x3120219661956194925364726532769174916391729142312130321042962196439561956194729371936453925363926152653254915391439192513210
private theorem box18909_15_gram114_checked : box18909_15_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram112_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram114_run (by decide +kernel)

def box18909_15_gram112 : Tree 12 := .split 8 0x92532153213032106593215353916390 1 9 (44073588105764) box18909_15_gram113 box18909_15_gram114
private theorem box18909_15_gram112_checked : box18909_15_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram108_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram112_run box18909_15_gram112_left_eq box18909_15_gram112_right_eq box18909_15_gram113_checked box18909_15_gram114_checked

def box18909_15_gram108 : Tree 12 := .split 5 0x21303210215353919031 5 9 (56195342058047) box18909_15_gram109 box18909_15_gram112
private theorem box18909_15_gram108_checked : box18909_15_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram96_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram108_run box18909_15_gram108_left_eq box18909_15_gram108_right_eq box18909_15_gram109_checked box18909_15_gram112_checked

def box18909_15_gram96 : Tree 12 := .split 1 0x9051 3 9 (-84258631829563) box18909_15_gram97 box18909_15_gram108
private theorem box18909_15_gram96_checked : box18909_15_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram96_run box18909_15_gram96_left_eq box18909_15_gram96_right_eq box18909_15_gram97_checked box18909_15_gram108_checked

private def box18909_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram95_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_15_gram115_run0 : Option (Grid 12) := box18909_15_gram115_run0Rows.map Grid.ofRows
private theorem box18909_15_gram115_run0_eq : (box18909_15_gram95_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_15_gram115_run0 := by decide +kernel

private theorem box18909_15_gram115_run : box18909_15_gram95_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_15_gram115_run0 :=
  box18909_15_gram115_run0_eq

private def box18909_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram115_run0 0 0 3 9 (-84258631829563) false).map Grid.toRows)
private def box18909_15_gram115_left : Option (Grid 12) := box18909_15_gram115_leftRows.map Grid.ofRows
private theorem box18909_15_gram115_left_eq : splitChild? row18909Orientation.signs box18909_15_gram115_run0 0 0 3 9 (-84258631829563) false = box18909_15_gram115_left := by decide +kernel

private def box18909_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram115_run0 0 0 3 9 (-84258631829563) true).map Grid.toRows)
private def box18909_15_gram115_right : Option (Grid 12) := box18909_15_gram115_rightRows.map Grid.ofRows
private theorem box18909_15_gram115_right_eq : splitChild? row18909Orientation.signs box18909_15_gram115_run0 0 0 3 9 (-84258631829563) true = box18909_15_gram115_right := by decide +kernel

private def box18909_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram115_left.bind (run row18909Orientation.signs 32 0x31202196619591656194926364536532639132102196639561956194645392536152653263916395619464536532639032106397659321535391439190316390))).map Grid.toRows)
private def box18909_15_gram116_run0 : Option (Grid 12) := box18909_15_gram116_run0Rows.map Grid.ofRows
private theorem box18909_15_gram116_run0_eq : (box18909_15_gram115_left.bind (run row18909Orientation.signs 32 0x31202196619591656194926364536532639132102196639561956194645392536152653263916395619464536532639032106397659321535391439190316390)) = box18909_15_gram116_run0 := by decide +kernel

private theorem box18909_15_gram116_run : box18909_15_gram115_left.bind (run row18909Orientation.signs 32 0x31202196619591656194926364536532639132102196639561956194645392536152653263916395619464536532639032106397659321535391439190316390) = box18909_15_gram116_run0 :=
  box18909_15_gram116_run0_eq

def box18909_15_gram116 : Tree 12 := .close 32 0x31202196619591656194926364536532639132102196639561956194645392536152653263916395619464536532639032106397659321535391439190316390
private theorem box18909_15_gram116_checked : box18909_15_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram115_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram116_run (by decide +kernel)

private def box18909_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram115_right.bind (run row18909Orientation.signs 1 0x4391))).map Grid.toRows)
private def box18909_15_gram117_run0 : Option (Grid 12) := box18909_15_gram117_run0Rows.map Grid.ofRows
private theorem box18909_15_gram117_run0_eq : (box18909_15_gram115_right.bind (run row18909Orientation.signs 1 0x4391)) = box18909_15_gram117_run0 := by decide +kernel

private theorem box18909_15_gram117_run : box18909_15_gram115_right.bind (run row18909Orientation.signs 1 0x4391) = box18909_15_gram117_run0 :=
  box18909_15_gram117_run0_eq

private def box18909_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram117_run0 0 0 5 9 (56195342058047) false).map Grid.toRows)
private def box18909_15_gram117_left : Option (Grid 12) := box18909_15_gram117_leftRows.map Grid.ofRows
private theorem box18909_15_gram117_left_eq : splitChild? row18909Orientation.signs box18909_15_gram117_run0 0 0 5 9 (56195342058047) false = box18909_15_gram117_left := by decide +kernel

private def box18909_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram117_run0 0 0 5 9 (56195342058047) true).map Grid.toRows)
private def box18909_15_gram117_right : Option (Grid 12) := box18909_15_gram117_rightRows.map Grid.ofRows
private theorem box18909_15_gram117_right_eq : splitChild? row18909Orientation.signs box18909_15_gram117_run0 0 0 5 9 (56195342058047) true = box18909_15_gram117_right := by decide +kernel

private def box18909_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram117_left.bind (run row18909Orientation.signs 30 0x615265326591639121303210219663956195619464536152653263913210619464932153639263909253605290515031321065932153549153916390))).map Grid.toRows)
private def box18909_15_gram118_run0 : Option (Grid 12) := box18909_15_gram118_run0Rows.map Grid.ofRows
private theorem box18909_15_gram118_run0_eq : (box18909_15_gram117_left.bind (run row18909Orientation.signs 30 0x615265326591639121303210219663956195619464536152653263913210619464932153639263909253605290515031321065932153549153916390)) = box18909_15_gram118_run0 := by decide +kernel

private theorem box18909_15_gram118_run : box18909_15_gram117_left.bind (run row18909Orientation.signs 30 0x615265326591639121303210219663956195619464536152653263913210619464932153639263909253605290515031321065932153549153916390) = box18909_15_gram118_run0 :=
  box18909_15_gram118_run0_eq

def box18909_15_gram118 : Tree 12 := .close 30 0x615265326591639121303210219663956195619464536152653263913210619464932153639263909253605290515031321065932153549153916390
private theorem box18909_15_gram118_checked : box18909_15_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram117_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram118_run (by decide +kernel)

private def box18909_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram117_right.bind (run row18909Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18909_15_gram119_run0 : Option (Grid 12) := box18909_15_gram119_run0Rows.map Grid.ofRows
private theorem box18909_15_gram119_run0_eq : (box18909_15_gram117_right.bind (run row18909Orientation.signs 1 0x6390)) = box18909_15_gram119_run0 := by decide +kernel

private theorem box18909_15_gram119_run : box18909_15_gram117_right.bind (run row18909Orientation.signs 1 0x6390) = box18909_15_gram119_run0 :=
  box18909_15_gram119_run0_eq

private def box18909_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram119_run0 0 0 1 9 (72468020410088) false).map Grid.toRows)
private def box18909_15_gram119_left : Option (Grid 12) := box18909_15_gram119_leftRows.map Grid.ofRows
private theorem box18909_15_gram119_left_eq : splitChild? row18909Orientation.signs box18909_15_gram119_run0 0 0 1 9 (72468020410088) false = box18909_15_gram119_left := by decide +kernel

private def box18909_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram119_run0 0 0 1 9 (72468020410088) true).map Grid.toRows)
private def box18909_15_gram119_right : Option (Grid 12) := box18909_15_gram119_rightRows.map Grid.ofRows
private theorem box18909_15_gram119_right_eq : splitChild? row18909Orientation.signs box18909_15_gram119_run0 0 0 1 9 (72468020410088) true = box18909_15_gram119_right := by decide +kernel

private def box18909_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram119_left.bind (run row18909Orientation.signs 32 0x619491626152653264326591639142312130321021966195619464539253615265326391639032906194649392536052905150316390659354915391439190519031))).map Grid.toRows)
private def box18909_15_gram120_run0 : Option (Grid 12) := box18909_15_gram120_run0Rows.map Grid.ofRows
private theorem box18909_15_gram120_run0_eq : (box18909_15_gram119_left.bind (run row18909Orientation.signs 32 0x619491626152653264326591639142312130321021966195619464539253615265326391639032906194649392536052905150316390659354915391439190519031)) = box18909_15_gram120_run0 := by decide +kernel

private def box18909_15_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram120_run0.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_15_gram120_run32 : Option (Grid 12) := box18909_15_gram120_run32Rows.map Grid.ofRows
private theorem box18909_15_gram120_run32_eq : (box18909_15_gram120_run0.bind (run row18909Orientation.signs 1 0x6194)) = box18909_15_gram120_run32 := by decide +kernel

private theorem box18909_15_gram120_run : box18909_15_gram119_left.bind (run row18909Orientation.signs 33 0x619491626152653264326591639142312130321021966195619464539253615265326391639032906194649392536052905150316390659354915391439190519031) = box18909_15_gram120_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x619491626152653264326591639142312130321021966195619464539253615265326391639032906194649392536052905150316390659354915391439190519031 box18909_15_gram120_run0_eq (box18909_15_gram120_run32_eq)

def box18909_15_gram120 : Tree 12 := .close 33 0x619491626152653264326591639142312130321021966195619464539253615265326391639032906194649392536052905150316390659354915391439190519031
private theorem box18909_15_gram120_checked : box18909_15_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram119_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram120_run (by decide +kernel)

private def box18909_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram119_right.bind (run row18909Orientation.signs 21 0x916565946194645365326391639032106194645321536052653250316390639565935491539143919051))).map Grid.toRows)
private def box18909_15_gram121_run0 : Option (Grid 12) := box18909_15_gram121_run0Rows.map Grid.ofRows
private theorem box18909_15_gram121_run0_eq : (box18909_15_gram119_right.bind (run row18909Orientation.signs 21 0x916565946194645365326391639032106194645321536052653250316390639565935491539143919051)) = box18909_15_gram121_run0 := by decide +kernel

private theorem box18909_15_gram121_run : box18909_15_gram119_right.bind (run row18909Orientation.signs 21 0x916565946194645365326391639032106194645321536052653250316390639565935491539143919051) = box18909_15_gram121_run0 :=
  box18909_15_gram121_run0_eq

def box18909_15_gram121 : Tree 12 := .close 21 0x916565946194645365326391639032106194645321536052653250316390639565935491539143919051
private theorem box18909_15_gram121_checked : box18909_15_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram119_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram121_run (by decide +kernel)

def box18909_15_gram119 : Tree 12 := .split 1 0x6390 1 9 (72468020410088) box18909_15_gram120 box18909_15_gram121
private theorem box18909_15_gram119_checked : box18909_15_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram119_run box18909_15_gram119_left_eq box18909_15_gram119_right_eq box18909_15_gram120_checked box18909_15_gram121_checked

def box18909_15_gram117 : Tree 12 := .split 1 0x4391 5 9 (56195342058047) box18909_15_gram118 box18909_15_gram119
private theorem box18909_15_gram117_checked : box18909_15_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram115_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram117_run box18909_15_gram117_left_eq box18909_15_gram117_right_eq box18909_15_gram118_checked box18909_15_gram119_checked

def box18909_15_gram115 : Tree 12 := .split 3 0x435154919051 3 9 (-84258631829563) box18909_15_gram116 box18909_15_gram117
private theorem box18909_15_gram115_checked : box18909_15_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram115_run box18909_15_gram115_left_eq box18909_15_gram115_right_eq box18909_15_gram116_checked box18909_15_gram117_checked

def box18909_15_gram95 : Tree 12 := .split 0 0x0 1 9 (58270804257926) box18909_15_gram96 box18909_15_gram115
theorem box18909_15_gram95_checked : box18909_15_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram95_run box18909_15_gram95_left_eq box18909_15_gram95_right_eq box18909_15_gram96_checked box18909_15_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
