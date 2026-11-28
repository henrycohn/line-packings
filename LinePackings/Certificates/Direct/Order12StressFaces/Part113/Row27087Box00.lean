module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27087_0_start : Option (Grid 12) := box27087_0_startRows.map Grid.ofRows
private theorem box27087_0_start_eq : (some (angleStart row27087Pattern row27087Cuts (203787883138514, 204157319045446))) = box27087_0_start := by decide +kernel

private def box27087_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_start.bind (run row27087Orientation.signs 7 0xa25332102150a043615290415021))).map Grid.toRows)
private def box27087_0_gram0_run0 : Option (Grid 12) := box27087_0_gram0_run0Rows.map Grid.ofRows
private theorem box27087_0_gram0_run0_eq : (box27087_0_start.bind (run row27087Orientation.signs 7 0xa25332102150a043615290415021)) = box27087_0_gram0_run0 := by decide +kernel

private theorem box27087_0_gram0_run : box27087_0_start.bind (run row27087Orientation.signs 7 0xa25332102150a043615290415021) = box27087_0_gram0_run0 :=
  box27087_0_gram0_run0_eq

private def box27087_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram0_run0 0 0 0 7 (108883598559678) false).map Grid.toRows)
private def box27087_0_gram0_left : Option (Grid 12) := box27087_0_gram0_leftRows.map Grid.ofRows
private theorem box27087_0_gram0_left_eq : splitChild? row27087Orientation.signs box27087_0_gram0_run0 0 0 0 7 (108883598559678) false = box27087_0_gram0_left := by decide +kernel

private def box27087_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram0_run0 0 0 0 7 (108883598559678) true).map Grid.toRows)
private def box27087_0_gram0_right : Option (Grid 12) := box27087_0_gram0_rightRows.map Grid.ofRows
private theorem box27087_0_gram0_right_eq : splitChild? row27087Orientation.signs box27087_0_gram0_run0 0 0 0 7 (108883598559678) true = box27087_0_gram0_right := by decide +kernel

private theorem box27087_0_gram1_run : box27087_0_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_0_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_0_gram0_left

private def box27087_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram0_left 0 0 3 7 (94218575330035) false).map Grid.toRows)
private def box27087_0_gram1_left : Option (Grid 12) := box27087_0_gram1_leftRows.map Grid.ofRows
private theorem box27087_0_gram1_left_eq : splitChild? row27087Orientation.signs box27087_0_gram0_left 0 0 3 7 (94218575330035) false = box27087_0_gram1_left := by decide +kernel

private def box27087_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram0_left 0 0 3 7 (94218575330035) true).map Grid.toRows)
private def box27087_0_gram1_right : Option (Grid 12) := box27087_0_gram1_rightRows.map Grid.ofRows
private theorem box27087_0_gram1_right_eq : splitChild? row27087Orientation.signs box27087_0_gram0_left 0 0 3 7 (94218575330035) true = box27087_0_gram1_right := by decide +kernel

private def box27087_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram1_left.bind (run row27087Orientation.signs 7 0x52a3a573532121303210213032a7))).map Grid.toRows)
private def box27087_0_gram2_run0 : Option (Grid 12) := box27087_0_gram2_run0Rows.map Grid.ofRows
private theorem box27087_0_gram2_run0_eq : (box27087_0_gram1_left.bind (run row27087Orientation.signs 7 0x52a3a573532121303210213032a7)) = box27087_0_gram2_run0 := by decide +kernel

private theorem box27087_0_gram2_run : box27087_0_gram1_left.bind (run row27087Orientation.signs 7 0x52a3a573532121303210213032a7) = box27087_0_gram2_run0 :=
  box27087_0_gram2_run0_eq

def box27087_0_gram2 : Tree 12 := .close 7 0x52a3a573532121303210213032a7
private theorem box27087_0_gram2_checked : box27087_0_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27087_0_gram2_run (by decide +kernel)

private def box27087_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram1_right.bind (run row27087Orientation.signs 21 0x213032103270213070323270321070322130321021303210327070322130321021303210213032707430))).map Grid.toRows)
private def box27087_0_gram3_run0 : Option (Grid 12) := box27087_0_gram3_run0Rows.map Grid.ofRows
private theorem box27087_0_gram3_run0_eq : (box27087_0_gram1_right.bind (run row27087Orientation.signs 21 0x213032103270213070323270321070322130321021303210327070322130321021303210213032707430)) = box27087_0_gram3_run0 := by decide +kernel

private theorem box27087_0_gram3_run : box27087_0_gram1_right.bind (run row27087Orientation.signs 21 0x213032103270213070323270321070322130321021303210327070322130321021303210213032707430) = box27087_0_gram3_run0 :=
  box27087_0_gram3_run0_eq

private def box27087_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram3_run0 0 0 0 7 (69515192972228) false).map Grid.toRows)
private def box27087_0_gram3_left : Option (Grid 12) := box27087_0_gram3_leftRows.map Grid.ofRows
private theorem box27087_0_gram3_left_eq : splitChild? row27087Orientation.signs box27087_0_gram3_run0 0 0 0 7 (69515192972228) false = box27087_0_gram3_left := by decide +kernel

private def box27087_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram3_run0 0 0 0 7 (69515192972228) true).map Grid.toRows)
private def box27087_0_gram3_right : Option (Grid 12) := box27087_0_gram3_rightRows.map Grid.ofRows
private theorem box27087_0_gram3_right_eq : splitChild? row27087Orientation.signs box27087_0_gram3_run0 0 0 0 7 (69515192972228) true = box27087_0_gram3_right := by decide +kernel

private def box27087_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram3_left.bind (run row27087Orientation.signs 9 0x732032102130321032a73270213073203210))).map Grid.toRows)
private def box27087_0_gram4_run0 : Option (Grid 12) := box27087_0_gram4_run0Rows.map Grid.ofRows
private theorem box27087_0_gram4_run0_eq : (box27087_0_gram3_left.bind (run row27087Orientation.signs 9 0x732032102130321032a73270213073203210)) = box27087_0_gram4_run0 := by decide +kernel

private theorem box27087_0_gram4_run : box27087_0_gram3_left.bind (run row27087Orientation.signs 9 0x732032102130321032a73270213073203210) = box27087_0_gram4_run0 :=
  box27087_0_gram4_run0_eq

def box27087_0_gram4 : Tree 12 := .close 9 0x732032102130321032a73270213073203210
private theorem box27087_0_gram4_checked : box27087_0_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box27087_0_gram4_run (by decide +kernel)

private def box27087_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram3_right.bind (run row27087Orientation.signs 32 0x3240321042a6645264717621542142302130321065a361a376a263525321a54032402140321065a3a2534231532154a0a540214063205410321060524231502171402140321042a750a34231532174a0a340a1402140a5304230321042a7a041423174a04230a1302130a0723270))).map Grid.toRows)
private def box27087_0_gram5_run0 : Option (Grid 12) := box27087_0_gram5_run0Rows.map Grid.ofRows
private theorem box27087_0_gram5_run0_eq : (box27087_0_gram3_right.bind (run row27087Orientation.signs 32 0x3240321042a6645264717621542142302130321065a361a376a263525321a54032402140321065a3a2534231532154a0a540214063205410321060524231502171402140321042a750a34231532174a0a340a1402140a5304230321042a7a041423174a04230a1302130a0723270)) = box27087_0_gram5_run0 := by decide +kernel

private def box27087_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram5_run0.bind (run row27087Orientation.signs 23 0x3240321042a6645264717621542142302130321065a361a376a263525321a54032402140321065a3a25342315321))).map Grid.toRows)
private def box27087_0_gram5_run32 : Option (Grid 12) := box27087_0_gram5_run32Rows.map Grid.ofRows
private theorem box27087_0_gram5_run32_eq : (box27087_0_gram5_run0.bind (run row27087Orientation.signs 23 0x3240321042a6645264717621542142302130321065a361a376a263525321a54032402140321065a3a25342315321)) = box27087_0_gram5_run32 := by decide +kernel

private theorem box27087_0_gram5_run : box27087_0_gram3_right.bind (run row27087Orientation.signs 55 0x3240321042a6645264717621542142302130321065a361a376a263525321a54032402140321065a3a2534231532154a0a540214063205410321060524231502171402140321042a750a34231532174a0a340a1402140a5304230321042a7a041423174a04230a1302130a0723270) = box27087_0_gram5_run32 :=
  run_from_eq row27087Orientation.signs 32 23 0x3240321042a6645264717621542142302130321065a361a376a263525321a54032402140321065a3a2534231532154a0a540214063205410321060524231502171402140321042a750a34231532174a0a340a1402140a5304230321042a7a041423174a04230a1302130a0723270 box27087_0_gram5_run0_eq (box27087_0_gram5_run32_eq)

def box27087_0_gram5 : Tree 12 := .close 55 0x3240321042a6645264717621542142302130321065a361a376a263525321a54032402140321065a3a2534231532154a0a540214063205410321060524231502171402140321042a750a34231532174a0a340a1402140a5304230321042a7a041423174a04230a1302130a0723270
private theorem box27087_0_gram5_checked : box27087_0_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box27087_0_gram5_run (by decide +kernel)

def box27087_0_gram3 : Tree 12 := .split 21 0x213032103270213070323270321070322130321021303210327070322130321021303210213032707430 0 7 (69515192972228) box27087_0_gram4 box27087_0_gram5
private theorem box27087_0_gram3_checked : box27087_0_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_0_gram3_run box27087_0_gram3_left_eq box27087_0_gram3_right_eq box27087_0_gram4_checked box27087_0_gram5_checked

def box27087_0_gram1 : Tree 12 := .split 0 0x0 3 7 (94218575330035) box27087_0_gram2 box27087_0_gram3
private theorem box27087_0_gram1_checked : box27087_0_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_0_gram1_run box27087_0_gram1_left_eq box27087_0_gram1_right_eq box27087_0_gram2_checked box27087_0_gram3_checked

private def box27087_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram0_right.bind (run row27087Orientation.signs 3 0x974080a3a072))).map Grid.toRows)
private def box27087_0_gram6_run0 : Option (Grid 12) := box27087_0_gram6_run0Rows.map Grid.ofRows
private theorem box27087_0_gram6_run0_eq : (box27087_0_gram0_right.bind (run row27087Orientation.signs 3 0x974080a3a072)) = box27087_0_gram6_run0 := by decide +kernel

private theorem box27087_0_gram6_run : box27087_0_gram0_right.bind (run row27087Orientation.signs 3 0x974080a3a072) = box27087_0_gram6_run0 :=
  box27087_0_gram6_run0_eq

private def box27087_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram6_run0 0 0 3 7 (108883598559678) false).map Grid.toRows)
private def box27087_0_gram6_left : Option (Grid 12) := box27087_0_gram6_leftRows.map Grid.ofRows
private theorem box27087_0_gram6_left_eq : splitChild? row27087Orientation.signs box27087_0_gram6_run0 0 0 3 7 (108883598559678) false = box27087_0_gram6_left := by decide +kernel

private def box27087_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram6_run0 0 0 3 7 (108883598559678) true).map Grid.toRows)
private def box27087_0_gram6_right : Option (Grid 12) := box27087_0_gram6_rightRows.map Grid.ofRows
private theorem box27087_0_gram6_right_eq : splitChild? row27087Orientation.signs box27087_0_gram6_run0 0 0 3 7 (108883598559678) true = box27087_0_gram6_right := by decide +kernel

private def box27087_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram6_left.bind (run row27087Orientation.signs 12 0x732032a7a253738032707083804384a080a3a07270838073))).map Grid.toRows)
private def box27087_0_gram7_run0 : Option (Grid 12) := box27087_0_gram7_run0Rows.map Grid.ofRows
private theorem box27087_0_gram7_run0_eq : (box27087_0_gram6_left.bind (run row27087Orientation.signs 12 0x732032a7a253738032707083804384a080a3a07270838073)) = box27087_0_gram7_run0 := by decide +kernel

private theorem box27087_0_gram7_run : box27087_0_gram6_left.bind (run row27087Orientation.signs 12 0x732032a7a253738032707083804384a080a3a07270838073) = box27087_0_gram7_run0 :=
  box27087_0_gram7_run0_eq

def box27087_0_gram7 : Tree 12 := .close 12 0x732032a7a253738032707083804384a080a3a07270838073
private theorem box27087_0_gram7_checked : box27087_0_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27087_0_gram7_run (by decide +kernel)

private def box27087_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram6_right.bind (run row27087Orientation.signs 5 0xa2537091a57397817130))).map Grid.toRows)
private def box27087_0_gram8_run0 : Option (Grid 12) := box27087_0_gram8_run0Rows.map Grid.ofRows
private theorem box27087_0_gram8_run0_eq : (box27087_0_gram6_right.bind (run row27087Orientation.signs 5 0xa2537091a57397817130)) = box27087_0_gram8_run0 := by decide +kernel

private theorem box27087_0_gram8_run : box27087_0_gram6_right.bind (run row27087Orientation.signs 5 0xa2537091a57397817130) = box27087_0_gram8_run0 :=
  box27087_0_gram8_run0_eq

private def box27087_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram8_run0 0 0 0 7 (153567413576816) false).map Grid.toRows)
private def box27087_0_gram8_left : Option (Grid 12) := box27087_0_gram8_leftRows.map Grid.ofRows
private theorem box27087_0_gram8_left_eq : splitChild? row27087Orientation.signs box27087_0_gram8_run0 0 0 0 7 (153567413576816) false = box27087_0_gram8_left := by decide +kernel

private def box27087_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram8_run0 0 0 0 7 (153567413576816) true).map Grid.toRows)
private def box27087_0_gram8_right : Option (Grid 12) := box27087_0_gram8_rightRows.map Grid.ofRows
private theorem box27087_0_gram8_right_eq : splitChild? row27087Orientation.signs box27087_0_gram8_run0 0 0 0 7 (153567413576816) true = box27087_0_gram8_right := by decide +kernel

private def box27087_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram8_left.bind (run row27087Orientation.signs 18 0x218061a871a4a0728620a25360528270a140a1303210928780a350a3a072218082707430))).map Grid.toRows)
private def box27087_0_gram9_run0 : Option (Grid 12) := box27087_0_gram9_run0Rows.map Grid.ofRows
private theorem box27087_0_gram9_run0_eq : (box27087_0_gram8_left.bind (run row27087Orientation.signs 18 0x218061a871a4a0728620a25360528270a140a1303210928780a350a3a072218082707430)) = box27087_0_gram9_run0 := by decide +kernel

private theorem box27087_0_gram9_run : box27087_0_gram8_left.bind (run row27087Orientation.signs 18 0x218061a871a4a0728620a25360528270a140a1303210928780a350a3a072218082707430) = box27087_0_gram9_run0 :=
  box27087_0_gram9_run0_eq

private def box27087_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram9_run0 0 0 3 7 (147401049808809) false).map Grid.toRows)
private def box27087_0_gram9_left : Option (Grid 12) := box27087_0_gram9_leftRows.map Grid.ofRows
private theorem box27087_0_gram9_left_eq : splitChild? row27087Orientation.signs box27087_0_gram9_run0 0 0 3 7 (147401049808809) false = box27087_0_gram9_left := by decide +kernel

private def box27087_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram9_run0 0 0 3 7 (147401049808809) true).map Grid.toRows)
private def box27087_0_gram9_right : Option (Grid 12) := box27087_0_gram9_rightRows.map Grid.ofRows
private theorem box27087_0_gram9_right_eq : splitChild? row27087Orientation.signs box27087_0_gram9_run0 0 0 3 7 (147401049808809) true = box27087_0_gram9_right := by decide +kernel

private def box27087_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram9_left.bind (run row27087Orientation.signs 4 0x804384a0a340a140))).map Grid.toRows)
private def box27087_0_gram10_run0 : Option (Grid 12) := box27087_0_gram10_run0Rows.map Grid.ofRows
private theorem box27087_0_gram10_run0_eq : (box27087_0_gram9_left.bind (run row27087Orientation.signs 4 0x804384a0a340a140)) = box27087_0_gram10_run0 := by decide +kernel

private theorem box27087_0_gram10_run : box27087_0_gram9_left.bind (run row27087Orientation.signs 4 0x804384a0a340a140) = box27087_0_gram10_run0 :=
  box27087_0_gram10_run0_eq

private def box27087_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram10_run0 0 0 0 7 (131225506068247) false).map Grid.toRows)
private def box27087_0_gram10_left : Option (Grid 12) := box27087_0_gram10_leftRows.map Grid.ofRows
private theorem box27087_0_gram10_left_eq : splitChild? row27087Orientation.signs box27087_0_gram10_run0 0 0 0 7 (131225506068247) false = box27087_0_gram10_left := by decide +kernel

private def box27087_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_0_gram10_run0 0 0 0 7 (131225506068247) true).map Grid.toRows)
private def box27087_0_gram10_right : Option (Grid 12) := box27087_0_gram10_rightRows.map Grid.ofRows
private theorem box27087_0_gram10_right_eq : splitChild? row27087Orientation.signs box27087_0_gram10_run0 0 0 0 7 (131225506068247) true = box27087_0_gram10_right := by decide +kernel

private def box27087_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram10_left.bind (run row27087Orientation.signs 32 0x746276919781762174a042706450714061a842a771a49174507465a350a3a253814376a263726072605276919781a041532174a054a0218084708270a540a340a14071408620541061a85087a17480a350a3a25381438672a0726352532174a021808470827032707130))).map Grid.toRows)
private def box27087_0_gram11_run0 : Option (Grid 12) := box27087_0_gram11_run0Rows.map Grid.ofRows
private theorem box27087_0_gram11_run0_eq : (box27087_0_gram10_left.bind (run row27087Orientation.signs 32 0x746276919781762174a042706450714061a842a771a49174507465a350a3a253814376a263726072605276919781a041532174a054a0218084708270a540a340a14071408620541061a85087a17480a350a3a25381438672a0726352532174a021808470827032707130)) = box27087_0_gram11_run0 := by decide +kernel

private def box27087_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram11_run0.bind (run row27087Orientation.signs 21 0x746276919781762174a042706450714061a842a771a49174507465a350a3a253814376a2637260726052))).map Grid.toRows)
private def box27087_0_gram11_run32 : Option (Grid 12) := box27087_0_gram11_run32Rows.map Grid.ofRows
private theorem box27087_0_gram11_run32_eq : (box27087_0_gram11_run0.bind (run row27087Orientation.signs 21 0x746276919781762174a042706450714061a842a771a49174507465a350a3a253814376a2637260726052)) = box27087_0_gram11_run32 := by decide +kernel

private theorem box27087_0_gram11_run : box27087_0_gram10_left.bind (run row27087Orientation.signs 53 0x746276919781762174a042706450714061a842a771a49174507465a350a3a253814376a263726072605276919781a041532174a054a0218084708270a540a340a14071408620541061a85087a17480a350a3a25381438672a0726352532174a021808470827032707130) = box27087_0_gram11_run32 :=
  run_from_eq row27087Orientation.signs 32 21 0x746276919781762174a042706450714061a842a771a49174507465a350a3a253814376a263726072605276919781a041532174a054a0218084708270a540a340a14071408620541061a85087a17480a350a3a25381438672a0726352532174a021808470827032707130 box27087_0_gram11_run0_eq (box27087_0_gram11_run32_eq)

def box27087_0_gram11 : Tree 12 := .close 53 0x746276919781762174a042706450714061a842a771a49174507465a350a3a253814376a263726072605276919781a041532174a054a0218084708270a540a340a14071408620541061a85087a17480a350a3a25381438672a0726352532174a021808470827032707130
private theorem box27087_0_gram11_checked : box27087_0_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27087_0_gram11_run (by decide +kernel)

private def box27087_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram10_right.bind (run row27087Orientation.signs 8 0x108771a4a174804374a0847074307130))).map Grid.toRows)
private def box27087_0_gram12_run0 : Option (Grid 12) := box27087_0_gram12_run0Rows.map Grid.ofRows
private theorem box27087_0_gram12_run0_eq : (box27087_0_gram10_right.bind (run row27087Orientation.signs 8 0x108771a4a174804374a0847074307130)) = box27087_0_gram12_run0 := by decide +kernel

private theorem box27087_0_gram12_run : box27087_0_gram10_right.bind (run row27087Orientation.signs 8 0x108771a4a174804374a0847074307130) = box27087_0_gram12_run0 :=
  box27087_0_gram12_run0_eq

def box27087_0_gram12 : Tree 12 := .close 8 0x108771a4a174804374a0847074307130
private theorem box27087_0_gram12_checked : box27087_0_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27087_0_gram12_run (by decide +kernel)

def box27087_0_gram10 : Tree 12 := .split 4 0x804384a0a340a140 0 7 (131225506068247) box27087_0_gram11 box27087_0_gram12
private theorem box27087_0_gram10_checked : box27087_0_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box27087_0_gram10_run box27087_0_gram10_left_eq box27087_0_gram10_right_eq box27087_0_gram11_checked box27087_0_gram12_checked

private def box27087_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram9_right.bind (run row27087Orientation.signs 32 0x9271926196219650213061a792b632756175b26595749174907465a37483a573547352737653637253726072635276919781928182713271734184a0a34071303210))).map Grid.toRows)
private def box27087_0_gram13_run0 : Option (Grid 12) := box27087_0_gram13_run0Rows.map Grid.ofRows
private theorem box27087_0_gram13_run0_eq : (box27087_0_gram9_right.bind (run row27087Orientation.signs 32 0x9271926196219650213061a792b632756175b26595749174907465a37483a573547352737653637253726072635276919781928182713271734184a0a34071303210)) = box27087_0_gram13_run0 := by decide +kernel

private def box27087_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram13_run0.bind (run row27087Orientation.signs 1 0x9271))).map Grid.toRows)
private def box27087_0_gram13_run32 : Option (Grid 12) := box27087_0_gram13_run32Rows.map Grid.ofRows
private theorem box27087_0_gram13_run32_eq : (box27087_0_gram13_run0.bind (run row27087Orientation.signs 1 0x9271)) = box27087_0_gram13_run32 := by decide +kernel

private theorem box27087_0_gram13_run : box27087_0_gram9_right.bind (run row27087Orientation.signs 33 0x9271926196219650213061a792b632756175b26595749174907465a37483a573547352737653637253726072635276919781928182713271734184a0a34071303210) = box27087_0_gram13_run32 :=
  run_from_eq row27087Orientation.signs 32 1 0x9271926196219650213061a792b632756175b26595749174907465a37483a573547352737653637253726072635276919781928182713271734184a0a34071303210 box27087_0_gram13_run0_eq (box27087_0_gram13_run32_eq)

def box27087_0_gram13 : Tree 12 := .close 33 0x9271926196219650213061a792b632756175b26595749174907465a37483a573547352737653637253726072635276919781928182713271734184a0a34071303210
private theorem box27087_0_gram13_checked : box27087_0_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27087_0_gram13_run (by decide +kernel)

def box27087_0_gram9 : Tree 12 := .split 18 0x218061a871a4a0728620a25360528270a140a1303210928780a350a3a072218082707430 3 7 (147401049808809) box27087_0_gram10 box27087_0_gram13
private theorem box27087_0_gram9_checked : box27087_0_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box27087_0_gram9_run box27087_0_gram9_left_eq box27087_0_gram9_right_eq box27087_0_gram10_checked box27087_0_gram13_checked

private def box27087_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_0_gram8_right.bind (run row27087Orientation.signs 27 0x3240423032a842a782a37483a2538271423184a0218082703250a530741080a34283a053a07250727091978180718270327071307310))).map Grid.toRows)
private def box27087_0_gram14_run0 : Option (Grid 12) := box27087_0_gram14_run0Rows.map Grid.ofRows
private theorem box27087_0_gram14_run0_eq : (box27087_0_gram8_right.bind (run row27087Orientation.signs 27 0x3240423032a842a782a37483a2538271423184a0218082703250a530741080a34283a053a07250727091978180718270327071307310)) = box27087_0_gram14_run0 := by decide +kernel

private theorem box27087_0_gram14_run : box27087_0_gram8_right.bind (run row27087Orientation.signs 27 0x3240423032a842a782a37483a2538271423184a0218082703250a530741080a34283a053a07250727091978180718270327071307310) = box27087_0_gram14_run0 :=
  box27087_0_gram14_run0_eq

def box27087_0_gram14 : Tree 12 := .close 27 0x3240423032a842a782a37483a2538271423184a0218082703250a530741080a34283a053a07250727091978180718270327071307310
private theorem box27087_0_gram14_checked : box27087_0_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box27087_0_gram14_run (by decide +kernel)

def box27087_0_gram8 : Tree 12 := .split 5 0xa2537091a57397817130 0 7 (153567413576816) box27087_0_gram9 box27087_0_gram14
private theorem box27087_0_gram8_checked : box27087_0_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27087_0_gram8_run box27087_0_gram8_left_eq box27087_0_gram8_right_eq box27087_0_gram9_checked box27087_0_gram14_checked

def box27087_0_gram6 : Tree 12 := .split 3 0x974080a3a072 3 7 (108883598559678) box27087_0_gram7 box27087_0_gram8
private theorem box27087_0_gram6_checked : box27087_0_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_0_gram6_run box27087_0_gram6_left_eq box27087_0_gram6_right_eq box27087_0_gram7_checked box27087_0_gram8_checked

def box27087_0_gram0 : Tree 12 := .split 7 0xa25332102150a043615290415021 0 7 (108883598559678) box27087_0_gram1 box27087_0_gram6
private theorem box27087_0_gram0_checked : box27087_0_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_0_start = true :=
  Tree.checkToFrom_split_eq box27087_0_gram0_run box27087_0_gram0_left_eq box27087_0_gram0_right_eq box27087_0_gram1_checked box27087_0_gram6_checked

def box27087_0 : CoherenceTree 12 := .box box27087_0_gram0

theorem box27087_0_checked : box27087_0.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27087_0_gram0)
    box27087_0_start_eq box27087_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
