module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

/-! # Gram checks for row 27679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_12_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram198_right.bind (run row27679Orientation.signs 2 0xb7417341))).map Grid.toRows)
private def box27679_12_gram234_run0 : Option (Grid 12) := box27679_12_gram234_run0Rows.map Grid.ofRows
private theorem box27679_12_gram234_run0_eq : (box27679_12_gram198_right.bind (run row27679Orientation.signs 2 0xb7417341)) = box27679_12_gram234_run0 := by decide +kernel

private theorem box27679_12_gram234_run : box27679_12_gram198_right.bind (run row27679Orientation.signs 2 0xb7417341) = box27679_12_gram234_run0 :=
  box27679_12_gram234_run0_eq

private def box27679_12_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram234_run0 0 0 3 4 (155605910976610) false).map Grid.toRows)
private def box27679_12_gram234_left : Option (Grid 12) := box27679_12_gram234_leftRows.map Grid.ofRows
private theorem box27679_12_gram234_left_eq : splitChild? row27679Orientation.signs box27679_12_gram234_run0 0 0 3 4 (155605910976610) false = box27679_12_gram234_left := by decide +kernel

private def box27679_12_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram234_run0 0 0 3 4 (155605910976610) true).map Grid.toRows)
private def box27679_12_gram234_right : Option (Grid 12) := box27679_12_gram234_rightRows.map Grid.ofRows
private theorem box27679_12_gram234_right_eq : splitChild? row27679Orientation.signs box27679_12_gram234_run0 0 0 3 4 (155605910976610) true = box27679_12_gram234_right := by decide +kernel

private theorem box27679_12_gram235_run : box27679_12_gram234_left.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram234_left :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram234_left

private def box27679_12_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram234_left 0 0 1 7 (-70971604988718) false).map Grid.toRows)
private def box27679_12_gram235_left : Option (Grid 12) := box27679_12_gram235_leftRows.map Grid.ofRows
private theorem box27679_12_gram235_left_eq : splitChild? row27679Orientation.signs box27679_12_gram234_left 0 0 1 7 (-70971604988718) false = box27679_12_gram235_left := by decide +kernel

private def box27679_12_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram234_left 0 0 1 7 (-70971604988718) true).map Grid.toRows)
private def box27679_12_gram235_right : Option (Grid 12) := box27679_12_gram235_rightRows.map Grid.ofRows
private theorem box27679_12_gram235_right_eq : splitChild? row27679Orientation.signs box27679_12_gram234_left 0 0 1 7 (-70971604988718) true = box27679_12_gram235_right := by decide +kernel

private def box27679_12_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram235_left.bind (run row27679Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27679_12_gram236_run0 : Option (Grid 12) := box27679_12_gram236_run0Rows.map Grid.ofRows
private theorem box27679_12_gram236_run0_eq : (box27679_12_gram235_left.bind (run row27679Orientation.signs 1 0x7031)) = box27679_12_gram236_run0 := by decide +kernel

private theorem box27679_12_gram236_run : box27679_12_gram235_left.bind (run row27679Orientation.signs 1 0x7031) = box27679_12_gram236_run0 :=
  box27679_12_gram236_run0_eq

private def box27679_12_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram236_run0 0 0 3 4 (150798470392181) false).map Grid.toRows)
private def box27679_12_gram236_left : Option (Grid 12) := box27679_12_gram236_leftRows.map Grid.ofRows
private theorem box27679_12_gram236_left_eq : splitChild? row27679Orientation.signs box27679_12_gram236_run0 0 0 3 4 (150798470392181) false = box27679_12_gram236_left := by decide +kernel

private def box27679_12_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram236_run0 0 0 3 4 (150798470392181) true).map Grid.toRows)
private def box27679_12_gram236_right : Option (Grid 12) := box27679_12_gram236_rightRows.map Grid.ofRows
private theorem box27679_12_gram236_right_eq : splitChild? row27679Orientation.signs box27679_12_gram236_run0 0 0 3 4 (150798470392181) true = box27679_12_gram236_right := by decide +kernel

private def box27679_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram236_left.bind (run row27679Orientation.signs 19 0x85bab57175a3a387b781a897a397b184987197413270b1938193984391439043734170414031))).map Grid.toRows)
private def box27679_12_gram237_run0 : Option (Grid 12) := box27679_12_gram237_run0Rows.map Grid.ofRows
private theorem box27679_12_gram237_run0_eq : (box27679_12_gram236_left.bind (run row27679Orientation.signs 19 0x85bab57175a3a387b781a897a397b184987197413270b1938193984391439043734170414031)) = box27679_12_gram237_run0 := by decide +kernel

private theorem box27679_12_gram237_run : box27679_12_gram236_left.bind (run row27679Orientation.signs 19 0x85bab57175a3a387b781a897a397b184987197413270b1938193984391439043734170414031) = box27679_12_gram237_run0 :=
  box27679_12_gram237_run0_eq

private def box27679_12_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram237_run0 0 0 1 7 (-75409949339144) false).map Grid.toRows)
private def box27679_12_gram237_left : Option (Grid 12) := box27679_12_gram237_leftRows.map Grid.ofRows
private theorem box27679_12_gram237_left_eq : splitChild? row27679Orientation.signs box27679_12_gram237_run0 0 0 1 7 (-75409949339144) false = box27679_12_gram237_left := by decide +kernel

private def box27679_12_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram237_run0 0 0 1 7 (-75409949339144) true).map Grid.toRows)
private def box27679_12_gram237_right : Option (Grid 12) := box27679_12_gram237_rightRows.map Grid.ofRows
private theorem box27679_12_gram237_right_eq : splitChild? row27679Orientation.signs box27679_12_gram237_run0 0 0 1 7 (-75409949339144) true = box27679_12_gram237_right := by decide +kernel

private def box27679_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram237_left.bind (run row27679Orientation.signs 32 0x97627691927197617621619761a521a57695a17575a3a673a273a352957153715341a2877596529675a382735273a8719571547182618621927086b96197a387a18761a5a16575a39873b673a67321737632b781a871987153413270a397a1976197a387a187a895b184a97381737632987195718571847154718271974173417041))).map Grid.toRows)
private def box27679_12_gram238_run0 : Option (Grid 12) := box27679_12_gram238_run0Rows.map Grid.ofRows
private theorem box27679_12_gram238_run0_eq : (box27679_12_gram237_left.bind (run row27679Orientation.signs 32 0x97627691927197617621619761a521a57695a17575a3a673a273a352957153715341a2877596529675a382735273a8719571547182618621927086b96197a387a18761a5a16575a39873b673a67321737632b781a871987153413270a397a1976197a387a187a895b184a97381737632987195718571847154718271974173417041)) = box27679_12_gram238_run0 := by decide +kernel

private def box27679_12_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram238_run0.bind (run row27679Orientation.signs 32 0x97627691927197617621619761a521a57695a17575a3a673a273a352957153715341a2877596529675a382735273a8719571547182618621927086b96197a387a187))).map Grid.toRows)
private def box27679_12_gram238_run32 : Option (Grid 12) := box27679_12_gram238_run32Rows.map Grid.ofRows
private theorem box27679_12_gram238_run32_eq : (box27679_12_gram238_run0.bind (run row27679Orientation.signs 32 0x97627691927197617621619761a521a57695a17575a3a673a273a352957153715341a2877596529675a382735273a8719571547182618621927086b96197a387a187)) = box27679_12_gram238_run32 := by decide +kernel

private def box27679_12_gram238_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram238_run32.bind (run row27679Orientation.signs 1 0x9762))).map Grid.toRows)
private def box27679_12_gram238_run64 : Option (Grid 12) := box27679_12_gram238_run64Rows.map Grid.ofRows
private theorem box27679_12_gram238_run64_eq : (box27679_12_gram238_run32.bind (run row27679Orientation.signs 1 0x9762)) = box27679_12_gram238_run64 := by decide +kernel

private theorem box27679_12_gram238_run : box27679_12_gram237_left.bind (run row27679Orientation.signs 65 0x97627691927197617621619761a521a57695a17575a3a673a273a352957153715341a2877596529675a382735273a8719571547182618621927086b96197a387a18761a5a16575a39873b673a67321737632b781a871987153413270a397a1976197a387a187a895b184a97381737632987195718571847154718271974173417041) = box27679_12_gram238_run64 :=
  run_from_eq row27679Orientation.signs 32 33 0x97627691927197617621619761a521a57695a17575a3a673a273a352957153715341a2877596529675a382735273a8719571547182618621927086b96197a387a18761a5a16575a39873b673a67321737632b781a871987153413270a397a1976197a387a187a895b184a97381737632987195718571847154718271974173417041 box27679_12_gram238_run0_eq (run_from_eq row27679Orientation.signs 32 1 0x97627691927197617621619761a521a57695a17575a3a673a273a352957153715341a2877596529675a382735273a8719571547182618621927086b96197a387a187 box27679_12_gram238_run32_eq (box27679_12_gram238_run64_eq))

def box27679_12_gram238 : Tree 12 := .close 65 0x97627691927197617621619761a521a57695a17575a3a673a273a352957153715341a2877596529675a382735273a8719571547182618621927086b96197a387a18761a5a16575a39873b673a67321737632b781a871987153413270a397a1976197a387a187a895b184a97381737632987195718571847154718271974173417041
private theorem box27679_12_gram238_checked : box27679_12_gram238.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram237_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram238_run (by decide +kernel)

private def box27679_12_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram237_right.bind (run row27679Orientation.signs 32 0x10969176907661a5a6759765609475a360727062a3527691609195716471537197615341643160b9619775965296957661a5b684b08475a3a673a273527376328671957164715471a371327086b9a387a1876175a16575a3a6737632a8719871b671847153417031b49092703270a397a1976197a387a895b083a973a1738173807376329871957185715471974173417041))).map Grid.toRows)
private def box27679_12_gram239_run0 : Option (Grid 12) := box27679_12_gram239_run0Rows.map Grid.ofRows
private theorem box27679_12_gram239_run0_eq : (box27679_12_gram237_right.bind (run row27679Orientation.signs 32 0x10969176907661a5a6759765609475a360727062a3527691609195716471537197615341643160b9619775965296957661a5b684b08475a3a673a273527376328671957164715471a371327086b9a387a1876175a16575a3a6737632a8719871b671847153417031b49092703270a397a1976197a387a895b083a973a1738173807376329871957185715471974173417041)) = box27679_12_gram239_run0 := by decide +kernel

private def box27679_12_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram239_run0.bind (run row27679Orientation.signs 32 0x10969176907661a5a6759765609475a360727062a3527691609195716471537197615341643160b9619775965296957661a5b684b08475a3a673a273527376328671957164715471a371327086b9a387a187))).map Grid.toRows)
private def box27679_12_gram239_run32 : Option (Grid 12) := box27679_12_gram239_run32Rows.map Grid.ofRows
private theorem box27679_12_gram239_run32_eq : (box27679_12_gram239_run0.bind (run row27679Orientation.signs 32 0x10969176907661a5a6759765609475a360727062a3527691609195716471537197615341643160b9619775965296957661a5b684b08475a3a673a273527376328671957164715471a371327086b9a387a187)) = box27679_12_gram239_run32 := by decide +kernel

private def box27679_12_gram239_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram239_run32.bind (run row27679Orientation.signs 9 0x10969176907661a5a6759765609475a36072))).map Grid.toRows)
private def box27679_12_gram239_run64 : Option (Grid 12) := box27679_12_gram239_run64Rows.map Grid.ofRows
private theorem box27679_12_gram239_run64_eq : (box27679_12_gram239_run32.bind (run row27679Orientation.signs 9 0x10969176907661a5a6759765609475a36072)) = box27679_12_gram239_run64 := by decide +kernel

private theorem box27679_12_gram239_run : box27679_12_gram237_right.bind (run row27679Orientation.signs 73 0x10969176907661a5a6759765609475a360727062a3527691609195716471537197615341643160b9619775965296957661a5b684b08475a3a673a273527376328671957164715471a371327086b9a387a1876175a16575a3a6737632a8719871b671847153417031b49092703270a397a1976197a387a895b083a973a1738173807376329871957185715471974173417041) = box27679_12_gram239_run64 :=
  run_from_eq row27679Orientation.signs 32 41 0x10969176907661a5a6759765609475a360727062a3527691609195716471537197615341643160b9619775965296957661a5b684b08475a3a673a273527376328671957164715471a371327086b9a387a1876175a16575a3a6737632a8719871b671847153417031b49092703270a397a1976197a387a895b083a973a1738173807376329871957185715471974173417041 box27679_12_gram239_run0_eq (run_from_eq row27679Orientation.signs 32 9 0x10969176907661a5a6759765609475a360727062a3527691609195716471537197615341643160b9619775965296957661a5b684b08475a3a673a273527376328671957164715471a371327086b9a387a187 box27679_12_gram239_run32_eq (box27679_12_gram239_run64_eq))

def box27679_12_gram239 : Tree 12 := .close 73 0x10969176907661a5a6759765609475a360727062a3527691609195716471537197615341643160b9619775965296957661a5b684b08475a3a673a273527376328671957164715471a371327086b9a387a1876175a16575a3a6737632a8719871b671847153417031b49092703270a397a1976197a387a895b083a973a1738173807376329871957185715471974173417041
private theorem box27679_12_gram239_checked : box27679_12_gram239.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram237_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram239_run (by decide +kernel)

def box27679_12_gram237 : Tree 12 := .split 19 0x85bab57175a3a387b781a897a397b184987197413270b1938193984391439043734170414031 1 7 (-75409949339144) box27679_12_gram238 box27679_12_gram239
private theorem box27679_12_gram237_checked : box27679_12_gram237.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram236_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram237_run box27679_12_gram237_left_eq box27679_12_gram237_right_eq box27679_12_gram238_checked box27679_12_gram239_checked

private def box27679_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram236_right.bind (run row27679Orientation.signs 16 0x75a3a387b781a897a397974198313270b1938193984391439043734170414031))).map Grid.toRows)
private def box27679_12_gram240_run0 : Option (Grid 12) := box27679_12_gram240_run0Rows.map Grid.ofRows
private theorem box27679_12_gram240_run0_eq : (box27679_12_gram236_right.bind (run row27679Orientation.signs 16 0x75a3a387b781a897a397974198313270b1938193984391439043734170414031)) = box27679_12_gram240_run0 := by decide +kernel

private theorem box27679_12_gram240_run : box27679_12_gram236_right.bind (run row27679Orientation.signs 16 0x75a3a387b781a897a397974198313270b1938193984391439043734170414031) = box27679_12_gram240_run0 :=
  box27679_12_gram240_run0_eq

private def box27679_12_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram240_run0 0 0 1 7 (-75409949339144) false).map Grid.toRows)
private def box27679_12_gram240_left : Option (Grid 12) := box27679_12_gram240_leftRows.map Grid.ofRows
private theorem box27679_12_gram240_left_eq : splitChild? row27679Orientation.signs box27679_12_gram240_run0 0 0 1 7 (-75409949339144) false = box27679_12_gram240_left := by decide +kernel

private def box27679_12_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram240_run0 0 0 1 7 (-75409949339144) true).map Grid.toRows)
private def box27679_12_gram240_right : Option (Grid 12) := box27679_12_gram240_rightRows.map Grid.ofRows
private theorem box27679_12_gram240_right_eq : splitChild? row27679Orientation.signs box27679_12_gram240_run0 0 0 1 7 (-75409949339144) true = box27679_12_gram240_right := by decide +kernel

private def box27679_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram240_left.bind (run row27679Orientation.signs 32 0x50969576609475a36072769195716471a3715371976150416431a38761a5a16575a3a673a8715471a371a387a187a895a16575a3a973a673763295718571327085baa897a3976197a387817376329871b571974173417041))).map Grid.toRows)
private def box27679_12_gram241_run0 : Option (Grid 12) := box27679_12_gram241_run0Rows.map Grid.ofRows
private theorem box27679_12_gram241_run0_eq : (box27679_12_gram240_left.bind (run row27679Orientation.signs 32 0x50969576609475a36072769195716471a3715371976150416431a38761a5a16575a3a673a8715471a371a387a187a895a16575a3a973a673763295718571327085baa897a3976197a387817376329871b571974173417041)) = box27679_12_gram241_run0 := by decide +kernel

private def box27679_12_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram241_run0.bind (run row27679Orientation.signs 12 0x50969576609475a36072769195716471a371537197615041))).map Grid.toRows)
private def box27679_12_gram241_run32 : Option (Grid 12) := box27679_12_gram241_run32Rows.map Grid.ofRows
private theorem box27679_12_gram241_run32_eq : (box27679_12_gram241_run0.bind (run row27679Orientation.signs 12 0x50969576609475a36072769195716471a371537197615041)) = box27679_12_gram241_run32 := by decide +kernel

private theorem box27679_12_gram241_run : box27679_12_gram240_left.bind (run row27679Orientation.signs 44 0x50969576609475a36072769195716471a3715371976150416431a38761a5a16575a3a673a8715471a371a387a187a895a16575a3a973a673763295718571327085baa897a3976197a387817376329871b571974173417041) = box27679_12_gram241_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x50969576609475a36072769195716471a3715371976150416431a38761a5a16575a3a673a8715471a371a387a187a895a16575a3a973a673763295718571327085baa897a3976197a387817376329871b571974173417041 box27679_12_gram241_run0_eq (box27679_12_gram241_run32_eq)

def box27679_12_gram241 : Tree 12 := .close 44 0x50969576609475a36072769195716471a3715371976150416431a38761a5a16575a3a673a8715471a371a387a187a895a16575a3a973a673763295718571327085baa897a3976197a387817376329871b571974173417041
private theorem box27679_12_gram241_checked : box27679_12_gram241.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram240_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram241_run (by decide +kernel)

private def box27679_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram240_right.bind (run row27679Orientation.signs 28 0x70627691609197616031619761a5a673a3716371a387a18761a5a165a673a17376323270a897a3976197a387817376329871974173417041))).map Grid.toRows)
private def box27679_12_gram242_run0 : Option (Grid 12) := box27679_12_gram242_run0Rows.map Grid.ofRows
private theorem box27679_12_gram242_run0_eq : (box27679_12_gram240_right.bind (run row27679Orientation.signs 28 0x70627691609197616031619761a5a673a3716371a387a18761a5a165a673a17376323270a897a3976197a387817376329871974173417041)) = box27679_12_gram242_run0 := by decide +kernel

private theorem box27679_12_gram242_run : box27679_12_gram240_right.bind (run row27679Orientation.signs 28 0x70627691609197616031619761a5a673a3716371a387a18761a5a165a673a17376323270a897a3976197a387817376329871974173417041) = box27679_12_gram242_run0 :=
  box27679_12_gram242_run0_eq

def box27679_12_gram242 : Tree 12 := .close 28 0x70627691609197616031619761a5a673a3716371a387a18761a5a165a673a17376323270a897a3976197a387817376329871974173417041
private theorem box27679_12_gram242_checked : box27679_12_gram242.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram240_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram242_run (by decide +kernel)

def box27679_12_gram240 : Tree 12 := .split 16 0x75a3a387b781a897a397974198313270b1938193984391439043734170414031 1 7 (-75409949339144) box27679_12_gram241 box27679_12_gram242
private theorem box27679_12_gram240_checked : box27679_12_gram240.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram236_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram240_run box27679_12_gram240_left_eq box27679_12_gram240_right_eq box27679_12_gram241_checked box27679_12_gram242_checked

def box27679_12_gram236 : Tree 12 := .split 1 0x7031 3 4 (150798470392181) box27679_12_gram237 box27679_12_gram240
private theorem box27679_12_gram236_checked : box27679_12_gram236.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram235_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram236_run box27679_12_gram236_left_eq box27679_12_gram236_right_eq box27679_12_gram237_checked box27679_12_gram240_checked

private def box27679_12_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram235_right.bind (run row27679Orientation.signs 4 0xa8b7b78197417031))).map Grid.toRows)
private def box27679_12_gram243_run0 : Option (Grid 12) := box27679_12_gram243_run0Rows.map Grid.ofRows
private theorem box27679_12_gram243_run0_eq : (box27679_12_gram235_right.bind (run row27679Orientation.signs 4 0xa8b7b78197417031)) = box27679_12_gram243_run0 := by decide +kernel

private theorem box27679_12_gram243_run : box27679_12_gram235_right.bind (run row27679Orientation.signs 4 0xa8b7b78197417031) = box27679_12_gram243_run0 :=
  box27679_12_gram243_run0_eq

private def box27679_12_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram243_run0 0 0 3 4 (150798470392181) false).map Grid.toRows)
private def box27679_12_gram243_left : Option (Grid 12) := box27679_12_gram243_leftRows.map Grid.ofRows
private theorem box27679_12_gram243_left_eq : splitChild? row27679Orientation.signs box27679_12_gram243_run0 0 0 3 4 (150798470392181) false = box27679_12_gram243_left := by decide +kernel

private def box27679_12_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram243_run0 0 0 3 4 (150798470392181) true).map Grid.toRows)
private def box27679_12_gram243_right : Option (Grid 12) := box27679_12_gram243_rightRows.map Grid.ofRows
private theorem box27679_12_gram243_right_eq : splitChild? row27679Orientation.signs box27679_12_gram243_run0 0 0 3 4 (150798470392181) true = box27679_12_gram243_right := by decide +kernel

private def box27679_12_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram243_left.bind (run row27679Orientation.signs 29 0xa187a895a174a97195718571a49085baa18775a3b571a897a397a09775a3987197413270a397a387a087b1938193984391439043734170414031))).map Grid.toRows)
private def box27679_12_gram244_run0 : Option (Grid 12) := box27679_12_gram244_run0Rows.map Grid.ofRows
private theorem box27679_12_gram244_run0_eq : (box27679_12_gram243_left.bind (run row27679Orientation.signs 29 0xa187a895a174a97195718571a49085baa18775a3b571a897a397a09775a3987197413270a397a387a087b1938193984391439043734170414031)) = box27679_12_gram244_run0 := by decide +kernel

private theorem box27679_12_gram244_run : box27679_12_gram243_left.bind (run row27679Orientation.signs 29 0xa187a895a174a97195718571a49085baa18775a3b571a897a397a09775a3987197413270a397a387a087b1938193984391439043734170414031) = box27679_12_gram244_run0 :=
  box27679_12_gram244_run0_eq

private def box27679_12_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram244_run0 0 0 1 7 (-66533260638292) false).map Grid.toRows)
private def box27679_12_gram244_left : Option (Grid 12) := box27679_12_gram244_leftRows.map Grid.ofRows
private theorem box27679_12_gram244_left_eq : splitChild? row27679Orientation.signs box27679_12_gram244_run0 0 0 1 7 (-66533260638292) false = box27679_12_gram244_left := by decide +kernel

private def box27679_12_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram244_run0 0 0 1 7 (-66533260638292) true).map Grid.toRows)
private def box27679_12_gram244_right : Option (Grid 12) := box27679_12_gram244_rightRows.map Grid.ofRows
private theorem box27679_12_gram244_right_eq : splitChild? row27679Orientation.signs box27679_12_gram244_run0 0 0 1 7 (-66533260638292) true = box27679_12_gram244_right := by decide +kernel

private def box27679_12_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram244_left.bind (run row27679Orientation.signs 21 0x976161a5a6737632a3713270a165a673763270313270a3976197a387a18781737632a871974173417041))).map Grid.toRows)
private def box27679_12_gram245_run0 : Option (Grid 12) := box27679_12_gram245_run0Rows.map Grid.ofRows
private theorem box27679_12_gram245_run0_eq : (box27679_12_gram244_left.bind (run row27679Orientation.signs 21 0x976161a5a6737632a3713270a165a673763270313270a3976197a387a18781737632a871974173417041)) = box27679_12_gram245_run0 := by decide +kernel

private theorem box27679_12_gram245_run : box27679_12_gram244_left.bind (run row27679Orientation.signs 21 0x976161a5a6737632a3713270a165a673763270313270a3976197a387a18781737632a871974173417041) = box27679_12_gram245_run0 :=
  box27679_12_gram245_run0_eq

def box27679_12_gram245 : Tree 12 := .close 21 0x976161a5a6737632a3713270a165a673763270313270a3976197a387a18781737632a871974173417041
private theorem box27679_12_gram245_checked : box27679_12_gram245.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram244_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram245_run (by decide +kernel)

private def box27679_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram244_right.bind (run row27679Orientation.signs 17 0x706276917631603161a5a673617376323270a397a387a1878173a871974173417041))).map Grid.toRows)
private def box27679_12_gram246_run0 : Option (Grid 12) := box27679_12_gram246_run0Rows.map Grid.ofRows
private theorem box27679_12_gram246_run0_eq : (box27679_12_gram244_right.bind (run row27679Orientation.signs 17 0x706276917631603161a5a673617376323270a397a387a1878173a871974173417041)) = box27679_12_gram246_run0 := by decide +kernel

private theorem box27679_12_gram246_run : box27679_12_gram244_right.bind (run row27679Orientation.signs 17 0x706276917631603161a5a673617376323270a397a387a1878173a871974173417041) = box27679_12_gram246_run0 :=
  box27679_12_gram246_run0_eq

def box27679_12_gram246 : Tree 12 := .close 17 0x706276917631603161a5a673617376323270a397a387a1878173a871974173417041
private theorem box27679_12_gram246_checked : box27679_12_gram246.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram244_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram246_run (by decide +kernel)

def box27679_12_gram244 : Tree 12 := .split 29 0xa187a895a174a97195718571a49085baa18775a3b571a897a397a09775a3987197413270a397a387a087b1938193984391439043734170414031 1 7 (-66533260638292) box27679_12_gram245 box27679_12_gram246
private theorem box27679_12_gram244_checked : box27679_12_gram244.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram243_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram244_run box27679_12_gram244_left_eq box27679_12_gram244_right_eq box27679_12_gram245_checked box27679_12_gram246_checked

private def box27679_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram243_right.bind (run row27679Orientation.signs 15 0xa187a174a490a897a097a087974198318193984391439043804370414031))).map Grid.toRows)
private def box27679_12_gram247_run0 : Option (Grid 12) := box27679_12_gram247_run0Rows.map Grid.ofRows
private theorem box27679_12_gram247_run0_eq : (box27679_12_gram243_right.bind (run row27679Orientation.signs 15 0xa187a174a490a897a097a087974198318193984391439043804370414031)) = box27679_12_gram247_run0 := by decide +kernel

private theorem box27679_12_gram247_run : box27679_12_gram243_right.bind (run row27679Orientation.signs 15 0xa187a174a490a897a097a087974198318193984391439043804370414031) = box27679_12_gram247_run0 :=
  box27679_12_gram247_run0_eq

private def box27679_12_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram247_run0 0 0 1 7 (-66533260638292) false).map Grid.toRows)
private def box27679_12_gram247_left : Option (Grid 12) := box27679_12_gram247_leftRows.map Grid.ofRows
private theorem box27679_12_gram247_left_eq : splitChild? row27679Orientation.signs box27679_12_gram247_run0 0 0 1 7 (-66533260638292) false = box27679_12_gram247_left := by decide +kernel

private def box27679_12_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram247_run0 0 0 1 7 (-66533260638292) true).map Grid.toRows)
private def box27679_12_gram247_right : Option (Grid 12) := box27679_12_gram247_rightRows.map Grid.ofRows
private theorem box27679_12_gram247_right_eq : splitChild? row27679Orientation.signs box27679_12_gram247_run0 0 0 1 7 (-66533260638292) true = box27679_12_gram247_right := by decide +kernel

private def box27679_12_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram247_left.bind (run row27679Orientation.signs 15 0x706276916031619761a5a67376323270a397a387a187a871974173417041))).map Grid.toRows)
private def box27679_12_gram248_run0 : Option (Grid 12) := box27679_12_gram248_run0Rows.map Grid.ofRows
private theorem box27679_12_gram248_run0_eq : (box27679_12_gram247_left.bind (run row27679Orientation.signs 15 0x706276916031619761a5a67376323270a397a387a187a871974173417041)) = box27679_12_gram248_run0 := by decide +kernel

private theorem box27679_12_gram248_run : box27679_12_gram247_left.bind (run row27679Orientation.signs 15 0x706276916031619761a5a67376323270a397a387a187a871974173417041) = box27679_12_gram248_run0 :=
  box27679_12_gram248_run0_eq

def box27679_12_gram248 : Tree 12 := .close 15 0x706276916031619761a5a67376323270a397a387a187a871974173417041
private theorem box27679_12_gram248_checked : box27679_12_gram248.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram247_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram248_run (by decide +kernel)

private def box27679_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram247_right.bind (run row27679Orientation.signs 12 0x719661a5a67376323270a397a387a187a871974173417041))).map Grid.toRows)
private def box27679_12_gram249_run0 : Option (Grid 12) := box27679_12_gram249_run0Rows.map Grid.ofRows
private theorem box27679_12_gram249_run0_eq : (box27679_12_gram247_right.bind (run row27679Orientation.signs 12 0x719661a5a67376323270a397a387a187a871974173417041)) = box27679_12_gram249_run0 := by decide +kernel

private theorem box27679_12_gram249_run : box27679_12_gram247_right.bind (run row27679Orientation.signs 12 0x719661a5a67376323270a397a387a187a871974173417041) = box27679_12_gram249_run0 :=
  box27679_12_gram249_run0_eq

def box27679_12_gram249 : Tree 12 := .close 12 0x719661a5a67376323270a397a387a187a871974173417041
private theorem box27679_12_gram249_checked : box27679_12_gram249.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram247_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram249_run (by decide +kernel)

def box27679_12_gram247 : Tree 12 := .split 15 0xa187a174a490a897a097a087974198318193984391439043804370414031 1 7 (-66533260638292) box27679_12_gram248 box27679_12_gram249
private theorem box27679_12_gram247_checked : box27679_12_gram247.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram243_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram247_run box27679_12_gram247_left_eq box27679_12_gram247_right_eq box27679_12_gram248_checked box27679_12_gram249_checked

def box27679_12_gram243 : Tree 12 := .split 4 0xa8b7b78197417031 3 4 (150798470392181) box27679_12_gram244 box27679_12_gram247
private theorem box27679_12_gram243_checked : box27679_12_gram243.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram235_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram243_run box27679_12_gram243_left_eq box27679_12_gram243_right_eq box27679_12_gram244_checked box27679_12_gram247_checked

def box27679_12_gram235 : Tree 12 := .split 0 0x0 1 7 (-70971604988718) box27679_12_gram236 box27679_12_gram243
private theorem box27679_12_gram235_checked : box27679_12_gram235.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram234_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram235_run box27679_12_gram235_left_eq box27679_12_gram235_right_eq box27679_12_gram236_checked box27679_12_gram243_checked

private def box27679_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram234_right.bind (run row27679Orientation.signs 4 0xb193819398439143))).map Grid.toRows)
private def box27679_12_gram250_run0 : Option (Grid 12) := box27679_12_gram250_run0Rows.map Grid.ofRows
private theorem box27679_12_gram250_run0_eq : (box27679_12_gram234_right.bind (run row27679Orientation.signs 4 0xb193819398439143)) = box27679_12_gram250_run0 := by decide +kernel

private theorem box27679_12_gram250_run : box27679_12_gram234_right.bind (run row27679Orientation.signs 4 0xb193819398439143) = box27679_12_gram250_run0 :=
  box27679_12_gram250_run0_eq

private def box27679_12_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram250_run0 0 0 1 7 (-70971604988718) false).map Grid.toRows)
private def box27679_12_gram250_left : Option (Grid 12) := box27679_12_gram250_leftRows.map Grid.ofRows
private theorem box27679_12_gram250_left_eq : splitChild? row27679Orientation.signs box27679_12_gram250_run0 0 0 1 7 (-70971604988718) false = box27679_12_gram250_left := by decide +kernel

private def box27679_12_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram250_run0 0 0 1 7 (-70971604988718) true).map Grid.toRows)
private def box27679_12_gram250_right : Option (Grid 12) := box27679_12_gram250_rightRows.map Grid.ofRows
private theorem box27679_12_gram250_right_eq : splitChild? row27679Orientation.signs box27679_12_gram250_run0 0 0 1 7 (-70971604988718) true = box27679_12_gram250_right := by decide +kernel

private def box27679_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram250_left.bind (run row27679Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27679_12_gram251_run0 : Option (Grid 12) := box27679_12_gram251_run0Rows.map Grid.ofRows
private theorem box27679_12_gram251_run0_eq : (box27679_12_gram250_left.bind (run row27679Orientation.signs 1 0x7031)) = box27679_12_gram251_run0 := by decide +kernel

private theorem box27679_12_gram251_run : box27679_12_gram250_left.bind (run row27679Orientation.signs 1 0x7031) = box27679_12_gram251_run0 :=
  box27679_12_gram251_run0_eq

private def box27679_12_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram251_run0 0 0 3 4 (160413351561038) false).map Grid.toRows)
private def box27679_12_gram251_left : Option (Grid 12) := box27679_12_gram251_leftRows.map Grid.ofRows
private theorem box27679_12_gram251_left_eq : splitChild? row27679Orientation.signs box27679_12_gram251_run0 0 0 3 4 (160413351561038) false = box27679_12_gram251_left := by decide +kernel

private def box27679_12_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram251_run0 0 0 3 4 (160413351561038) true).map Grid.toRows)
private def box27679_12_gram251_right : Option (Grid 12) := box27679_12_gram251_rightRows.map Grid.ofRows
private theorem box27679_12_gram251_right_eq : splitChild? row27679Orientation.signs box27679_12_gram251_run0 0 0 3 4 (160413351561038) true = box27679_12_gram251_right := by decide +kernel

private def box27679_12_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram251_left.bind (run row27679Orientation.signs 11 0xa8979741983132708193984391439043734170414031))).map Grid.toRows)
private def box27679_12_gram252_run0 : Option (Grid 12) := box27679_12_gram252_run0Rows.map Grid.ofRows
private theorem box27679_12_gram252_run0_eq : (box27679_12_gram251_left.bind (run row27679Orientation.signs 11 0xa8979741983132708193984391439043734170414031)) = box27679_12_gram252_run0 := by decide +kernel

private theorem box27679_12_gram252_run : box27679_12_gram251_left.bind (run row27679Orientation.signs 11 0xa8979741983132708193984391439043734170414031) = box27679_12_gram252_run0 :=
  box27679_12_gram252_run0_eq

private def box27679_12_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram252_run0 0 0 1 7 (-75409949339144) false).map Grid.toRows)
private def box27679_12_gram252_left : Option (Grid 12) := box27679_12_gram252_leftRows.map Grid.ofRows
private theorem box27679_12_gram252_left_eq : splitChild? row27679Orientation.signs box27679_12_gram252_run0 0 0 1 7 (-75409949339144) false = box27679_12_gram252_left := by decide +kernel

private def box27679_12_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram252_run0 0 0 1 7 (-75409949339144) true).map Grid.toRows)
private def box27679_12_gram252_right : Option (Grid 12) := box27679_12_gram252_rightRows.map Grid.ofRows
private theorem box27679_12_gram252_right_eq : splitChild? row27679Orientation.signs box27679_12_gram252_run0 0 0 1 7 (-75409949339144) true = box27679_12_gram252_right := by decide +kernel

private def box27679_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram252_left.bind (run row27679Orientation.signs 32 0x97617641649061a56094a67360727691a37163716431a387a18761a5a165a673a871a3716197a387a187a165a67376323270a897a3976197a38776329871974173417041))).map Grid.toRows)
private def box27679_12_gram253_run0 : Option (Grid 12) := box27679_12_gram253_run0Rows.map Grid.ofRows
private theorem box27679_12_gram253_run0_eq : (box27679_12_gram252_left.bind (run row27679Orientation.signs 32 0x97617641649061a56094a67360727691a37163716431a387a18761a5a165a673a871a3716197a387a187a165a67376323270a897a3976197a38776329871974173417041)) = box27679_12_gram253_run0 := by decide +kernel

private def box27679_12_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram253_run0.bind (run row27679Orientation.signs 2 0x97617641))).map Grid.toRows)
private def box27679_12_gram253_run32 : Option (Grid 12) := box27679_12_gram253_run32Rows.map Grid.ofRows
private theorem box27679_12_gram253_run32_eq : (box27679_12_gram253_run0.bind (run row27679Orientation.signs 2 0x97617641)) = box27679_12_gram253_run32 := by decide +kernel

private theorem box27679_12_gram253_run : box27679_12_gram252_left.bind (run row27679Orientation.signs 34 0x97617641649061a56094a67360727691a37163716431a387a18761a5a165a673a871a3716197a387a187a165a67376323270a897a3976197a38776329871974173417041) = box27679_12_gram253_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0x97617641649061a56094a67360727691a37163716431a387a18761a5a165a673a871a3716197a387a187a165a67376323270a897a3976197a38776329871974173417041 box27679_12_gram253_run0_eq (box27679_12_gram253_run32_eq)

def box27679_12_gram253 : Tree 12 := .close 34 0x97617641649061a56094a67360727691a37163716431a387a18761a5a165a673a871a3716197a387a187a165a67376323270a897a3976197a38776329871974173417041
private theorem box27679_12_gram253_checked : box27679_12_gram253.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram252_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram253_run (by decide +kernel)

private def box27679_12_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram252_right.bind (run row27679Orientation.signs 21 0x976161a5a673a3716371a387a18761a5a165a67376323270a897a3976197a387a1877632974173417041))).map Grid.toRows)
private def box27679_12_gram254_run0 : Option (Grid 12) := box27679_12_gram254_run0Rows.map Grid.ofRows
private theorem box27679_12_gram254_run0_eq : (box27679_12_gram252_right.bind (run row27679Orientation.signs 21 0x976161a5a673a3716371a387a18761a5a165a67376323270a897a3976197a387a1877632974173417041)) = box27679_12_gram254_run0 := by decide +kernel

private theorem box27679_12_gram254_run : box27679_12_gram252_right.bind (run row27679Orientation.signs 21 0x976161a5a673a3716371a387a18761a5a165a67376323270a897a3976197a387a1877632974173417041) = box27679_12_gram254_run0 :=
  box27679_12_gram254_run0_eq

def box27679_12_gram254 : Tree 12 := .close 21 0x976161a5a673a3716371a387a18761a5a165a67376323270a897a3976197a387a1877632974173417041
private theorem box27679_12_gram254_checked : box27679_12_gram254.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram252_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram254_run (by decide +kernel)

def box27679_12_gram252 : Tree 12 := .split 11 0xa8979741983132708193984391439043734170414031 1 7 (-75409949339144) box27679_12_gram253 box27679_12_gram254
private theorem box27679_12_gram252_checked : box27679_12_gram252.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram251_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram252_run box27679_12_gram252_left_eq box27679_12_gram252_right_eq box27679_12_gram253_checked box27679_12_gram254_checked

private def box27679_12_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram251_right.bind (run row27679Orientation.signs 18 0xa187a165a673a3b8a897a397619776329741983132708193984391439043734170414031))).map Grid.toRows)
private def box27679_12_gram255_run0 : Option (Grid 12) := box27679_12_gram255_run0Rows.map Grid.ofRows
private theorem box27679_12_gram255_run0_eq : (box27679_12_gram251_right.bind (run row27679Orientation.signs 18 0xa187a165a673a3b8a897a397619776329741983132708193984391439043734170414031)) = box27679_12_gram255_run0 := by decide +kernel

private theorem box27679_12_gram255_run : box27679_12_gram251_right.bind (run row27679Orientation.signs 18 0xa187a165a673a3b8a897a397619776329741983132708193984391439043734170414031) = box27679_12_gram255_run0 :=
  box27679_12_gram255_run0_eq

private def box27679_12_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram255_run0 0 0 1 7 (-75409949339144) false).map Grid.toRows)
private def box27679_12_gram255_left : Option (Grid 12) := box27679_12_gram255_leftRows.map Grid.ofRows
private theorem box27679_12_gram255_left_eq : splitChild? row27679Orientation.signs box27679_12_gram255_run0 0 0 1 7 (-75409949339144) false = box27679_12_gram255_left := by decide +kernel

private def box27679_12_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram255_run0 0 0 1 7 (-75409949339144) true).map Grid.toRows)
private def box27679_12_gram255_right : Option (Grid 12) := box27679_12_gram255_rightRows.map Grid.ofRows
private theorem box27679_12_gram255_right_eq : splitChild? row27679Orientation.signs box27679_12_gram255_run0 0 0 1 7 (-75409949339144) true = box27679_12_gram255_right := by decide +kernel

private def box27679_12_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram255_left.bind (run row27679Orientation.signs 25 0x976161a5a6737632a3716371a341327061a5a165a6737632a471a371703132706197a187a165a673a871a371974173417041))).map Grid.toRows)
private def box27679_12_gram256_run0 : Option (Grid 12) := box27679_12_gram256_run0Rows.map Grid.ofRows
private theorem box27679_12_gram256_run0_eq : (box27679_12_gram255_left.bind (run row27679Orientation.signs 25 0x976161a5a6737632a3716371a341327061a5a165a6737632a471a371703132706197a187a165a673a871a371974173417041)) = box27679_12_gram256_run0 := by decide +kernel

private theorem box27679_12_gram256_run : box27679_12_gram255_left.bind (run row27679Orientation.signs 25 0x976161a5a6737632a3716371a341327061a5a165a6737632a471a371703132706197a187a165a673a871a371974173417041) = box27679_12_gram256_run0 :=
  box27679_12_gram256_run0_eq

def box27679_12_gram256 : Tree 12 := .close 25 0x976161a5a6737632a3716371a341327061a5a165a6737632a471a371703132706197a187a165a673a871a371974173417041
private theorem box27679_12_gram256_checked : box27679_12_gram256.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram255_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram256_run (by decide +kernel)

private def box27679_12_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram255_right.bind (run row27679Orientation.signs 27 0x70627691609160b961a5b084a67361737632b671a371b4903270a18761a5a165b084a673847361738073b781a871a371974173417041))).map Grid.toRows)
private def box27679_12_gram257_run0 : Option (Grid 12) := box27679_12_gram257_run0Rows.map Grid.ofRows
private theorem box27679_12_gram257_run0_eq : (box27679_12_gram255_right.bind (run row27679Orientation.signs 27 0x70627691609160b961a5b084a67361737632b671a371b4903270a18761a5a165b084a673847361738073b781a871a371974173417041)) = box27679_12_gram257_run0 := by decide +kernel

private theorem box27679_12_gram257_run : box27679_12_gram255_right.bind (run row27679Orientation.signs 27 0x70627691609160b961a5b084a67361737632b671a371b4903270a18761a5a165b084a673847361738073b781a871a371974173417041) = box27679_12_gram257_run0 :=
  box27679_12_gram257_run0_eq

def box27679_12_gram257 : Tree 12 := .close 27 0x70627691609160b961a5b084a67361737632b671a371b4903270a18761a5a165b084a673847361738073b781a871a371974173417041
private theorem box27679_12_gram257_checked : box27679_12_gram257.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram255_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram257_run (by decide +kernel)

def box27679_12_gram255 : Tree 12 := .split 18 0xa187a165a673a3b8a897a397619776329741983132708193984391439043734170414031 1 7 (-75409949339144) box27679_12_gram256 box27679_12_gram257
private theorem box27679_12_gram255_checked : box27679_12_gram255.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram251_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram255_run box27679_12_gram255_left_eq box27679_12_gram255_right_eq box27679_12_gram256_checked box27679_12_gram257_checked

def box27679_12_gram251 : Tree 12 := .split 1 0x7031 3 4 (160413351561038) box27679_12_gram252 box27679_12_gram255
private theorem box27679_12_gram251_checked : box27679_12_gram251.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram250_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram251_run box27679_12_gram251_left_eq box27679_12_gram251_right_eq box27679_12_gram252_checked box27679_12_gram255_checked

private def box27679_12_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram250_right.bind (run row27679Orientation.signs 23 0x547175a35341547175a3a471a341a187a471a8b7a187b7815341a1b8a8b7a397b1848473b7815471974173417031))).map Grid.toRows)
private def box27679_12_gram258_run0 : Option (Grid 12) := box27679_12_gram258_run0Rows.map Grid.ofRows
private theorem box27679_12_gram258_run0_eq : (box27679_12_gram250_right.bind (run row27679Orientation.signs 23 0x547175a35341547175a3a471a341a187a471a8b7a187b7815341a1b8a8b7a397b1848473b7815471974173417031)) = box27679_12_gram258_run0 := by decide +kernel

private theorem box27679_12_gram258_run : box27679_12_gram250_right.bind (run row27679Orientation.signs 23 0x547175a35341547175a3a471a341a187a471a8b7a187b7815341a1b8a8b7a397b1848473b7815471974173417031) = box27679_12_gram258_run0 :=
  box27679_12_gram258_run0_eq

private def box27679_12_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram258_run0 0 0 3 4 (160413351561038) false).map Grid.toRows)
private def box27679_12_gram258_left : Option (Grid 12) := box27679_12_gram258_leftRows.map Grid.ofRows
private theorem box27679_12_gram258_left_eq : splitChild? row27679Orientation.signs box27679_12_gram258_run0 0 0 3 4 (160413351561038) false = box27679_12_gram258_left := by decide +kernel

private def box27679_12_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram258_run0 0 0 3 4 (160413351561038) true).map Grid.toRows)
private def box27679_12_gram258_right : Option (Grid 12) := box27679_12_gram258_rightRows.map Grid.ofRows
private theorem box27679_12_gram258_right_eq : splitChild? row27679Orientation.signs box27679_12_gram258_run0 0 0 3 4 (160413351561038) true = box27679_12_gram258_right := by decide +kernel

private def box27679_12_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram258_left.bind (run row27679Orientation.signs 8 0xa174a490a097a0879143904370414031))).map Grid.toRows)
private def box27679_12_gram259_run0 : Option (Grid 12) := box27679_12_gram259_run0Rows.map Grid.ofRows
private theorem box27679_12_gram259_run0_eq : (box27679_12_gram258_left.bind (run row27679Orientation.signs 8 0xa174a490a097a0879143904370414031)) = box27679_12_gram259_run0 := by decide +kernel

private theorem box27679_12_gram259_run : box27679_12_gram258_left.bind (run row27679Orientation.signs 8 0xa174a490a097a0879143904370414031) = box27679_12_gram259_run0 :=
  box27679_12_gram259_run0_eq

private def box27679_12_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram259_run0 0 0 1 7 (-66533260638292) false).map Grid.toRows)
private def box27679_12_gram259_left : Option (Grid 12) := box27679_12_gram259_leftRows.map Grid.ofRows
private theorem box27679_12_gram259_left_eq : splitChild? row27679Orientation.signs box27679_12_gram259_run0 0 0 1 7 (-66533260638292) false = box27679_12_gram259_left := by decide +kernel

private def box27679_12_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram259_run0 0 0 1 7 (-66533260638292) true).map Grid.toRows)
private def box27679_12_gram259_right : Option (Grid 12) := box27679_12_gram259_rightRows.map Grid.ofRows
private theorem box27679_12_gram259_right_eq : splitChild? row27679Orientation.signs box27679_12_gram259_run0 0 0 1 7 (-66533260638292) true = box27679_12_gram259_right := by decide +kernel

private def box27679_12_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram259_left.bind (run row27679Orientation.signs 14 0x76919761763161a5a6737632a3413270a397a187a871974173417041))).map Grid.toRows)
private def box27679_12_gram260_run0 : Option (Grid 12) := box27679_12_gram260_run0Rows.map Grid.ofRows
private theorem box27679_12_gram260_run0_eq : (box27679_12_gram259_left.bind (run row27679Orientation.signs 14 0x76919761763161a5a6737632a3413270a397a187a871974173417041)) = box27679_12_gram260_run0 := by decide +kernel

private theorem box27679_12_gram260_run : box27679_12_gram259_left.bind (run row27679Orientation.signs 14 0x76919761763161a5a6737632a3413270a397a187a871974173417041) = box27679_12_gram260_run0 :=
  box27679_12_gram260_run0_eq

def box27679_12_gram260 : Tree 12 := .close 14 0x76919761763161a5a6737632a3413270a397a187a871974173417041
private theorem box27679_12_gram260_checked : box27679_12_gram260.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram259_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram260_run (by decide +kernel)

private def box27679_12_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram259_right.bind (run row27679Orientation.signs 12 0x719661a5a6737632a3713270a397a187a871974173417041))).map Grid.toRows)
private def box27679_12_gram261_run0 : Option (Grid 12) := box27679_12_gram261_run0Rows.map Grid.ofRows
private theorem box27679_12_gram261_run0_eq : (box27679_12_gram259_right.bind (run row27679Orientation.signs 12 0x719661a5a6737632a3713270a397a187a871974173417041)) = box27679_12_gram261_run0 := by decide +kernel

private theorem box27679_12_gram261_run : box27679_12_gram259_right.bind (run row27679Orientation.signs 12 0x719661a5a6737632a3713270a397a187a871974173417041) = box27679_12_gram261_run0 :=
  box27679_12_gram261_run0_eq

def box27679_12_gram261 : Tree 12 := .close 12 0x719661a5a6737632a3713270a397a187a871974173417041
private theorem box27679_12_gram261_checked : box27679_12_gram261.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram259_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram261_run (by decide +kernel)

def box27679_12_gram259 : Tree 12 := .split 8 0xa174a490a097a0879143904370414031 1 7 (-66533260638292) box27679_12_gram260 box27679_12_gram261
private theorem box27679_12_gram259_checked : box27679_12_gram259.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram258_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram259_run box27679_12_gram259_left_eq box27679_12_gram259_right_eq box27679_12_gram260_checked box27679_12_gram261_checked

private def box27679_12_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram258_right.bind (run row27679Orientation.signs 32 0x976176516190762061a5609475a3a673607270626371534164316490a3b861a5a36560946493a67376536072a8715471637153416431a3b861a5a175a36575a3a67375637653a8715471a37163715341a3b861a5a16575a3a6737563a8715471a37163715341a3b861a5a16575a3a6737563a8715471a371a3415341a187a16575a3a673617375637632a871a4715471a34153413270a397a165a673617375637632547197417031327075a38193984391439043a3417341534170414031))).map Grid.toRows)
private def box27679_12_gram262_run0 : Option (Grid 12) := box27679_12_gram262_run0Rows.map Grid.ofRows
private theorem box27679_12_gram262_run0_eq : (box27679_12_gram258_right.bind (run row27679Orientation.signs 32 0x976176516190762061a5609475a3a673607270626371534164316490a3b861a5a36560946493a67376536072a8715471637153416431a3b861a5a175a36575a3a67375637653a8715471a37163715341a3b861a5a16575a3a6737563a8715471a37163715341a3b861a5a16575a3a6737563a8715471a371a3415341a187a16575a3a673617375637632a871a4715471a34153413270a397a165a673617375637632547197417031327075a38193984391439043a3417341534170414031)) = box27679_12_gram262_run0 := by decide +kernel

private def box27679_12_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram262_run0.bind (run row27679Orientation.signs 32 0x976176516190762061a5609475a3a673607270626371534164316490a3b861a5a36560946493a67376536072a8715471637153416431a3b861a5a175a36575a3a67375637653a8715471a37163715341a3b861a5a16575a3a6737563a8715471a37163715341a3b861a5a16575a3a6737563a8715471a371a3415341a187))).map Grid.toRows)
private def box27679_12_gram262_run32 : Option (Grid 12) := box27679_12_gram262_run32Rows.map Grid.ofRows
private theorem box27679_12_gram262_run32_eq : (box27679_12_gram262_run0.bind (run row27679Orientation.signs 32 0x976176516190762061a5609475a3a673607270626371534164316490a3b861a5a36560946493a67376536072a8715471637153416431a3b861a5a175a36575a3a67375637653a8715471a37163715341a3b861a5a16575a3a6737563a8715471a37163715341a3b861a5a16575a3a6737563a8715471a371a3415341a187)) = box27679_12_gram262_run32 := by decide +kernel

private def box27679_12_gram262_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram262_run32.bind (run row27679Orientation.signs 31 0x976176516190762061a5609475a3a673607270626371534164316490a3b861a5a36560946493a67376536072a8715471637153416431a3b861a5a175a365))).map Grid.toRows)
private def box27679_12_gram262_run64 : Option (Grid 12) := box27679_12_gram262_run64Rows.map Grid.ofRows
private theorem box27679_12_gram262_run64_eq : (box27679_12_gram262_run32.bind (run row27679Orientation.signs 31 0x976176516190762061a5609475a3a673607270626371534164316490a3b861a5a36560946493a67376536072a8715471637153416431a3b861a5a175a365)) = box27679_12_gram262_run64 := by decide +kernel

private theorem box27679_12_gram262_run : box27679_12_gram258_right.bind (run row27679Orientation.signs 95 0x976176516190762061a5609475a3a673607270626371534164316490a3b861a5a36560946493a67376536072a8715471637153416431a3b861a5a175a36575a3a67375637653a8715471a37163715341a3b861a5a16575a3a6737563a8715471a37163715341a3b861a5a16575a3a6737563a8715471a371a3415341a187a16575a3a673617375637632a871a4715471a34153413270a397a165a673617375637632547197417031327075a38193984391439043a3417341534170414031) = box27679_12_gram262_run64 :=
  run_from_eq row27679Orientation.signs 32 63 0x976176516190762061a5609475a3a673607270626371534164316490a3b861a5a36560946493a67376536072a8715471637153416431a3b861a5a175a36575a3a67375637653a8715471a37163715341a3b861a5a16575a3a6737563a8715471a37163715341a3b861a5a16575a3a6737563a8715471a371a3415341a187a16575a3a673617375637632a871a4715471a34153413270a397a165a673617375637632547197417031327075a38193984391439043a3417341534170414031 box27679_12_gram262_run0_eq (run_from_eq row27679Orientation.signs 32 31 0x976176516190762061a5609475a3a673607270626371534164316490a3b861a5a36560946493a67376536072a8715471637153416431a3b861a5a175a36575a3a67375637653a8715471a37163715341a3b861a5a16575a3a6737563a8715471a37163715341a3b861a5a16575a3a6737563a8715471a371a3415341a187 box27679_12_gram262_run32_eq (box27679_12_gram262_run64_eq))

def box27679_12_gram262 : Tree 12 := .close 95 0x976176516190762061a5609475a3a673607270626371534164316490a3b861a5a36560946493a67376536072a8715471637153416431a3b861a5a175a36575a3a67375637653a8715471a37163715341a3b861a5a16575a3a6737563a8715471a37163715341a3b861a5a16575a3a6737563a8715471a371a3415341a187a16575a3a673617375637632a871a4715471a34153413270a397a165a673617375637632547197417031327075a38193984391439043a3417341534170414031
private theorem box27679_12_gram262_checked : box27679_12_gram262.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram258_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram262_run (by decide +kernel)

def box27679_12_gram258 : Tree 12 := .split 23 0x547175a35341547175a3a471a341a187a471a8b7a187b7815341a1b8a8b7a397b1848473b7815471974173417031 3 4 (160413351561038) box27679_12_gram259 box27679_12_gram262
private theorem box27679_12_gram258_checked : box27679_12_gram258.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram250_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram258_run box27679_12_gram258_left_eq box27679_12_gram258_right_eq box27679_12_gram259_checked box27679_12_gram262_checked

def box27679_12_gram250 : Tree 12 := .split 4 0xb193819398439143 1 7 (-70971604988718) box27679_12_gram251 box27679_12_gram258
private theorem box27679_12_gram250_checked : box27679_12_gram250.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram234_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram250_run box27679_12_gram250_left_eq box27679_12_gram250_right_eq box27679_12_gram251_checked box27679_12_gram258_checked

def box27679_12_gram234 : Tree 12 := .split 2 0xb7417341 3 4 (155605910976610) box27679_12_gram235 box27679_12_gram250
theorem box27679_12_gram234_checked : box27679_12_gram234.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram198_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram234_run box27679_12_gram234_left_eq box27679_12_gram234_right_eq box27679_12_gram235_checked box27679_12_gram250_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
