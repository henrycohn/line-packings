module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram182_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram183_run0 : Option (Grid 11) := box36653_14_gram183_run0Rows.map Grid.ofRows
private theorem box36653_14_gram183_run0_eq : (box36653_14_gram182_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram183_run0 := by decide +kernel

private theorem box36653_14_gram183_run : box36653_14_gram182_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram183_run0 :=
  box36653_14_gram183_run0_eq

private def box36653_14_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram183_run0 0 0 0 8 (52726045636846) false).map Grid.toRows)
private def box36653_14_gram183_left : Option (Grid 11) := box36653_14_gram183_leftRows.map Grid.ofRows
private theorem box36653_14_gram183_left_eq : splitChild? row36653Orientation.signs box36653_14_gram183_run0 0 0 0 8 (52726045636846) false = box36653_14_gram183_left := by decide +kernel

private def box36653_14_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram183_run0 0 0 0 8 (52726045636846) true).map Grid.toRows)
private def box36653_14_gram183_right : Option (Grid 11) := box36653_14_gram183_rightRows.map Grid.ofRows
private theorem box36653_14_gram183_right_eq : splitChild? row36653Orientation.signs box36653_14_gram183_run0 0 0 0 8 (52726045636846) true = box36653_14_gram183_right := by decide +kernel

private def box36653_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram183_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_14_gram184_run0 : Option (Grid 11) := box36653_14_gram184_run0Rows.map Grid.ofRows
private theorem box36653_14_gram184_run0_eq : (box36653_14_gram183_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_14_gram184_run0 := by decide +kernel

private theorem box36653_14_gram184_run : box36653_14_gram183_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_14_gram184_run0 :=
  box36653_14_gram184_run0_eq

private def box36653_14_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram184_run0 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram184_left : Option (Grid 11) := box36653_14_gram184_leftRows.map Grid.ofRows
private theorem box36653_14_gram184_left_eq : splitChild? row36653Orientation.signs box36653_14_gram184_run0 0 0 5 8 (-151352488492470) false = box36653_14_gram184_left := by decide +kernel

private def box36653_14_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram184_run0 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram184_right : Option (Grid 11) := box36653_14_gram184_rightRows.map Grid.ofRows
private theorem box36653_14_gram184_right_eq : splitChild? row36653Orientation.signs box36653_14_gram184_run0 0 0 5 8 (-151352488492470) true = box36653_14_gram184_right := by decide +kernel

private def box36653_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram184_left.bind (run row36653Orientation.signs 7 0xa052a685a2856052821065a881a5))).map Grid.toRows)
private def box36653_14_gram185_run0 : Option (Grid 11) := box36653_14_gram185_run0Rows.map Grid.ofRows
private theorem box36653_14_gram185_run0_eq : (box36653_14_gram184_left.bind (run row36653Orientation.signs 7 0xa052a685a2856052821065a881a5)) = box36653_14_gram185_run0 := by decide +kernel

private theorem box36653_14_gram185_run : box36653_14_gram184_left.bind (run row36653Orientation.signs 7 0xa052a685a2856052821065a881a5) = box36653_14_gram185_run0 :=
  box36653_14_gram185_run0_eq

private def box36653_14_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram185_run0 0 0 0 5 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram185_left : Option (Grid 11) := box36653_14_gram185_leftRows.map Grid.ofRows
private theorem box36653_14_gram185_left_eq : splitChild? row36653Orientation.signs box36653_14_gram185_run0 0 0 0 5 (126695877778564) false = box36653_14_gram185_left := by decide +kernel

private def box36653_14_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram185_run0 0 0 0 5 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram185_right : Option (Grid 11) := box36653_14_gram185_rightRows.map Grid.ofRows
private theorem box36653_14_gram185_right_eq : splitChild? row36653Orientation.signs box36653_14_gram185_run0 0 0 0 5 (126695877778564) true = box36653_14_gram185_right := by decide +kernel

private def box36653_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram185_left.bind (run row36653Orientation.signs 8 0x408664a242104086a36064a8428664a0a6808210a0522150))).map Grid.toRows)
private def box36653_14_gram186_run0 : Option (Grid 11) := box36653_14_gram186_run0Rows.map Grid.ofRows
private theorem box36653_14_gram186_run0_eq : (box36653_14_gram185_left.bind (run row36653Orientation.signs 8 0x408664a242104086a36064a8428664a0a6808210a0522150)) = box36653_14_gram186_run0 := by decide +kernel

private def box36653_14_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram186_run0.bind (run row36653Orientation.signs 4 0x408664a242104086))).map Grid.toRows)
private def box36653_14_gram186_run8 : Option (Grid 11) := box36653_14_gram186_run8Rows.map Grid.ofRows
private theorem box36653_14_gram186_run8_eq : (box36653_14_gram186_run0.bind (run row36653Orientation.signs 4 0x408664a242104086)) = box36653_14_gram186_run8 := by decide +kernel

private theorem box36653_14_gram186_run : box36653_14_gram185_left.bind (run row36653Orientation.signs 12 0x408664a242104086a36064a8428664a0a6808210a0522150) = box36653_14_gram186_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x408664a242104086a36064a8428664a0a6808210a0522150 box36653_14_gram186_run0_eq (box36653_14_gram186_run8_eq)

private def box36653_14_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram186_run8 0 0 0 8 (28069434922940) false).map Grid.toRows)
private def box36653_14_gram186_left : Option (Grid 11) := box36653_14_gram186_leftRows.map Grid.ofRows
private theorem box36653_14_gram186_left_eq : splitChild? row36653Orientation.signs box36653_14_gram186_run8 0 0 0 8 (28069434922940) false = box36653_14_gram186_left := by decide +kernel

private def box36653_14_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram186_run8 0 0 0 8 (28069434922940) true).map Grid.toRows)
private def box36653_14_gram186_right : Option (Grid 11) := box36653_14_gram186_rightRows.map Grid.ofRows
private theorem box36653_14_gram186_right_eq : splitChild? row36653Orientation.signs box36653_14_gram186_run8 0 0 0 8 (28069434922940) true = box36653_14_gram186_right := by decide +kernel

private def box36653_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram186_left.bind (run row36653Orientation.signs 8 0x80a5a054a0634081a680638081505410))).map Grid.toRows)
private def box36653_14_gram187_run0 : Option (Grid 11) := box36653_14_gram187_run0Rows.map Grid.ofRows
private theorem box36653_14_gram187_run0_eq : (box36653_14_gram186_left.bind (run row36653Orientation.signs 8 0x80a5a054a0634081a680638081505410)) = box36653_14_gram187_run0 := by decide +kernel

private theorem box36653_14_gram187_run : box36653_14_gram186_left.bind (run row36653Orientation.signs 8 0x80a5a054a0634081a680638081505410) = box36653_14_gram187_run0 :=
  box36653_14_gram187_run0_eq

def box36653_14_gram187 : Tree 11 := .close 8 0x80a5a054a0634081a680638081505410
private theorem box36653_14_gram187_checked : box36653_14_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram186_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram187_run (by decide +kernel)

private def box36653_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram186_right.bind (run row36653Orientation.signs 8 0x50a880a5a054a083a360541040a5a0835410))).map Grid.toRows)
private def box36653_14_gram188_run0 : Option (Grid 11) := box36653_14_gram188_run0Rows.map Grid.ofRows
private theorem box36653_14_gram188_run0_eq : (box36653_14_gram186_right.bind (run row36653Orientation.signs 8 0x50a880a5a054a083a360541040a5a0835410)) = box36653_14_gram188_run0 := by decide +kernel

private def box36653_14_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram188_run0.bind (run row36653Orientation.signs 1 0x50a8))).map Grid.toRows)
private def box36653_14_gram188_run8 : Option (Grid 11) := box36653_14_gram188_run8Rows.map Grid.ofRows
private theorem box36653_14_gram188_run8_eq : (box36653_14_gram188_run0.bind (run row36653Orientation.signs 1 0x50a8)) = box36653_14_gram188_run8 := by decide +kernel

private theorem box36653_14_gram188_run : box36653_14_gram186_right.bind (run row36653Orientation.signs 9 0x50a880a5a054a083a360541040a5a0835410) = box36653_14_gram188_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x50a880a5a054a083a360541040a5a0835410 box36653_14_gram188_run0_eq (box36653_14_gram188_run8_eq)

def box36653_14_gram188 : Tree 11 := .close 9 0x50a880a5a054a083a360541040a5a0835410
private theorem box36653_14_gram188_checked : box36653_14_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram186_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram188_run (by decide +kernel)

def box36653_14_gram186 : Tree 11 := .split 12 0x408664a242104086a36064a8428664a0a6808210a0522150 0 8 (28069434922940) box36653_14_gram187 box36653_14_gram188
private theorem box36653_14_gram186_checked : box36653_14_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram185_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram186_run box36653_14_gram186_left_eq box36653_14_gram186_right_eq box36653_14_gram187_checked box36653_14_gram188_checked

private def box36653_14_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram185_right.bind (run row36653Orientation.signs 8 0xa650652060a4a063a680a360a0545410408664a0a68060524051))).map Grid.toRows)
private def box36653_14_gram189_run0 : Option (Grid 11) := box36653_14_gram189_run0Rows.map Grid.ofRows
private theorem box36653_14_gram189_run0_eq : (box36653_14_gram185_right.bind (run row36653Orientation.signs 8 0xa650652060a4a063a680a360a0545410408664a0a68060524051)) = box36653_14_gram189_run0 := by decide +kernel

private def box36653_14_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram189_run0.bind (run row36653Orientation.signs 5 0xa650652060a4a063a680))).map Grid.toRows)
private def box36653_14_gram189_run8 : Option (Grid 11) := box36653_14_gram189_run8Rows.map Grid.ofRows
private theorem box36653_14_gram189_run8_eq : (box36653_14_gram189_run0.bind (run row36653Orientation.signs 5 0xa650652060a4a063a680)) = box36653_14_gram189_run8 := by decide +kernel

private theorem box36653_14_gram189_run : box36653_14_gram185_right.bind (run row36653Orientation.signs 13 0xa650652060a4a063a680a360a0545410408664a0a68060524051) = box36653_14_gram189_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa650652060a4a063a680a360a0545410408664a0a68060524051 box36653_14_gram189_run0_eq (box36653_14_gram189_run8_eq)

def box36653_14_gram189 : Tree 11 := .close 13 0xa650652060a4a063a680a360a0545410408664a0a68060524051
private theorem box36653_14_gram189_checked : box36653_14_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram185_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram189_run (by decide +kernel)

def box36653_14_gram185 : Tree 11 := .split 7 0xa052a685a2856052821065a881a5 0 5 (126695877778564) box36653_14_gram186 box36653_14_gram189
private theorem box36653_14_gram185_checked : box36653_14_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram184_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram185_run box36653_14_gram185_left_eq box36653_14_gram185_right_eq box36653_14_gram186_checked box36653_14_gram189_checked

private def box36653_14_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram184_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_14_gram190_run0 : Option (Grid 11) := box36653_14_gram190_run0Rows.map Grid.ofRows
private theorem box36653_14_gram190_run0_eq : (box36653_14_gram184_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_14_gram190_run0 := by decide +kernel

private theorem box36653_14_gram190_run : box36653_14_gram184_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_14_gram190_run0 :=
  box36653_14_gram190_run0_eq

private def box36653_14_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram190_run0 0 0 0 5 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram190_left : Option (Grid 11) := box36653_14_gram190_leftRows.map Grid.ofRows
private theorem box36653_14_gram190_left_eq : splitChild? row36653Orientation.signs box36653_14_gram190_run0 0 0 0 5 (126695877778564) false = box36653_14_gram190_left := by decide +kernel

private def box36653_14_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram190_run0 0 0 0 5 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram190_right : Option (Grid 11) := box36653_14_gram190_rightRows.map Grid.ofRows
private theorem box36653_14_gram190_right_eq : splitChild? row36653Orientation.signs box36653_14_gram190_run0 0 0 0 5 (126695877778564) true = box36653_14_gram190_right := by decide +kernel

private def box36653_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram190_left.bind (run row36653Orientation.signs 3 0x3120a0522150))).map Grid.toRows)
private def box36653_14_gram191_run0 : Option (Grid 11) := box36653_14_gram191_run0Rows.map Grid.ofRows
private theorem box36653_14_gram191_run0_eq : (box36653_14_gram190_left.bind (run row36653Orientation.signs 3 0x3120a0522150)) = box36653_14_gram191_run0 := by decide +kernel

private theorem box36653_14_gram191_run : box36653_14_gram190_left.bind (run row36653Orientation.signs 3 0x3120a0522150) = box36653_14_gram191_run0 :=
  box36653_14_gram191_run0_eq

private def box36653_14_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram191_run0 0 0 0 8 (28069434922940) false).map Grid.toRows)
private def box36653_14_gram191_left : Option (Grid 11) := box36653_14_gram191_leftRows.map Grid.ofRows
private theorem box36653_14_gram191_left_eq : splitChild? row36653Orientation.signs box36653_14_gram191_run0 0 0 0 8 (28069434922940) false = box36653_14_gram191_left := by decide +kernel

private def box36653_14_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram191_run0 0 0 0 8 (28069434922940) true).map Grid.toRows)
private def box36653_14_gram191_right : Option (Grid 11) := box36653_14_gram191_rightRows.map Grid.ofRows
private theorem box36653_14_gram191_right_eq : splitChild? row36653Orientation.signs box36653_14_gram191_run0 0 0 0 8 (28069434922940) true = box36653_14_gram191_right := by decide +kernel

private def box36653_14_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram191_left.bind (run row36653Orientation.signs 8 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a16561846532315064a853a8a365a6806580a180a685a085a05261326032612053103210a286a08360836582318082508150))).map Grid.toRows)
private def box36653_14_gram192_run0 : Option (Grid 11) := box36653_14_gram192_run0Rows.map Grid.ofRows
private theorem box36653_14_gram192_run0_eq : (box36653_14_gram191_left.bind (run row36653Orientation.signs 8 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a16561846532315064a853a8a365a6806580a180a685a085a05261326032612053103210a286a08360836582318082508150)) = box36653_14_gram192_run0 := by decide +kernel

private def box36653_14_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram192_run0.bind (run row36653Orientation.signs 8 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a16561846532315064a853a8a365a6806580a180a685a085a0526132603261205310))).map Grid.toRows)
private def box36653_14_gram192_run8 : Option (Grid 11) := box36653_14_gram192_run8Rows.map Grid.ofRows
private theorem box36653_14_gram192_run8_eq : (box36653_14_gram192_run0.bind (run row36653Orientation.signs 8 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a16561846532315064a853a8a365a6806580a180a685a085a0526132603261205310)) = box36653_14_gram192_run8 := by decide +kernel

private def box36653_14_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram192_run8.bind (run row36653Orientation.signs 8 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a16561846532315064a853a8a365a6806580))).map Grid.toRows)
private def box36653_14_gram192_run16 : Option (Grid 11) := box36653_14_gram192_run16Rows.map Grid.ofRows
private theorem box36653_14_gram192_run16_eq : (box36653_14_gram192_run8.bind (run row36653Orientation.signs 8 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a16561846532315064a853a8a365a6806580)) = box36653_14_gram192_run16 := by decide +kernel

private def box36653_14_gram192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram192_run16.bind (run row36653Orientation.signs 8 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a165))).map Grid.toRows)
private def box36653_14_gram192_run24 : Option (Grid 11) := box36653_14_gram192_run24Rows.map Grid.ofRows
private theorem box36653_14_gram192_run24_eq : (box36653_14_gram192_run16.bind (run row36653Orientation.signs 8 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a165)) = box36653_14_gram192_run24 := by decide +kernel

private def box36653_14_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram192_run24.bind (run row36653Orientation.signs 8 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a1653165))).map Grid.toRows)
private def box36653_14_gram192_run32 : Option (Grid 11) := box36653_14_gram192_run32Rows.map Grid.ofRows
private theorem box36653_14_gram192_run32_eq : (box36653_14_gram192_run24.bind (run row36653Orientation.signs 8 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a1653165)) = box36653_14_gram192_run32 := by decide +kernel

private def box36653_14_gram192_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram192_run32.bind (run row36653Orientation.signs 8 0x4021216021304210321042864086316561a46084653264a14051a680))).map Grid.toRows)
private def box36653_14_gram192_run40 : Option (Grid 11) := box36653_14_gram192_run40Rows.map Grid.ofRows
private theorem box36653_14_gram192_run40_eq : (box36653_14_gram192_run32.bind (run row36653Orientation.signs 8 0x4021216021304210321042864086316561a46084653264a14051a680)) = box36653_14_gram192_run40 := by decide +kernel

private def box36653_14_gram192_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram192_run40.bind (run row36653Orientation.signs 6 0x402121602130421032104286))).map Grid.toRows)
private def box36653_14_gram192_run48 : Option (Grid 11) := box36653_14_gram192_run48Rows.map Grid.ofRows
private theorem box36653_14_gram192_run48_eq : (box36653_14_gram192_run40.bind (run row36653Orientation.signs 6 0x402121602130421032104286)) = box36653_14_gram192_run48 := by decide +kernel

private theorem box36653_14_gram192_run : box36653_14_gram191_left.bind (run row36653Orientation.signs 54 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a16561846532315064a853a8a365a6806580a180a685a085a05261326032612053103210a286a08360836582318082508150) = box36653_14_gram192_run48 :=
  run_from_eq row36653Orientation.signs 8 46 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a16561846532315064a853a8a365a6806580a180a685a085a05261326032612053103210a286a08360836582318082508150 box36653_14_gram192_run0_eq (run_from_eq row36653Orientation.signs 8 38 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a16561846532315064a853a8a365a6806580a180a685a085a0526132603261205310 box36653_14_gram192_run8_eq (run_from_eq row36653Orientation.signs 8 30 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a16561846532315064a853a8a365a6806580 box36653_14_gram192_run16_eq (run_from_eq row36653Orientation.signs 8 22 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a165 box36653_14_gram192_run24_eq (run_from_eq row36653Orientation.signs 8 14 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a1653165 box36653_14_gram192_run32_eq (run_from_eq row36653Orientation.signs 8 6 0x4021216021304210321042864086316561a46084653264a14051a680 box36653_14_gram192_run40_eq (box36653_14_gram192_run48_eq))))))

def box36653_14_gram192 : Tree 11 := .close 54 0x4021216021304210321042864086316561a46084653264a14051a68021306120321054a653a64086a165316561a460536532603264a1321053a6a16561846532315064a853a8a365a6806580a180a685a085a05261326032612053103210a286a08360836582318082508150
private theorem box36653_14_gram192_checked : box36653_14_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram191_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram192_run (by decide +kernel)

private def box36653_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram191_right.bind (run row36653Orientation.signs 2 0x32103180))).map Grid.toRows)
private def box36653_14_gram193_run0 : Option (Grid 11) := box36653_14_gram193_run0Rows.map Grid.ofRows
private theorem box36653_14_gram193_run0_eq : (box36653_14_gram191_right.bind (run row36653Orientation.signs 2 0x32103180)) = box36653_14_gram193_run0 := by decide +kernel

private theorem box36653_14_gram193_run : box36653_14_gram191_right.bind (run row36653Orientation.signs 2 0x32103180) = box36653_14_gram193_run0 :=
  box36653_14_gram193_run0_eq

private def box36653_14_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram193_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram193_left : Option (Grid 11) := box36653_14_gram193_leftRows.map Grid.ofRows
private theorem box36653_14_gram193_left_eq : splitChild? row36653Orientation.signs box36653_14_gram193_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram193_left := by decide +kernel

private def box36653_14_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram193_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram193_right : Option (Grid 11) := box36653_14_gram193_rightRows.map Grid.ofRows
private theorem box36653_14_gram193_right_eq : splitChild? row36653Orientation.signs box36653_14_gram193_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram193_right := by decide +kernel

private def box36653_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram193_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a362a052a685a28565828250))).map Grid.toRows)
private def box36653_14_gram194_run0 : Option (Grid 11) := box36653_14_gram194_run0Rows.map Grid.ofRows
private theorem box36653_14_gram194_run0_eq : (box36653_14_gram193_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a362a052a685a28565828250)) = box36653_14_gram194_run0 := by decide +kernel

private def box36653_14_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram194_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_14_gram194_run8 : Option (Grid 11) := box36653_14_gram194_run8Rows.map Grid.ofRows
private theorem box36653_14_gram194_run8_eq : (box36653_14_gram194_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_14_gram194_run8 := by decide +kernel

private theorem box36653_14_gram194_run : box36653_14_gram193_left.bind (run row36653Orientation.signs 9 0x80a5a085a083a362a052a685a28565828250) = box36653_14_gram194_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a085a083a362a052a685a28565828250 box36653_14_gram194_run0_eq (box36653_14_gram194_run8_eq)

def box36653_14_gram194 : Tree 11 := .close 9 0x80a5a085a083a362a052a685a28565828250
private theorem box36653_14_gram194_checked : box36653_14_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram193_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram194_run (by decide +kernel)

private def box36653_14_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram193_right.bind (run row36653Orientation.signs 4 0x80a5a083a380a085))).map Grid.toRows)
private def box36653_14_gram195_run0 : Option (Grid 11) := box36653_14_gram195_run0Rows.map Grid.ofRows
private theorem box36653_14_gram195_run0_eq : (box36653_14_gram193_right.bind (run row36653Orientation.signs 4 0x80a5a083a380a085)) = box36653_14_gram195_run0 := by decide +kernel

private theorem box36653_14_gram195_run : box36653_14_gram193_right.bind (run row36653Orientation.signs 4 0x80a5a083a380a085) = box36653_14_gram195_run0 :=
  box36653_14_gram195_run0_eq

def box36653_14_gram195 : Tree 11 := .close 4 0x80a5a083a380a085
private theorem box36653_14_gram195_checked : box36653_14_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram193_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram195_run (by decide +kernel)

def box36653_14_gram193 : Tree 11 := .split 2 0x32103180 5 8 (-126695877778564) box36653_14_gram194 box36653_14_gram195
private theorem box36653_14_gram193_checked : box36653_14_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram191_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram193_run box36653_14_gram193_left_eq box36653_14_gram193_right_eq box36653_14_gram194_checked box36653_14_gram195_checked

def box36653_14_gram191 : Tree 11 := .split 3 0x3120a0522150 0 8 (28069434922940) box36653_14_gram192 box36653_14_gram193
private theorem box36653_14_gram191_checked : box36653_14_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram190_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram191_run box36653_14_gram191_left_eq box36653_14_gram191_right_eq box36653_14_gram192_checked box36653_14_gram193_checked

private def box36653_14_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram190_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram196_run0 : Option (Grid 11) := box36653_14_gram196_run0Rows.map Grid.ofRows
private theorem box36653_14_gram196_run0_eq : (box36653_14_gram190_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram196_run0 := by decide +kernel

private theorem box36653_14_gram196_run : box36653_14_gram190_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram196_run0 :=
  box36653_14_gram196_run0_eq

private def box36653_14_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram196_run0 0 0 0 8 (28069434922940) false).map Grid.toRows)
private def box36653_14_gram196_left : Option (Grid 11) := box36653_14_gram196_leftRows.map Grid.ofRows
private theorem box36653_14_gram196_left_eq : splitChild? row36653Orientation.signs box36653_14_gram196_run0 0 0 0 8 (28069434922940) false = box36653_14_gram196_left := by decide +kernel

private def box36653_14_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram196_run0 0 0 0 8 (28069434922940) true).map Grid.toRows)
private def box36653_14_gram196_right : Option (Grid 11) := box36653_14_gram196_rightRows.map Grid.ofRows
private theorem box36653_14_gram196_right_eq : splitChild? row36653Orientation.signs box36653_14_gram196_run0 0 0 0 8 (28069434922940) true = box36653_14_gram196_right := by decide +kernel

private def box36653_14_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram196_left.bind (run row36653Orientation.signs 8 0x64a8a685603265206120531032106083603231808150))).map Grid.toRows)
private def box36653_14_gram197_run0 : Option (Grid 11) := box36653_14_gram197_run0Rows.map Grid.ofRows
private theorem box36653_14_gram197_run0_eq : (box36653_14_gram196_left.bind (run row36653Orientation.signs 8 0x64a8a685603265206120531032106083603231808150)) = box36653_14_gram197_run0 := by decide +kernel

private def box36653_14_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram197_run0.bind (run row36653Orientation.signs 3 0x64a8a6856032))).map Grid.toRows)
private def box36653_14_gram197_run8 : Option (Grid 11) := box36653_14_gram197_run8Rows.map Grid.ofRows
private theorem box36653_14_gram197_run8_eq : (box36653_14_gram197_run0.bind (run row36653Orientation.signs 3 0x64a8a6856032)) = box36653_14_gram197_run8 := by decide +kernel

private theorem box36653_14_gram197_run : box36653_14_gram196_left.bind (run row36653Orientation.signs 11 0x64a8a685603265206120531032106083603231808150) = box36653_14_gram197_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x64a8a685603265206120531032106083603231808150 box36653_14_gram197_run0_eq (box36653_14_gram197_run8_eq)

private def box36653_14_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram197_run8 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram197_left : Option (Grid 11) := box36653_14_gram197_leftRows.map Grid.ofRows
private theorem box36653_14_gram197_left_eq : splitChild? row36653Orientation.signs box36653_14_gram197_run8 0 0 5 8 (-126695877778564) false = box36653_14_gram197_left := by decide +kernel

private def box36653_14_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram197_run8 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram197_right : Option (Grid 11) := box36653_14_gram197_rightRows.map Grid.ofRows
private theorem box36653_14_gram197_right_eq : splitChild? row36653Orientation.signs box36653_14_gram197_run8 0 0 5 8 (-126695877778564) true = box36653_14_gram197_right := by decide +kernel

private def box36653_14_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram197_left.bind (run row36653Orientation.signs 8 0x504154a6408660536532a68064a853a8a685a085a365a0656052653265a853a8a386a685))).map Grid.toRows)
private def box36653_14_gram198_run0 : Option (Grid 11) := box36653_14_gram198_run0Rows.map Grid.ofRows
private theorem box36653_14_gram198_run0_eq : (box36653_14_gram197_left.bind (run row36653Orientation.signs 8 0x504154a6408660536532a68064a853a8a685a085a365a0656052653265a853a8a386a685)) = box36653_14_gram198_run0 := by decide +kernel

private def box36653_14_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram198_run0.bind (run row36653Orientation.signs 8 0x504154a6408660536532a68064a853a8a685a085))).map Grid.toRows)
private def box36653_14_gram198_run8 : Option (Grid 11) := box36653_14_gram198_run8Rows.map Grid.ofRows
private theorem box36653_14_gram198_run8_eq : (box36653_14_gram198_run0.bind (run row36653Orientation.signs 8 0x504154a6408660536532a68064a853a8a685a085)) = box36653_14_gram198_run8 := by decide +kernel

private def box36653_14_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram198_run8.bind (run row36653Orientation.signs 2 0x504154a6))).map Grid.toRows)
private def box36653_14_gram198_run16 : Option (Grid 11) := box36653_14_gram198_run16Rows.map Grid.ofRows
private theorem box36653_14_gram198_run16_eq : (box36653_14_gram198_run8.bind (run row36653Orientation.signs 2 0x504154a6)) = box36653_14_gram198_run16 := by decide +kernel

private theorem box36653_14_gram198_run : box36653_14_gram197_left.bind (run row36653Orientation.signs 18 0x504154a6408660536532a68064a853a8a685a085a365a0656052653265a853a8a386a685) = box36653_14_gram198_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x504154a6408660536532a68064a853a8a685a085a365a0656052653265a853a8a386a685 box36653_14_gram198_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x504154a6408660536532a68064a853a8a685a085 box36653_14_gram198_run8_eq (box36653_14_gram198_run16_eq))

def box36653_14_gram198 : Tree 11 := .close 18 0x504154a6408660536532a68064a853a8a685a085a365a0656052653265a853a8a386a685
private theorem box36653_14_gram198_checked : box36653_14_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram197_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram198_run (by decide +kernel)

private def box36653_14_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram197_right.bind (run row36653Orientation.signs 8 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685a365a1653165618465326132603264a1a680a180321064a853a8a685a285a085a3656184613265805380318082508150))).map Grid.toRows)
private def box36653_14_gram199_run0 : Option (Grid 11) := box36653_14_gram199_run0Rows.map Grid.ofRows
private theorem box36653_14_gram199_run0_eq : (box36653_14_gram197_right.bind (run row36653Orientation.signs 8 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685a365a1653165618465326132603264a1a680a180321064a853a8a685a285a085a3656184613265805380318082508150)) = box36653_14_gram199_run0 := by decide +kernel

private def box36653_14_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram199_run0.bind (run row36653Orientation.signs 8 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685a365a1653165618465326132603264a1a680a180321064a853a8a685a285a085))).map Grid.toRows)
private def box36653_14_gram199_run8 : Option (Grid 11) := box36653_14_gram199_run8Rows.map Grid.ofRows
private theorem box36653_14_gram199_run8_eq : (box36653_14_gram199_run0.bind (run row36653Orientation.signs 8 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685a365a1653165618465326132603264a1a680a180321064a853a8a685a285a085)) = box36653_14_gram199_run8 := by decide +kernel

private def box36653_14_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram199_run8.bind (run row36653Orientation.signs 8 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685a365a1653165618465326132603264a1))).map Grid.toRows)
private def box36653_14_gram199_run16 : Option (Grid 11) := box36653_14_gram199_run16Rows.map Grid.ofRows
private theorem box36653_14_gram199_run16_eq : (box36653_14_gram199_run8.bind (run row36653Orientation.signs 8 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685a365a1653165618465326132603264a1)) = box36653_14_gram199_run16 := by decide +kernel

private def box36653_14_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram199_run16.bind (run row36653Orientation.signs 8 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685))).map Grid.toRows)
private def box36653_14_gram199_run24 : Option (Grid 11) := box36653_14_gram199_run24Rows.map Grid.ofRows
private theorem box36653_14_gram199_run24_eq : (box36653_14_gram199_run16.bind (run row36653Orientation.signs 8 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685)) = box36653_14_gram199_run24 := by decide +kernel

private def box36653_14_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram199_run24.bind (run row36653Orientation.signs 8 0x504242a154614051648054206120541021a642864086a685a16561a46084))).map Grid.toRows)
private def box36653_14_gram199_run32 : Option (Grid 11) := box36653_14_gram199_run32Rows.map Grid.ofRows
private theorem box36653_14_gram199_run32_eq : (box36653_14_gram199_run24.bind (run row36653Orientation.signs 8 0x504242a154614051648054206120541021a642864086a685a16561a46084)) = box36653_14_gram199_run32 := by decide +kernel

private def box36653_14_gram199_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram199_run32.bind (run row36653Orientation.signs 7 0x504242a154614051648054206120))).map Grid.toRows)
private def box36653_14_gram199_run40 : Option (Grid 11) := box36653_14_gram199_run40Rows.map Grid.ofRows
private theorem box36653_14_gram199_run40_eq : (box36653_14_gram199_run32.bind (run row36653Orientation.signs 7 0x504242a154614051648054206120)) = box36653_14_gram199_run40 := by decide +kernel

private theorem box36653_14_gram199_run : box36653_14_gram197_right.bind (run row36653Orientation.signs 47 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685a365a1653165618465326132603264a1a680a180321064a853a8a685a285a085a3656184613265805380318082508150) = box36653_14_gram199_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685a365a1653165618465326132603264a1a680a180321064a853a8a685a285a085a3656184613265805380318082508150 box36653_14_gram199_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685a365a1653165618465326132603264a1a680a180321064a853a8a685a285a085 box36653_14_gram199_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685a365a1653165618465326132603264a1 box36653_14_gram199_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685 box36653_14_gram199_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x504242a154614051648054206120541021a642864086a685a16561a46084 box36653_14_gram199_run32_eq (box36653_14_gram199_run40_eq)))))

def box36653_14_gram199 : Tree 11 := .close 47 0x504242a154614051648054206120541021a642864086a685a16561a46084a263653264a14051321053a854a6a685a365a1653165618465326132603264a1a680a180321064a853a8a685a285a085a3656184613265805380318082508150
private theorem box36653_14_gram199_checked : box36653_14_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram197_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram199_run (by decide +kernel)

def box36653_14_gram197 : Tree 11 := .split 11 0x64a8a685603265206120531032106083603231808150 5 8 (-126695877778564) box36653_14_gram198 box36653_14_gram199
private theorem box36653_14_gram197_checked : box36653_14_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram196_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram197_run box36653_14_gram197_left_eq box36653_14_gram197_right_eq box36653_14_gram198_checked box36653_14_gram199_checked

private theorem box36653_14_gram200_run : box36653_14_gram196_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram196_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram196_right

private def box36653_14_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram196_right 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram200_left : Option (Grid 11) := box36653_14_gram200_leftRows.map Grid.ofRows
private theorem box36653_14_gram200_left_eq : splitChild? row36653Orientation.signs box36653_14_gram196_right 0 0 5 8 (-126695877778564) false = box36653_14_gram200_left := by decide +kernel

private def box36653_14_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram196_right 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram200_right : Option (Grid 11) := box36653_14_gram200_rightRows.map Grid.ofRows
private theorem box36653_14_gram200_right_eq : splitChild? row36653Orientation.signs box36653_14_gram196_right 0 0 5 8 (-126695877778564) true = box36653_14_gram200_right := by decide +kernel

private def box36653_14_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram200_left.bind (run row36653Orientation.signs 8 0x80a5a083a360a083a680a685a085a052605265a8a285))).map Grid.toRows)
private def box36653_14_gram201_run0 : Option (Grid 11) := box36653_14_gram201_run0Rows.map Grid.ofRows
private theorem box36653_14_gram201_run0_eq : (box36653_14_gram200_left.bind (run row36653Orientation.signs 8 0x80a5a083a360a083a680a685a085a052605265a8a285)) = box36653_14_gram201_run0 := by decide +kernel

private def box36653_14_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram201_run0.bind (run row36653Orientation.signs 3 0x80a5a083a360))).map Grid.toRows)
private def box36653_14_gram201_run8 : Option (Grid 11) := box36653_14_gram201_run8Rows.map Grid.ofRows
private theorem box36653_14_gram201_run8_eq : (box36653_14_gram201_run0.bind (run row36653Orientation.signs 3 0x80a5a083a360)) = box36653_14_gram201_run8 := by decide +kernel

private theorem box36653_14_gram201_run : box36653_14_gram200_left.bind (run row36653Orientation.signs 11 0x80a5a083a360a083a680a685a085a052605265a8a285) = box36653_14_gram201_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a360a083a680a685a085a052605265a8a285 box36653_14_gram201_run0_eq (box36653_14_gram201_run8_eq)

def box36653_14_gram201 : Tree 11 := .close 11 0x80a5a083a360a083a680a685a085a052605265a8a285
private theorem box36653_14_gram201_checked : box36653_14_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram200_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram201_run (by decide +kernel)

private def box36653_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram200_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a365653253a8a365a0525310321053a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_14_gram202_run0 : Option (Grid 11) := box36653_14_gram202_run0Rows.map Grid.ofRows
private theorem box36653_14_gram202_run0_eq : (box36653_14_gram200_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a365653253a8a365a0525310321053a8a386a685a2856582318082508150)) = box36653_14_gram202_run0 := by decide +kernel

private def box36653_14_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram202_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a365653253a8a365a05253103210))).map Grid.toRows)
private def box36653_14_gram202_run8 : Option (Grid 11) := box36653_14_gram202_run8Rows.map Grid.ofRows
private theorem box36653_14_gram202_run8_eq : (box36653_14_gram202_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a365653253a8a365a05253103210)) = box36653_14_gram202_run8 := by decide +kernel

private def box36653_14_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram202_run8.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_14_gram202_run16 : Option (Grid 11) := box36653_14_gram202_run16Rows.map Grid.ofRows
private theorem box36653_14_gram202_run16_eq : (box36653_14_gram202_run8.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_14_gram202_run16 := by decide +kernel

private theorem box36653_14_gram202_run : box36653_14_gram200_right.bind (run row36653Orientation.signs 18 0x80a5a085a083a365653253a8a365a0525310321053a8a386a685a2856582318082508150) = box36653_14_gram202_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x80a5a085a083a365653253a8a365a0525310321053a8a386a685a2856582318082508150 box36653_14_gram202_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x80a5a085a083a365653253a8a365a05253103210 box36653_14_gram202_run8_eq (box36653_14_gram202_run16_eq))

def box36653_14_gram202 : Tree 11 := .close 18 0x80a5a085a083a365653253a8a365a0525310321053a8a386a685a2856582318082508150
private theorem box36653_14_gram202_checked : box36653_14_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram200_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram202_run (by decide +kernel)

def box36653_14_gram200 : Tree 11 := .split 0 0x0 5 8 (-126695877778564) box36653_14_gram201 box36653_14_gram202
private theorem box36653_14_gram200_checked : box36653_14_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram196_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram200_run box36653_14_gram200_left_eq box36653_14_gram200_right_eq box36653_14_gram201_checked box36653_14_gram202_checked

def box36653_14_gram196 : Tree 11 := .split 1 0x2150 0 8 (28069434922940) box36653_14_gram197 box36653_14_gram200
private theorem box36653_14_gram196_checked : box36653_14_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram190_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram196_run box36653_14_gram196_left_eq box36653_14_gram196_right_eq box36653_14_gram197_checked box36653_14_gram200_checked

def box36653_14_gram190 : Tree 11 := .split 2 0xa052a285 0 5 (126695877778564) box36653_14_gram191 box36653_14_gram196
private theorem box36653_14_gram190_checked : box36653_14_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram184_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram190_run box36653_14_gram190_left_eq box36653_14_gram190_right_eq box36653_14_gram191_checked box36653_14_gram196_checked

def box36653_14_gram184 : Tree 11 := .split 1 0xa083 5 8 (-151352488492470) box36653_14_gram185 box36653_14_gram190
private theorem box36653_14_gram184_checked : box36653_14_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram183_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram184_run box36653_14_gram184_left_eq box36653_14_gram184_right_eq box36653_14_gram185_checked box36653_14_gram190_checked

private def box36653_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram183_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_14_gram203_run0 : Option (Grid 11) := box36653_14_gram203_run0Rows.map Grid.ofRows
private theorem box36653_14_gram203_run0_eq : (box36653_14_gram183_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_14_gram203_run0 := by decide +kernel

private theorem box36653_14_gram203_run : box36653_14_gram183_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_14_gram203_run0 :=
  box36653_14_gram203_run0_eq

private def box36653_14_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram203_run0 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram203_left : Option (Grid 11) := box36653_14_gram203_leftRows.map Grid.ofRows
private theorem box36653_14_gram203_left_eq : splitChild? row36653Orientation.signs box36653_14_gram203_run0 0 0 5 8 (-151352488492470) false = box36653_14_gram203_left := by decide +kernel

private def box36653_14_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram203_run0 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram203_right : Option (Grid 11) := box36653_14_gram203_rightRows.map Grid.ofRows
private theorem box36653_14_gram203_right_eq : splitChild? row36653Orientation.signs box36653_14_gram203_run0 0 0 5 8 (-151352488492470) true = box36653_14_gram203_right := by decide +kernel

private def box36653_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram203_left.bind (run row36653Orientation.signs 5 0xa685a154605265a854a8))).map Grid.toRows)
private def box36653_14_gram204_run0 : Option (Grid 11) := box36653_14_gram204_run0Rows.map Grid.ofRows
private theorem box36653_14_gram204_run0_eq : (box36653_14_gram203_left.bind (run row36653Orientation.signs 5 0xa685a154605265a854a8)) = box36653_14_gram204_run0 := by decide +kernel

private theorem box36653_14_gram204_run : box36653_14_gram203_left.bind (run row36653Orientation.signs 5 0xa685a154605265a854a8) = box36653_14_gram204_run0 :=
  box36653_14_gram204_run0_eq

private def box36653_14_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram204_run0 0 0 0 5 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram204_left : Option (Grid 11) := box36653_14_gram204_leftRows.map Grid.ofRows
private theorem box36653_14_gram204_left_eq : splitChild? row36653Orientation.signs box36653_14_gram204_run0 0 0 0 5 (126695877778564) false = box36653_14_gram204_left := by decide +kernel

private def box36653_14_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram204_run0 0 0 0 5 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram204_right : Option (Grid 11) := box36653_14_gram204_rightRows.map Grid.ofRows
private theorem box36653_14_gram204_right_eq : splitChild? row36653Orientation.signs box36653_14_gram204_run0 0 0 0 5 (126695877778564) true = box36653_14_gram204_right := by decide +kernel

private def box36653_14_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram204_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150))).map Grid.toRows)
private def box36653_14_gram205_run0 : Option (Grid 11) := box36653_14_gram205_run0Rows.map Grid.ofRows
private theorem box36653_14_gram205_run0_eq : (box36653_14_gram204_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150)) = box36653_14_gram205_run0 := by decide +kernel

private theorem box36653_14_gram205_run : box36653_14_gram204_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150) = box36653_14_gram205_run0 :=
  box36653_14_gram205_run0_eq

private def box36653_14_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram205_run0 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram205_left : Option (Grid 11) := box36653_14_gram205_leftRows.map Grid.ofRows
private theorem box36653_14_gram205_left_eq : splitChild? row36653Orientation.signs box36653_14_gram205_run0 0 0 0 8 (77382656350752) false = box36653_14_gram205_left := by decide +kernel

private def box36653_14_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram205_run0 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram205_right : Option (Grid 11) := box36653_14_gram205_rightRows.map Grid.ofRows
private theorem box36653_14_gram205_right_eq : splitChild? row36653Orientation.signs box36653_14_gram205_run0 0 0 0 8 (77382656350752) true = box36653_14_gram205_right := by decide +kernel

private def box36653_14_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram205_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a680))).map Grid.toRows)
private def box36653_14_gram206_run0 : Option (Grid 11) := box36653_14_gram206_run0Rows.map Grid.ofRows
private theorem box36653_14_gram206_run0_eq : (box36653_14_gram205_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a680)) = box36653_14_gram206_run0 := by decide +kernel

private theorem box36653_14_gram206_run : box36653_14_gram205_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a680) = box36653_14_gram206_run0 :=
  box36653_14_gram206_run0_eq

def box36653_14_gram206 : Tree 11 := .close 6 0xa450541040a5a083a360a680
private theorem box36653_14_gram206_checked : box36653_14_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram205_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram206_run (by decide +kernel)

private def box36653_14_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram205_right.bind (run row36653Orientation.signs 2 0xa2858210))).map Grid.toRows)
private def box36653_14_gram207_run0 : Option (Grid 11) := box36653_14_gram207_run0Rows.map Grid.ofRows
private theorem box36653_14_gram207_run0_eq : (box36653_14_gram205_right.bind (run row36653Orientation.signs 2 0xa2858210)) = box36653_14_gram207_run0 := by decide +kernel

private theorem box36653_14_gram207_run : box36653_14_gram205_right.bind (run row36653Orientation.signs 2 0xa2858210) = box36653_14_gram207_run0 :=
  box36653_14_gram207_run0_eq

private def box36653_14_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram207_run0 0 0 5 8 (-176009099206376) false).map Grid.toRows)
private def box36653_14_gram207_left : Option (Grid 11) := box36653_14_gram207_leftRows.map Grid.ofRows
private theorem box36653_14_gram207_left_eq : splitChild? row36653Orientation.signs box36653_14_gram207_run0 0 0 5 8 (-176009099206376) false = box36653_14_gram207_left := by decide +kernel

private def box36653_14_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram207_run0 0 0 5 8 (-176009099206376) true).map Grid.toRows)
private def box36653_14_gram207_right : Option (Grid 11) := box36653_14_gram207_rightRows.map Grid.ofRows
private theorem box36653_14_gram207_right_eq : splitChild? row36653Orientation.signs box36653_14_gram207_run0 0 0 5 8 (-176009099206376) true = box36653_14_gram207_right := by decide +kernel

private def box36653_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram207_left.bind (run row36653Orientation.signs 8 0xa520a210a28550a4a154a054a083a360821054a8a68560524081a3216580a18031808150))).map Grid.toRows)
private def box36653_14_gram208_run0 : Option (Grid 11) := box36653_14_gram208_run0Rows.map Grid.ofRows
private theorem box36653_14_gram208_run0_eq : (box36653_14_gram207_left.bind (run row36653Orientation.signs 8 0xa520a210a28550a4a154a054a083a360821054a8a68560524081a3216580a18031808150)) = box36653_14_gram208_run0 := by decide +kernel

private def box36653_14_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram208_run0.bind (run row36653Orientation.signs 8 0xa520a210a28550a4a154a054a083a360821054a8))).map Grid.toRows)
private def box36653_14_gram208_run8 : Option (Grid 11) := box36653_14_gram208_run8Rows.map Grid.ofRows
private theorem box36653_14_gram208_run8_eq : (box36653_14_gram208_run0.bind (run row36653Orientation.signs 8 0xa520a210a28550a4a154a054a083a360821054a8)) = box36653_14_gram208_run8 := by decide +kernel

private def box36653_14_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram208_run8.bind (run row36653Orientation.signs 2 0xa520a210))).map Grid.toRows)
private def box36653_14_gram208_run16 : Option (Grid 11) := box36653_14_gram208_run16Rows.map Grid.ofRows
private theorem box36653_14_gram208_run16_eq : (box36653_14_gram208_run8.bind (run row36653Orientation.signs 2 0xa520a210)) = box36653_14_gram208_run16 := by decide +kernel

private theorem box36653_14_gram208_run : box36653_14_gram207_left.bind (run row36653Orientation.signs 18 0xa520a210a28550a4a154a054a083a360821054a8a68560524081a3216580a18031808150) = box36653_14_gram208_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa520a210a28550a4a154a054a083a360821054a8a68560524081a3216580a18031808150 box36653_14_gram208_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa520a210a28550a4a154a054a083a360821054a8 box36653_14_gram208_run8_eq (box36653_14_gram208_run16_eq))

def box36653_14_gram208 : Tree 11 := .close 18 0xa520a210a28550a4a154a054a083a360821054a8a68560524081a3216580a18031808150
private theorem box36653_14_gram208_checked : box36653_14_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram207_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram208_run (by decide +kernel)

private def box36653_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram207_right.bind (run row36653Orientation.signs 7 0x50a880a5a083a360a680a685a085))).map Grid.toRows)
private def box36653_14_gram209_run0 : Option (Grid 11) := box36653_14_gram209_run0Rows.map Grid.ofRows
private theorem box36653_14_gram209_run0_eq : (box36653_14_gram207_right.bind (run row36653Orientation.signs 7 0x50a880a5a083a360a680a685a085)) = box36653_14_gram209_run0 := by decide +kernel

private theorem box36653_14_gram209_run : box36653_14_gram207_right.bind (run row36653Orientation.signs 7 0x50a880a5a083a360a680a685a085) = box36653_14_gram209_run0 :=
  box36653_14_gram209_run0_eq

def box36653_14_gram209 : Tree 11 := .close 7 0x50a880a5a083a360a680a685a085
private theorem box36653_14_gram209_checked : box36653_14_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram207_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram209_run (by decide +kernel)

def box36653_14_gram207 : Tree 11 := .split 2 0xa2858210 5 8 (-176009099206376) box36653_14_gram208 box36653_14_gram209
private theorem box36653_14_gram207_checked : box36653_14_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram205_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram207_run box36653_14_gram207_left_eq box36653_14_gram207_right_eq box36653_14_gram208_checked box36653_14_gram209_checked

def box36653_14_gram205 : Tree 11 := .split 6 0xa054a052a285821081502150 0 8 (77382656350752) box36653_14_gram206 box36653_14_gram207
private theorem box36653_14_gram205_checked : box36653_14_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram204_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram205_run box36653_14_gram205_left_eq box36653_14_gram205_right_eq box36653_14_gram206_checked box36653_14_gram207_checked

private def box36653_14_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram204_right.bind (run row36653Orientation.signs 6 0xa68560524051815021506520))).map Grid.toRows)
private def box36653_14_gram210_run0 : Option (Grid 11) := box36653_14_gram210_run0Rows.map Grid.ofRows
private theorem box36653_14_gram210_run0_eq : (box36653_14_gram204_right.bind (run row36653Orientation.signs 6 0xa68560524051815021506520)) = box36653_14_gram210_run0 := by decide +kernel

private theorem box36653_14_gram210_run : box36653_14_gram204_right.bind (run row36653Orientation.signs 6 0xa68560524051815021506520) = box36653_14_gram210_run0 :=
  box36653_14_gram210_run0_eq

private def box36653_14_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram210_run0 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram210_left : Option (Grid 11) := box36653_14_gram210_leftRows.map Grid.ofRows
private theorem box36653_14_gram210_left_eq : splitChild? row36653Orientation.signs box36653_14_gram210_run0 0 0 0 8 (77382656350752) false = box36653_14_gram210_left := by decide +kernel

private def box36653_14_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram210_run0 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram210_right : Option (Grid 11) := box36653_14_gram210_rightRows.map Grid.ofRows
private theorem box36653_14_gram210_right_eq : splitChild? row36653Orientation.signs box36653_14_gram210_run0 0 0 0 8 (77382656350752) true = box36653_14_gram210_right := by decide +kernel

private def box36653_14_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram210_left.bind (run row36653Orientation.signs 8 0xa6206084a254a054a083a3605410421042a64286408664a0a680a054a052a28582108150))).map Grid.toRows)
private def box36653_14_gram211_run0 : Option (Grid 11) := box36653_14_gram211_run0Rows.map Grid.ofRows
private theorem box36653_14_gram211_run0_eq : (box36653_14_gram210_left.bind (run row36653Orientation.signs 8 0xa6206084a254a054a083a3605410421042a64286408664a0a680a054a052a28582108150)) = box36653_14_gram211_run0 := by decide +kernel

private def box36653_14_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram211_run0.bind (run row36653Orientation.signs 8 0xa6206084a254a054a083a3605410421042a64286))).map Grid.toRows)
private def box36653_14_gram211_run8 : Option (Grid 11) := box36653_14_gram211_run8Rows.map Grid.ofRows
private theorem box36653_14_gram211_run8_eq : (box36653_14_gram211_run0.bind (run row36653Orientation.signs 8 0xa6206084a254a054a083a3605410421042a64286)) = box36653_14_gram211_run8 := by decide +kernel

private def box36653_14_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram211_run8.bind (run row36653Orientation.signs 2 0xa6206084))).map Grid.toRows)
private def box36653_14_gram211_run16 : Option (Grid 11) := box36653_14_gram211_run16Rows.map Grid.ofRows
private theorem box36653_14_gram211_run16_eq : (box36653_14_gram211_run8.bind (run row36653Orientation.signs 2 0xa6206084)) = box36653_14_gram211_run16 := by decide +kernel

private theorem box36653_14_gram211_run : box36653_14_gram210_left.bind (run row36653Orientation.signs 18 0xa6206084a254a054a083a3605410421042a64286408664a0a680a054a052a28582108150) = box36653_14_gram211_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa6206084a254a054a083a3605410421042a64286408664a0a680a054a052a28582108150 box36653_14_gram211_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa6206084a254a054a083a3605410421042a64286 box36653_14_gram211_run8_eq (box36653_14_gram211_run16_eq))

def box36653_14_gram211 : Tree 11 := .close 18 0xa6206084a254a054a083a3605410421042a64286408664a0a680a054a052a28582108150
private theorem box36653_14_gram211_checked : box36653_14_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram210_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram211_run (by decide +kernel)

private def box36653_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram210_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a680a054a052a2854085a0838210))).map Grid.toRows)
private def box36653_14_gram212_run0 : Option (Grid 11) := box36653_14_gram212_run0Rows.map Grid.ofRows
private theorem box36653_14_gram212_run0_eq : (box36653_14_gram210_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a680a054a052a2854085a0838210)) = box36653_14_gram212_run0 := by decide +kernel

private def box36653_14_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram212_run0.bind (run row36653Orientation.signs 4 0xa450541040a5a083))).map Grid.toRows)
private def box36653_14_gram212_run8 : Option (Grid 11) := box36653_14_gram212_run8Rows.map Grid.ofRows
private theorem box36653_14_gram212_run8_eq : (box36653_14_gram212_run0.bind (run row36653Orientation.signs 4 0xa450541040a5a083)) = box36653_14_gram212_run8 := by decide +kernel

private theorem box36653_14_gram212_run : box36653_14_gram210_right.bind (run row36653Orientation.signs 12 0xa450541040a5a083a360a680a054a052a2854085a0838210) = box36653_14_gram212_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa450541040a5a083a360a680a054a052a2854085a0838210 box36653_14_gram212_run0_eq (box36653_14_gram212_run8_eq)

def box36653_14_gram212 : Tree 11 := .close 12 0xa450541040a5a083a360a680a054a052a2854085a0838210
private theorem box36653_14_gram212_checked : box36653_14_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram210_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram212_run (by decide +kernel)

def box36653_14_gram210 : Tree 11 := .split 6 0xa68560524051815021506520 0 8 (77382656350752) box36653_14_gram211 box36653_14_gram212
private theorem box36653_14_gram210_checked : box36653_14_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram204_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram210_run box36653_14_gram210_left_eq box36653_14_gram210_right_eq box36653_14_gram211_checked box36653_14_gram212_checked

def box36653_14_gram204 : Tree 11 := .split 5 0xa685a154605265a854a8 0 5 (126695877778564) box36653_14_gram205 box36653_14_gram210
private theorem box36653_14_gram204_checked : box36653_14_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram203_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram204_run box36653_14_gram204_left_eq box36653_14_gram204_right_eq box36653_14_gram205_checked box36653_14_gram210_checked

private theorem box36653_14_gram213_run : box36653_14_gram203_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram203_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram203_right

private def box36653_14_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram203_right 0 0 0 5 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram213_left : Option (Grid 11) := box36653_14_gram213_leftRows.map Grid.ofRows
private theorem box36653_14_gram213_left_eq : splitChild? row36653Orientation.signs box36653_14_gram203_right 0 0 0 5 (126695877778564) false = box36653_14_gram213_left := by decide +kernel

private def box36653_14_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram203_right 0 0 0 5 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram213_right : Option (Grid 11) := box36653_14_gram213_rightRows.map Grid.ofRows
private theorem box36653_14_gram213_right_eq : splitChild? row36653Orientation.signs box36653_14_gram203_right 0 0 0 5 (126695877778564) true = box36653_14_gram213_right := by decide +kernel

private def box36653_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram213_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram214_run0 : Option (Grid 11) := box36653_14_gram214_run0Rows.map Grid.ofRows
private theorem box36653_14_gram214_run0_eq : (box36653_14_gram213_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram214_run0 := by decide +kernel

private theorem box36653_14_gram214_run : box36653_14_gram213_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram214_run0 :=
  box36653_14_gram214_run0_eq

private def box36653_14_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram214_run0 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram214_left : Option (Grid 11) := box36653_14_gram214_leftRows.map Grid.ofRows
private theorem box36653_14_gram214_left_eq : splitChild? row36653Orientation.signs box36653_14_gram214_run0 0 0 0 8 (77382656350752) false = box36653_14_gram214_left := by decide +kernel

private def box36653_14_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram214_run0 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram214_right : Option (Grid 11) := box36653_14_gram214_rightRows.map Grid.ofRows
private theorem box36653_14_gram214_right_eq : splitChild? row36653Orientation.signs box36653_14_gram214_run0 0 0 0 8 (77382656350752) true = box36653_14_gram214_right := by decide +kernel

private theorem box36653_14_gram215_run : box36653_14_gram214_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram214_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram214_left

private def box36653_14_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram214_left 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram215_left : Option (Grid 11) := box36653_14_gram215_leftRows.map Grid.ofRows
private theorem box36653_14_gram215_left_eq : splitChild? row36653Orientation.signs box36653_14_gram214_left 0 0 5 8 (-126695877778564) false = box36653_14_gram215_left := by decide +kernel

private def box36653_14_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram214_left 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram215_right : Option (Grid 11) := box36653_14_gram215_rightRows.map Grid.ofRows
private theorem box36653_14_gram215_right_eq : splitChild? row36653Orientation.signs box36653_14_gram214_left 0 0 5 8 (-126695877778564) true = box36653_14_gram215_right := by decide +kernel

private def box36653_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram215_left.bind (run row36653Orientation.signs 6 0x80a5a083a380a085a052a285))).map Grid.toRows)
private def box36653_14_gram216_run0 : Option (Grid 11) := box36653_14_gram216_run0Rows.map Grid.ofRows
private theorem box36653_14_gram216_run0_eq : (box36653_14_gram215_left.bind (run row36653Orientation.signs 6 0x80a5a083a380a085a052a285)) = box36653_14_gram216_run0 := by decide +kernel

private theorem box36653_14_gram216_run : box36653_14_gram215_left.bind (run row36653Orientation.signs 6 0x80a5a083a380a085a052a285) = box36653_14_gram216_run0 :=
  box36653_14_gram216_run0_eq

def box36653_14_gram216 : Tree 11 := .close 6 0x80a5a083a380a085a052a285
private theorem box36653_14_gram216_checked : box36653_14_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram215_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram216_run (by decide +kernel)

private def box36653_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram215_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_14_gram217_run0 : Option (Grid 11) := box36653_14_gram217_run0Rows.map Grid.ofRows
private theorem box36653_14_gram217_run0_eq : (box36653_14_gram215_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_14_gram217_run0 := by decide +kernel

private def box36653_14_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram217_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_14_gram217_run8 : Option (Grid 11) := box36653_14_gram217_run8Rows.map Grid.ofRows
private theorem box36653_14_gram217_run8_eq : (box36653_14_gram217_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_14_gram217_run8 := by decide +kernel

private theorem box36653_14_gram217_run : box36653_14_gram215_right.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_14_gram217_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_14_gram217_run0_eq (box36653_14_gram217_run8_eq)

def box36653_14_gram217 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_14_gram217_checked : box36653_14_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram215_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram217_run (by decide +kernel)

def box36653_14_gram215 : Tree 11 := .split 0 0x0 5 8 (-126695877778564) box36653_14_gram216 box36653_14_gram217
private theorem box36653_14_gram215_checked : box36653_14_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram214_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram215_run box36653_14_gram215_left_eq box36653_14_gram215_right_eq box36653_14_gram216_checked box36653_14_gram217_checked

private def box36653_14_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram214_right.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_14_gram218_run0 : Option (Grid 11) := box36653_14_gram218_run0Rows.map Grid.ofRows
private theorem box36653_14_gram218_run0_eq : (box36653_14_gram214_right.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_14_gram218_run0 := by decide +kernel

private theorem box36653_14_gram218_run : box36653_14_gram214_right.bind (run row36653Orientation.signs 2 0x82108150) = box36653_14_gram218_run0 :=
  box36653_14_gram218_run0_eq

private def box36653_14_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram218_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram218_left : Option (Grid 11) := box36653_14_gram218_leftRows.map Grid.ofRows
private theorem box36653_14_gram218_left_eq : splitChild? row36653Orientation.signs box36653_14_gram218_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram218_left := by decide +kernel

private def box36653_14_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram218_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram218_right : Option (Grid 11) := box36653_14_gram218_rightRows.map Grid.ofRows
private theorem box36653_14_gram218_right_eq : splitChild? row36653Orientation.signs box36653_14_gram218_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram218_right := by decide +kernel

private def box36653_14_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram218_left.bind (run row36653Orientation.signs 6 0xa285a085a0528210a2858150))).map Grid.toRows)
private def box36653_14_gram219_run0 : Option (Grid 11) := box36653_14_gram219_run0Rows.map Grid.ofRows
private theorem box36653_14_gram219_run0_eq : (box36653_14_gram218_left.bind (run row36653Orientation.signs 6 0xa285a085a0528210a2858150)) = box36653_14_gram219_run0 := by decide +kernel

private theorem box36653_14_gram219_run : box36653_14_gram218_left.bind (run row36653Orientation.signs 6 0xa285a085a0528210a2858150) = box36653_14_gram219_run0 :=
  box36653_14_gram219_run0_eq

private def box36653_14_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram219_run0 0 0 0 5 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram219_left : Option (Grid 11) := box36653_14_gram219_leftRows.map Grid.ofRows
private theorem box36653_14_gram219_left_eq : splitChild? row36653Orientation.signs box36653_14_gram219_run0 0 0 0 5 (114367572421611) false = box36653_14_gram219_left := by decide +kernel

private def box36653_14_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram219_run0 0 0 0 5 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram219_right : Option (Grid 11) := box36653_14_gram219_rightRows.map Grid.ofRows
private theorem box36653_14_gram219_right_eq : splitChild? row36653Orientation.signs box36653_14_gram219_run0 0 0 0 5 (114367572421611) true = box36653_14_gram219_right := by decide +kernel

private def box36653_14_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram219_left.bind (run row36653Orientation.signs 7 0x80a5a083a321a180318081502150))).map Grid.toRows)
private def box36653_14_gram220_run0 : Option (Grid 11) := box36653_14_gram220_run0Rows.map Grid.ofRows
private theorem box36653_14_gram220_run0_eq : (box36653_14_gram219_left.bind (run row36653Orientation.signs 7 0x80a5a083a321a180318081502150)) = box36653_14_gram220_run0 := by decide +kernel

private theorem box36653_14_gram220_run : box36653_14_gram219_left.bind (run row36653Orientation.signs 7 0x80a5a083a321a180318081502150) = box36653_14_gram220_run0 :=
  box36653_14_gram220_run0_eq

def box36653_14_gram220 : Tree 11 := .close 7 0x80a5a083a321a180318081502150
private theorem box36653_14_gram220_checked : box36653_14_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram219_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram220_run (by decide +kernel)

private def box36653_14_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram219_right.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a321a180318081502150))).map Grid.toRows)
private def box36653_14_gram221_run0 : Option (Grid 11) := box36653_14_gram221_run0Rows.map Grid.ofRows
private theorem box36653_14_gram221_run0_eq : (box36653_14_gram219_right.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a321a180318081502150)) = box36653_14_gram221_run0 := by decide +kernel

private def box36653_14_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram221_run0.bind (run row36653Orientation.signs 1 0x50a8))).map Grid.toRows)
private def box36653_14_gram221_run8 : Option (Grid 11) := box36653_14_gram221_run8Rows.map Grid.ofRows
private theorem box36653_14_gram221_run8_eq : (box36653_14_gram221_run0.bind (run row36653Orientation.signs 1 0x50a8)) = box36653_14_gram221_run8 := by decide +kernel

private theorem box36653_14_gram221_run : box36653_14_gram219_right.bind (run row36653Orientation.signs 9 0x50a880a5a085a083a321a180318081502150) = box36653_14_gram221_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x50a880a5a085a083a321a180318081502150 box36653_14_gram221_run0_eq (box36653_14_gram221_run8_eq)

def box36653_14_gram221 : Tree 11 := .close 9 0x50a880a5a085a083a321a180318081502150
private theorem box36653_14_gram221_checked : box36653_14_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram219_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram221_run (by decide +kernel)

def box36653_14_gram219 : Tree 11 := .split 6 0xa285a085a0528210a2858150 0 5 (114367572421611) box36653_14_gram220 box36653_14_gram221
private theorem box36653_14_gram219_checked : box36653_14_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram218_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram219_run box36653_14_gram219_left_eq box36653_14_gram219_right_eq box36653_14_gram220_checked box36653_14_gram221_checked

private def box36653_14_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram218_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_14_gram222_run0 : Option (Grid 11) := box36653_14_gram222_run0Rows.map Grid.ofRows
private theorem box36653_14_gram222_run0_eq : (box36653_14_gram218_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_14_gram222_run0 := by decide +kernel

private def box36653_14_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram222_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_14_gram222_run8 : Option (Grid 11) := box36653_14_gram222_run8Rows.map Grid.ofRows
private theorem box36653_14_gram222_run8_eq : (box36653_14_gram222_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_14_gram222_run8 := by decide +kernel

private theorem box36653_14_gram222_run : box36653_14_gram218_right.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_14_gram222_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_14_gram222_run0_eq (box36653_14_gram222_run8_eq)

def box36653_14_gram222 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_14_gram222_checked : box36653_14_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram218_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram222_run (by decide +kernel)

def box36653_14_gram218 : Tree 11 := .split 2 0x82108150 5 8 (-126695877778564) box36653_14_gram219 box36653_14_gram222
private theorem box36653_14_gram218_checked : box36653_14_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram214_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram218_run box36653_14_gram218_left_eq box36653_14_gram218_right_eq box36653_14_gram219_checked box36653_14_gram222_checked

def box36653_14_gram214 : Tree 11 := .split 1 0x2150 0 8 (77382656350752) box36653_14_gram215 box36653_14_gram218
private theorem box36653_14_gram214_checked : box36653_14_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram213_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram214_run box36653_14_gram214_left_eq box36653_14_gram214_right_eq box36653_14_gram215_checked box36653_14_gram218_checked

private def box36653_14_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram213_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_14_gram223_run0 : Option (Grid 11) := box36653_14_gram223_run0Rows.map Grid.ofRows
private theorem box36653_14_gram223_run0_eq : (box36653_14_gram213_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_14_gram223_run0 := by decide +kernel

private theorem box36653_14_gram223_run : box36653_14_gram213_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_14_gram223_run0 :=
  box36653_14_gram223_run0_eq

private def box36653_14_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram223_run0 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram223_left : Option (Grid 11) := box36653_14_gram223_leftRows.map Grid.ofRows
private theorem box36653_14_gram223_left_eq : splitChild? row36653Orientation.signs box36653_14_gram223_run0 0 0 0 8 (77382656350752) false = box36653_14_gram223_left := by decide +kernel

private def box36653_14_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram223_run0 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram223_right : Option (Grid 11) := box36653_14_gram223_rightRows.map Grid.ofRows
private theorem box36653_14_gram223_right_eq : splitChild? row36653Orientation.signs box36653_14_gram223_run0 0 0 0 8 (77382656350752) true = box36653_14_gram223_right := by decide +kernel

private theorem box36653_14_gram224_run : box36653_14_gram223_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram223_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram223_left

private def box36653_14_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram223_left 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram224_left : Option (Grid 11) := box36653_14_gram224_leftRows.map Grid.ofRows
private theorem box36653_14_gram224_left_eq : splitChild? row36653Orientation.signs box36653_14_gram223_left 0 0 5 8 (-126695877778564) false = box36653_14_gram224_left := by decide +kernel

private def box36653_14_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram223_left 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram224_right : Option (Grid 11) := box36653_14_gram224_rightRows.map Grid.ofRows
private theorem box36653_14_gram224_right_eq : splitChild? row36653Orientation.signs box36653_14_gram223_left 0 0 5 8 (-126695877778564) true = box36653_14_gram224_right := by decide +kernel

private def box36653_14_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram224_left.bind (run row36653Orientation.signs 3 0x605265a8a285))).map Grid.toRows)
private def box36653_14_gram225_run0 : Option (Grid 11) := box36653_14_gram225_run0Rows.map Grid.ofRows
private theorem box36653_14_gram225_run0_eq : (box36653_14_gram224_left.bind (run row36653Orientation.signs 3 0x605265a8a285)) = box36653_14_gram225_run0 := by decide +kernel

private theorem box36653_14_gram225_run : box36653_14_gram224_left.bind (run row36653Orientation.signs 3 0x605265a8a285) = box36653_14_gram225_run0 :=
  box36653_14_gram225_run0_eq

private def box36653_14_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram225_run0 0 0 0 5 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram225_left : Option (Grid 11) := box36653_14_gram225_leftRows.map Grid.ofRows
private theorem box36653_14_gram225_left_eq : splitChild? row36653Orientation.signs box36653_14_gram225_run0 0 0 0 5 (139024183135517) false = box36653_14_gram225_left := by decide +kernel

private def box36653_14_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram225_run0 0 0 0 5 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram225_right : Option (Grid 11) := box36653_14_gram225_rightRows.map Grid.ofRows
private theorem box36653_14_gram225_right_eq : splitChild? row36653Orientation.signs box36653_14_gram225_run0 0 0 0 5 (139024183135517) true = box36653_14_gram225_right := by decide +kernel

private def box36653_14_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram225_left.bind (run row36653Orientation.signs 8 0x853053a8a386a68053805310a685a0856582a052318082508150))).map Grid.toRows)
private def box36653_14_gram226_run0 : Option (Grid 11) := box36653_14_gram226_run0Rows.map Grid.ofRows
private theorem box36653_14_gram226_run0_eq : (box36653_14_gram225_left.bind (run row36653Orientation.signs 8 0x853053a8a386a68053805310a685a0856582a052318082508150)) = box36653_14_gram226_run0 := by decide +kernel

private def box36653_14_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram226_run0.bind (run row36653Orientation.signs 5 0x853053a8a386a6805380))).map Grid.toRows)
private def box36653_14_gram226_run8 : Option (Grid 11) := box36653_14_gram226_run8Rows.map Grid.ofRows
private theorem box36653_14_gram226_run8_eq : (box36653_14_gram226_run0.bind (run row36653Orientation.signs 5 0x853053a8a386a6805380)) = box36653_14_gram226_run8 := by decide +kernel

private theorem box36653_14_gram226_run : box36653_14_gram225_left.bind (run row36653Orientation.signs 13 0x853053a8a386a68053805310a685a0856582a052318082508150) = box36653_14_gram226_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x853053a8a386a68053805310a685a0856582a052318082508150 box36653_14_gram226_run0_eq (box36653_14_gram226_run8_eq)

def box36653_14_gram226 : Tree 11 := .close 13 0x853053a8a386a68053805310a685a0856582a052318082508150
private theorem box36653_14_gram226_checked : box36653_14_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram225_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram226_run (by decide +kernel)

private def box36653_14_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram225_right.bind (run row36653Orientation.signs 8 0x6184a0526120a685a28553108210605240513180815021506520))).map Grid.toRows)
private def box36653_14_gram227_run0 : Option (Grid 11) := box36653_14_gram227_run0Rows.map Grid.ofRows
private theorem box36653_14_gram227_run0_eq : (box36653_14_gram225_right.bind (run row36653Orientation.signs 8 0x6184a0526120a685a28553108210605240513180815021506520)) = box36653_14_gram227_run0 := by decide +kernel

private def box36653_14_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram227_run0.bind (run row36653Orientation.signs 5 0x6184a0526120a685a285))).map Grid.toRows)
private def box36653_14_gram227_run8 : Option (Grid 11) := box36653_14_gram227_run8Rows.map Grid.ofRows
private theorem box36653_14_gram227_run8_eq : (box36653_14_gram227_run0.bind (run row36653Orientation.signs 5 0x6184a0526120a685a285)) = box36653_14_gram227_run8 := by decide +kernel

private theorem box36653_14_gram227_run : box36653_14_gram225_right.bind (run row36653Orientation.signs 13 0x6184a0526120a685a28553108210605240513180815021506520) = box36653_14_gram227_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6184a0526120a685a28553108210605240513180815021506520 box36653_14_gram227_run0_eq (box36653_14_gram227_run8_eq)

private def box36653_14_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram227_run8 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram227_left : Option (Grid 11) := box36653_14_gram227_leftRows.map Grid.ofRows
private theorem box36653_14_gram227_left_eq : splitChild? row36653Orientation.signs box36653_14_gram227_run8 0 0 0 8 (65054350993799) false = box36653_14_gram227_left := by decide +kernel

private def box36653_14_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram227_run8 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram227_right : Option (Grid 11) := box36653_14_gram227_rightRows.map Grid.ofRows
private theorem box36653_14_gram227_right_eq : splitChild? row36653Orientation.signs box36653_14_gram227_run8 0 0 0 8 (65054350993799) true = box36653_14_gram227_right := by decide +kernel

private def box36653_14_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram227_left.bind (run row36653Orientation.signs 8 0x806160216180816021866184643164a043806180318082508150))).map Grid.toRows)
private def box36653_14_gram228_run0 : Option (Grid 11) := box36653_14_gram228_run0Rows.map Grid.ofRows
private theorem box36653_14_gram228_run0_eq : (box36653_14_gram227_left.bind (run row36653Orientation.signs 8 0x806160216180816021866184643164a043806180318082508150)) = box36653_14_gram228_run0 := by decide +kernel

private def box36653_14_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram228_run0.bind (run row36653Orientation.signs 5 0x80616021618081602186))).map Grid.toRows)
private def box36653_14_gram228_run8 : Option (Grid 11) := box36653_14_gram228_run8Rows.map Grid.ofRows
private theorem box36653_14_gram228_run8_eq : (box36653_14_gram228_run0.bind (run row36653Orientation.signs 5 0x80616021618081602186)) = box36653_14_gram228_run8 := by decide +kernel

private theorem box36653_14_gram228_run : box36653_14_gram227_left.bind (run row36653Orientation.signs 13 0x806160216180816021866184643164a043806180318082508150) = box36653_14_gram228_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x806160216180816021866184643164a043806180318082508150 box36653_14_gram228_run0_eq (box36653_14_gram228_run8_eq)

def box36653_14_gram228 : Tree 11 := .close 13 0x806160216180816021866184643164a043806180318082508150
private theorem box36653_14_gram228_checked : box36653_14_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram227_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram228_run (by decide +kernel)

private def box36653_14_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram227_right.bind (run row36653Orientation.signs 8 0xa08580a3a083a380a360a350a685a085a054a0836582548053808250))).map Grid.toRows)
private def box36653_14_gram229_run0 : Option (Grid 11) := box36653_14_gram229_run0Rows.map Grid.ofRows
private theorem box36653_14_gram229_run0_eq : (box36653_14_gram227_right.bind (run row36653Orientation.signs 8 0xa08580a3a083a380a360a350a685a085a054a0836582548053808250)) = box36653_14_gram229_run0 := by decide +kernel

private def box36653_14_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram229_run0.bind (run row36653Orientation.signs 6 0xa08580a3a083a380a360a350))).map Grid.toRows)
private def box36653_14_gram229_run8 : Option (Grid 11) := box36653_14_gram229_run8Rows.map Grid.ofRows
private theorem box36653_14_gram229_run8_eq : (box36653_14_gram229_run0.bind (run row36653Orientation.signs 6 0xa08580a3a083a380a360a350)) = box36653_14_gram229_run8 := by decide +kernel

private theorem box36653_14_gram229_run : box36653_14_gram227_right.bind (run row36653Orientation.signs 14 0xa08580a3a083a380a360a350a685a085a054a0836582548053808250) = box36653_14_gram229_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa08580a3a083a380a360a350a685a085a054a0836582548053808250 box36653_14_gram229_run0_eq (box36653_14_gram229_run8_eq)

def box36653_14_gram229 : Tree 11 := .close 14 0xa08580a3a083a380a360a350a685a085a054a0836582548053808250
private theorem box36653_14_gram229_checked : box36653_14_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram227_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram229_run (by decide +kernel)

def box36653_14_gram227 : Tree 11 := .split 13 0x6184a0526120a685a28553108210605240513180815021506520 0 8 (65054350993799) box36653_14_gram228 box36653_14_gram229
private theorem box36653_14_gram227_checked : box36653_14_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram225_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram227_run box36653_14_gram227_left_eq box36653_14_gram227_right_eq box36653_14_gram228_checked box36653_14_gram229_checked

def box36653_14_gram225 : Tree 11 := .split 3 0x605265a8a285 0 5 (139024183135517) box36653_14_gram226 box36653_14_gram227
private theorem box36653_14_gram225_checked : box36653_14_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram224_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram225_run box36653_14_gram225_left_eq box36653_14_gram225_right_eq box36653_14_gram226_checked box36653_14_gram227_checked

private def box36653_14_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram224_right.bind (run row36653Orientation.signs 8 0xa085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_14_gram230_run0 : Option (Grid 11) := box36653_14_gram230_run0Rows.map Grid.ofRows
private theorem box36653_14_gram230_run0_eq : (box36653_14_gram224_right.bind (run row36653Orientation.signs 8 0xa085a05253805310a285318082508150)) = box36653_14_gram230_run0 := by decide +kernel

private theorem box36653_14_gram230_run : box36653_14_gram224_right.bind (run row36653Orientation.signs 8 0xa085a05253805310a285318082508150) = box36653_14_gram230_run0 :=
  box36653_14_gram230_run0_eq

private def box36653_14_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram230_run0 0 0 0 5 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram230_left : Option (Grid 11) := box36653_14_gram230_leftRows.map Grid.ofRows
private theorem box36653_14_gram230_left_eq : splitChild? row36653Orientation.signs box36653_14_gram230_run0 0 0 0 5 (139024183135517) false = box36653_14_gram230_left := by decide +kernel

private def box36653_14_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram230_run0 0 0 0 5 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram230_right : Option (Grid 11) := box36653_14_gram230_rightRows.map Grid.ofRows
private theorem box36653_14_gram230_right_eq : splitChild? row36653Orientation.signs box36653_14_gram230_run0 0 0 0 5 (139024183135517) true = box36653_14_gram230_right := by decide +kernel

private def box36653_14_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram230_left.bind (run row36653Orientation.signs 4 0x80a5a083a350a085))).map Grid.toRows)
private def box36653_14_gram231_run0 : Option (Grid 11) := box36653_14_gram231_run0Rows.map Grid.ofRows
private theorem box36653_14_gram231_run0_eq : (box36653_14_gram230_left.bind (run row36653Orientation.signs 4 0x80a5a083a350a085)) = box36653_14_gram231_run0 := by decide +kernel

private theorem box36653_14_gram231_run : box36653_14_gram230_left.bind (run row36653Orientation.signs 4 0x80a5a083a350a085) = box36653_14_gram231_run0 :=
  box36653_14_gram231_run0_eq

def box36653_14_gram231 : Tree 11 := .close 4 0x80a5a083a350a085
private theorem box36653_14_gram231_checked : box36653_14_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram230_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram231_run (by decide +kernel)

private def box36653_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram230_right.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_14_gram232_run0 : Option (Grid 11) := box36653_14_gram232_run0Rows.map Grid.ofRows
private theorem box36653_14_gram232_run0_eq : (box36653_14_gram230_right.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_14_gram232_run0 := by decide +kernel

private theorem box36653_14_gram232_run : box36653_14_gram230_right.bind (run row36653Orientation.signs 3 0x80a5a083a350) = box36653_14_gram232_run0 :=
  box36653_14_gram232_run0_eq

def box36653_14_gram232 : Tree 11 := .close 3 0x80a5a083a350
private theorem box36653_14_gram232_checked : box36653_14_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram230_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram232_run (by decide +kernel)

def box36653_14_gram230 : Tree 11 := .split 8 0xa085a05253805310a285318082508150 0 5 (139024183135517) box36653_14_gram231 box36653_14_gram232
private theorem box36653_14_gram230_checked : box36653_14_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram224_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram230_run box36653_14_gram230_left_eq box36653_14_gram230_right_eq box36653_14_gram231_checked box36653_14_gram232_checked

def box36653_14_gram224 : Tree 11 := .split 0 0x0 5 8 (-126695877778564) box36653_14_gram225 box36653_14_gram230
private theorem box36653_14_gram224_checked : box36653_14_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram223_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram224_run box36653_14_gram224_left_eq box36653_14_gram224_right_eq box36653_14_gram225_checked box36653_14_gram230_checked

private def box36653_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram223_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_14_gram233_run0 : Option (Grid 11) := box36653_14_gram233_run0Rows.map Grid.ofRows
private theorem box36653_14_gram233_run0_eq : (box36653_14_gram223_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_14_gram233_run0 := by decide +kernel

private theorem box36653_14_gram233_run : box36653_14_gram223_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_14_gram233_run0 :=
  box36653_14_gram233_run0_eq

private def box36653_14_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram233_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram233_left : Option (Grid 11) := box36653_14_gram233_leftRows.map Grid.ofRows
private theorem box36653_14_gram233_left_eq : splitChild? row36653Orientation.signs box36653_14_gram233_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram233_left := by decide +kernel

private def box36653_14_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram233_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram233_right : Option (Grid 11) := box36653_14_gram233_rightRows.map Grid.ofRows
private theorem box36653_14_gram233_right_eq : splitChild? row36653Orientation.signs box36653_14_gram233_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram233_right := by decide +kernel

private def box36653_14_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram233_left.bind (run row36653Orientation.signs 5 0xa052605265a8a2858250))).map Grid.toRows)
private def box36653_14_gram234_run0 : Option (Grid 11) := box36653_14_gram234_run0Rows.map Grid.ofRows
private theorem box36653_14_gram234_run0_eq : (box36653_14_gram233_left.bind (run row36653Orientation.signs 5 0xa052605265a8a2858250)) = box36653_14_gram234_run0 := by decide +kernel

private theorem box36653_14_gram234_run : box36653_14_gram233_left.bind (run row36653Orientation.signs 5 0xa052605265a8a2858250) = box36653_14_gram234_run0 :=
  box36653_14_gram234_run0_eq

private def box36653_14_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram234_run0 0 0 0 5 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram234_left : Option (Grid 11) := box36653_14_gram234_leftRows.map Grid.ofRows
private theorem box36653_14_gram234_left_eq : splitChild? row36653Orientation.signs box36653_14_gram234_run0 0 0 0 5 (139024183135517) false = box36653_14_gram234_left := by decide +kernel

private def box36653_14_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram234_run0 0 0 0 5 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram234_right : Option (Grid 11) := box36653_14_gram234_rightRows.map Grid.ofRows
private theorem box36653_14_gram234_right_eq : splitChild? row36653Orientation.signs box36653_14_gram234_run0 0 0 0 5 (139024183135517) true = box36653_14_gram234_right := by decide +kernel

private def box36653_14_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram234_left.bind (run row36653Orientation.signs 8 0xa285a05282103210a285a15454803180825081502150))).map Grid.toRows)
private def box36653_14_gram235_run0 : Option (Grid 11) := box36653_14_gram235_run0Rows.map Grid.ofRows
private theorem box36653_14_gram235_run0_eq : (box36653_14_gram234_left.bind (run row36653Orientation.signs 8 0xa285a05282103210a285a15454803180825081502150)) = box36653_14_gram235_run0 := by decide +kernel

private def box36653_14_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram235_run0.bind (run row36653Orientation.signs 3 0xa285a0528210))).map Grid.toRows)
private def box36653_14_gram235_run8 : Option (Grid 11) := box36653_14_gram235_run8Rows.map Grid.ofRows
private theorem box36653_14_gram235_run8_eq : (box36653_14_gram235_run0.bind (run row36653Orientation.signs 3 0xa285a0528210)) = box36653_14_gram235_run8 := by decide +kernel

private theorem box36653_14_gram235_run : box36653_14_gram234_left.bind (run row36653Orientation.signs 11 0xa285a05282103210a285a15454803180825081502150) = box36653_14_gram235_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa285a05282103210a285a15454803180825081502150 box36653_14_gram235_run0_eq (box36653_14_gram235_run8_eq)

private def box36653_14_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram235_run8 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram235_left : Option (Grid 11) := box36653_14_gram235_leftRows.map Grid.ofRows
private theorem box36653_14_gram235_left_eq : splitChild? row36653Orientation.signs box36653_14_gram235_run8 0 0 0 8 (89710961707705) false = box36653_14_gram235_left := by decide +kernel

private def box36653_14_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram235_run8 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram235_right : Option (Grid 11) := box36653_14_gram235_rightRows.map Grid.ofRows
private theorem box36653_14_gram235_right_eq : splitChild? row36653Orientation.signs box36653_14_gram235_run8 0 0 0 8 (89710961707705) true = box36653_14_gram235_right := by decide +kernel

private def box36653_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram235_left.bind (run row36653Orientation.signs 8 0xa853a3805380a360531053a8a685a085a0836582a3213280318082508150))).map Grid.toRows)
private def box36653_14_gram236_run0 : Option (Grid 11) := box36653_14_gram236_run0Rows.map Grid.ofRows
private theorem box36653_14_gram236_run0_eq : (box36653_14_gram235_left.bind (run row36653Orientation.signs 8 0xa853a3805380a360531053a8a685a085a0836582a3213280318082508150)) = box36653_14_gram236_run0 := by decide +kernel

private def box36653_14_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram236_run0.bind (run row36653Orientation.signs 7 0xa853a3805380a360531053a8a685))).map Grid.toRows)
private def box36653_14_gram236_run8 : Option (Grid 11) := box36653_14_gram236_run8Rows.map Grid.ofRows
private theorem box36653_14_gram236_run8_eq : (box36653_14_gram236_run0.bind (run row36653Orientation.signs 7 0xa853a3805380a360531053a8a685)) = box36653_14_gram236_run8 := by decide +kernel

private theorem box36653_14_gram236_run : box36653_14_gram235_left.bind (run row36653Orientation.signs 15 0xa853a3805380a360531053a8a685a085a0836582a3213280318082508150) = box36653_14_gram236_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa853a3805380a360531053a8a685a085a0836582a3213280318082508150 box36653_14_gram236_run0_eq (box36653_14_gram236_run8_eq)

def box36653_14_gram236 : Tree 11 := .close 15 0xa853a3805380a360531053a8a685a085a0836582a3213280318082508150
private theorem box36653_14_gram236_checked : box36653_14_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram235_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram236_run (by decide +kernel)

private def box36653_14_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram235_right.bind (run row36653Orientation.signs 8 0xa853a3805380a360a340531053a8a685a085a054a083a3215480438031808150))).map Grid.toRows)
private def box36653_14_gram237_run0 : Option (Grid 11) := box36653_14_gram237_run0Rows.map Grid.ofRows
private theorem box36653_14_gram237_run0_eq : (box36653_14_gram235_right.bind (run row36653Orientation.signs 8 0xa853a3805380a360a340531053a8a685a085a054a083a3215480438031808150)) = box36653_14_gram237_run0 := by decide +kernel

private def box36653_14_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram237_run0.bind (run row36653Orientation.signs 8 0xa853a3805380a360a340531053a8a685))).map Grid.toRows)
private def box36653_14_gram237_run8 : Option (Grid 11) := box36653_14_gram237_run8Rows.map Grid.ofRows
private theorem box36653_14_gram237_run8_eq : (box36653_14_gram237_run0.bind (run row36653Orientation.signs 8 0xa853a3805380a360a340531053a8a685)) = box36653_14_gram237_run8 := by decide +kernel

private theorem box36653_14_gram237_run : box36653_14_gram235_right.bind (run row36653Orientation.signs 16 0xa853a3805380a360a340531053a8a685a085a054a083a3215480438031808150) = box36653_14_gram237_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa853a3805380a360a340531053a8a685a085a054a083a3215480438031808150 box36653_14_gram237_run0_eq (box36653_14_gram237_run8_eq)

def box36653_14_gram237 : Tree 11 := .close 16 0xa853a3805380a360a340531053a8a685a085a054a083a3215480438031808150
private theorem box36653_14_gram237_checked : box36653_14_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram235_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram237_run (by decide +kernel)

def box36653_14_gram235 : Tree 11 := .split 11 0xa285a05282103210a285a15454803180825081502150 0 8 (89710961707705) box36653_14_gram236 box36653_14_gram237
private theorem box36653_14_gram235_checked : box36653_14_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram234_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram235_run box36653_14_gram235_left_eq box36653_14_gram235_right_eq box36653_14_gram236_checked box36653_14_gram237_checked

private def box36653_14_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram234_right.bind (run row36653Orientation.signs 8 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431a32164a061203120a685a285a154a0546052548043803260652082104210321040856184605240513180825081502150))).map Grid.toRows)
private def box36653_14_gram238_run0 : Option (Grid 11) := box36653_14_gram238_run0Rows.map Grid.ofRows
private theorem box36653_14_gram238_run0_eq : (box36653_14_gram234_right.bind (run row36653Orientation.signs 8 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431a32164a061203120a685a285a154a0546052548043803260652082104210321040856184605240513180825081502150)) = box36653_14_gram238_run0 := by decide +kernel

private def box36653_14_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram238_run0.bind (run row36653Orientation.signs 8 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431a32164a061203120a685a285a154a05460525480438032606520821042103210))).map Grid.toRows)
private def box36653_14_gram238_run8 : Option (Grid 11) := box36653_14_gram238_run8Rows.map Grid.ofRows
private theorem box36653_14_gram238_run8_eq : (box36653_14_gram238_run0.bind (run row36653Orientation.signs 8 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431a32164a061203120a685a285a154a05460525480438032606520821042103210)) = box36653_14_gram238_run8 := by decide +kernel

private def box36653_14_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram238_run8.bind (run row36653Orientation.signs 8 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431a32164a061203120a685a285a154a054))).map Grid.toRows)
private def box36653_14_gram238_run16 : Option (Grid 11) := box36653_14_gram238_run16Rows.map Grid.ofRows
private theorem box36653_14_gram238_run16_eq : (box36653_14_gram238_run8.bind (run row36653Orientation.signs 8 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431a32164a061203120a685a285a154a054)) = box36653_14_gram238_run16 := by decide +kernel

private def box36653_14_gram238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram238_run16.bind (run row36653Orientation.signs 8 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431))).map Grid.toRows)
private def box36653_14_gram238_run24 : Option (Grid 11) := box36653_14_gram238_run24Rows.map Grid.ofRows
private theorem box36653_14_gram238_run24_eq : (box36653_14_gram238_run16.bind (run row36653Orientation.signs 8 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431)) = box36653_14_gram238_run24 := by decide +kernel

private def box36653_14_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram238_run24.bind (run row36653Orientation.signs 8 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286))).map Grid.toRows)
private def box36653_14_gram238_run32 : Option (Grid 11) := box36653_14_gram238_run32Rows.map Grid.ofRows
private theorem box36653_14_gram238_run32_eq : (box36653_14_gram238_run24.bind (run row36653Orientation.signs 8 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286)) = box36653_14_gram238_run32 := by decide +kernel

private def box36653_14_gram238_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram238_run32.bind (run row36653Orientation.signs 8 0x40a5a084a054a083a34254214021a450541042104286a083))).map Grid.toRows)
private def box36653_14_gram238_run40 : Option (Grid 11) := box36653_14_gram238_run40Rows.map Grid.ofRows
private theorem box36653_14_gram238_run40_eq : (box36653_14_gram238_run32.bind (run row36653Orientation.signs 8 0x40a5a084a054a083a34254214021a450541042104286a083)) = box36653_14_gram238_run40 := by decide +kernel

private def box36653_14_gram238_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram238_run40.bind (run row36653Orientation.signs 4 0x40a5a084a054a083))).map Grid.toRows)
private def box36653_14_gram238_run48 : Option (Grid 11) := box36653_14_gram238_run48Rows.map Grid.ofRows
private theorem box36653_14_gram238_run48_eq : (box36653_14_gram238_run40.bind (run row36653Orientation.signs 4 0x40a5a084a054a083)) = box36653_14_gram238_run48 := by decide +kernel

private theorem box36653_14_gram238_run : box36653_14_gram234_right.bind (run row36653Orientation.signs 52 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431a32164a061203120a685a285a154a0546052548043803260652082104210321040856184605240513180825081502150) = box36653_14_gram238_run48 :=
  run_from_eq row36653Orientation.signs 8 44 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431a32164a061203120a685a285a154a0546052548043803260652082104210321040856184605240513180825081502150 box36653_14_gram238_run0_eq (run_from_eq row36653Orientation.signs 8 36 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431a32164a061203120a685a285a154a05460525480438032606520821042103210 box36653_14_gram238_run8_eq (run_from_eq row36653Orientation.signs 8 28 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431a32164a061203120a685a285a154a054 box36653_14_gram238_run16_eq (run_from_eq row36653Orientation.signs 8 20 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431 box36653_14_gram238_run24_eq (run_from_eq row36653Orientation.signs 8 12 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286 box36653_14_gram238_run32_eq (run_from_eq row36653Orientation.signs 8 4 0x40a5a084a054a083a34254214021a450541042104286a083 box36653_14_gram238_run40_eq (box36653_14_gram238_run48_eq))))))

def box36653_14_gram238 : Tree 11 := .close 52 0x40a5a084a054a083a34254214021a450541042104286a08340a2a342a05164a042a04380a1204286a08340a2a34264a042a04286a0836431a32164a061203120a685a285a154a0546052548043803260652082104210321040856184605240513180825081502150
private theorem box36653_14_gram238_checked : box36653_14_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram234_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram238_run (by decide +kernel)

def box36653_14_gram234 : Tree 11 := .split 5 0xa052605265a8a2858250 0 5 (139024183135517) box36653_14_gram235 box36653_14_gram238
private theorem box36653_14_gram234_checked : box36653_14_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram233_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram234_run box36653_14_gram234_left_eq box36653_14_gram234_right_eq box36653_14_gram235_checked box36653_14_gram238_checked

private theorem box36653_14_gram239_run : box36653_14_gram233_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram233_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram233_right

private def box36653_14_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram233_right 0 0 0 5 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram239_left : Option (Grid 11) := box36653_14_gram239_leftRows.map Grid.ofRows
private theorem box36653_14_gram239_left_eq : splitChild? row36653Orientation.signs box36653_14_gram233_right 0 0 0 5 (139024183135517) false = box36653_14_gram239_left := by decide +kernel

private def box36653_14_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram233_right 0 0 0 5 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram239_right : Option (Grid 11) := box36653_14_gram239_rightRows.map Grid.ofRows
private theorem box36653_14_gram239_right_eq : splitChild? row36653Orientation.signs box36653_14_gram233_right 0 0 0 5 (139024183135517) true = box36653_14_gram239_right := by decide +kernel

private def box36653_14_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram239_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_14_gram240_run0 : Option (Grid 11) := box36653_14_gram240_run0Rows.map Grid.ofRows
private theorem box36653_14_gram240_run0_eq : (box36653_14_gram239_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_14_gram240_run0 := by decide +kernel

private def box36653_14_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram240_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_14_gram240_run8 : Option (Grid 11) := box36653_14_gram240_run8Rows.map Grid.ofRows
private theorem box36653_14_gram240_run8_eq : (box36653_14_gram240_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_14_gram240_run8 := by decide +kernel

private theorem box36653_14_gram240_run : box36653_14_gram239_left.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_14_gram240_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_14_gram240_run0_eq (box36653_14_gram240_run8_eq)

def box36653_14_gram240 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_14_gram240_checked : box36653_14_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram239_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram240_run (by decide +kernel)

private def box36653_14_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram239_right.bind (run row36653Orientation.signs 8 0x6120a052a285618442514051825081502150))).map Grid.toRows)
private def box36653_14_gram241_run0 : Option (Grid 11) := box36653_14_gram241_run0Rows.map Grid.ofRows
private theorem box36653_14_gram241_run0_eq : (box36653_14_gram239_right.bind (run row36653Orientation.signs 8 0x6120a052a285618442514051825081502150)) = box36653_14_gram241_run0 := by decide +kernel

private def box36653_14_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram241_run0.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_14_gram241_run8 : Option (Grid 11) := box36653_14_gram241_run8Rows.map Grid.ofRows
private theorem box36653_14_gram241_run8_eq : (box36653_14_gram241_run0.bind (run row36653Orientation.signs 1 0x6120)) = box36653_14_gram241_run8 := by decide +kernel

private theorem box36653_14_gram241_run : box36653_14_gram239_right.bind (run row36653Orientation.signs 9 0x6120a052a285618442514051825081502150) = box36653_14_gram241_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x6120a052a285618442514051825081502150 box36653_14_gram241_run0_eq (box36653_14_gram241_run8_eq)

private def box36653_14_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram241_run8 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram241_left : Option (Grid 11) := box36653_14_gram241_leftRows.map Grid.ofRows
private theorem box36653_14_gram241_left_eq : splitChild? row36653Orientation.signs box36653_14_gram241_run8 0 0 0 8 (89710961707705) false = box36653_14_gram241_left := by decide +kernel

private def box36653_14_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram241_run8 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram241_right : Option (Grid 11) := box36653_14_gram241_rightRows.map Grid.ofRows
private theorem box36653_14_gram241_right_eq : splitChild? row36653Orientation.signs box36653_14_gram241_run8 0 0 0 8 (89710961707705) true = box36653_14_gram241_right := by decide +kernel

private def box36653_14_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram241_left.bind (run row36653Orientation.signs 7 0xa083a340a085a083408143808150))).map Grid.toRows)
private def box36653_14_gram242_run0 : Option (Grid 11) := box36653_14_gram242_run0Rows.map Grid.ofRows
private theorem box36653_14_gram242_run0_eq : (box36653_14_gram241_left.bind (run row36653Orientation.signs 7 0xa083a340a085a083408143808150)) = box36653_14_gram242_run0 := by decide +kernel

private theorem box36653_14_gram242_run : box36653_14_gram241_left.bind (run row36653Orientation.signs 7 0xa083a340a085a083408143808150) = box36653_14_gram242_run0 :=
  box36653_14_gram242_run0_eq

def box36653_14_gram242 : Tree 11 := .close 7 0xa083a340a085a083408143808150
private theorem box36653_14_gram242_checked : box36653_14_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram241_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram242_run (by decide +kernel)

private def box36653_14_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram241_right.bind (run row36653Orientation.signs 8 0xa085a083a052a342423132104286a28564314380318082508150))).map Grid.toRows)
private def box36653_14_gram243_run0 : Option (Grid 11) := box36653_14_gram243_run0Rows.map Grid.ofRows
private theorem box36653_14_gram243_run0_eq : (box36653_14_gram241_right.bind (run row36653Orientation.signs 8 0xa085a083a052a342423132104286a28564314380318082508150)) = box36653_14_gram243_run0 := by decide +kernel

private def box36653_14_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram243_run0.bind (run row36653Orientation.signs 5 0xa085a083a052a3424231))).map Grid.toRows)
private def box36653_14_gram243_run8 : Option (Grid 11) := box36653_14_gram243_run8Rows.map Grid.ofRows
private theorem box36653_14_gram243_run8_eq : (box36653_14_gram243_run0.bind (run row36653Orientation.signs 5 0xa085a083a052a3424231)) = box36653_14_gram243_run8 := by decide +kernel

private theorem box36653_14_gram243_run : box36653_14_gram241_right.bind (run row36653Orientation.signs 13 0xa085a083a052a342423132104286a28564314380318082508150) = box36653_14_gram243_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa085a083a052a342423132104286a28564314380318082508150 box36653_14_gram243_run0_eq (box36653_14_gram243_run8_eq)

def box36653_14_gram243 : Tree 11 := .close 13 0xa085a083a052a342423132104286a28564314380318082508150
private theorem box36653_14_gram243_checked : box36653_14_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram241_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram243_run (by decide +kernel)

def box36653_14_gram241 : Tree 11 := .split 9 0x6120a052a285618442514051825081502150 0 8 (89710961707705) box36653_14_gram242 box36653_14_gram243
private theorem box36653_14_gram241_checked : box36653_14_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram239_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram241_run box36653_14_gram241_left_eq box36653_14_gram241_right_eq box36653_14_gram242_checked box36653_14_gram243_checked

def box36653_14_gram239 : Tree 11 := .split 0 0x0 0 5 (139024183135517) box36653_14_gram240 box36653_14_gram241
private theorem box36653_14_gram239_checked : box36653_14_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram233_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram239_run box36653_14_gram239_left_eq box36653_14_gram239_right_eq box36653_14_gram240_checked box36653_14_gram241_checked

def box36653_14_gram233 : Tree 11 := .split 1 0xa083 5 8 (-126695877778564) box36653_14_gram234 box36653_14_gram239
private theorem box36653_14_gram233_checked : box36653_14_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram223_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram233_run box36653_14_gram233_left_eq box36653_14_gram233_right_eq box36653_14_gram234_checked box36653_14_gram239_checked

def box36653_14_gram223 : Tree 11 := .split 1 0x4051 0 8 (77382656350752) box36653_14_gram224 box36653_14_gram233
private theorem box36653_14_gram223_checked : box36653_14_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram213_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram223_run box36653_14_gram223_left_eq box36653_14_gram223_right_eq box36653_14_gram224_checked box36653_14_gram233_checked

def box36653_14_gram213 : Tree 11 := .split 0 0x0 0 5 (126695877778564) box36653_14_gram214 box36653_14_gram223
private theorem box36653_14_gram213_checked : box36653_14_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram203_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram213_run box36653_14_gram213_left_eq box36653_14_gram213_right_eq box36653_14_gram214_checked box36653_14_gram223_checked

def box36653_14_gram203 : Tree 11 := .split 1 0xa083 5 8 (-151352488492470) box36653_14_gram204 box36653_14_gram213
private theorem box36653_14_gram203_checked : box36653_14_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram183_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram203_run box36653_14_gram203_left_eq box36653_14_gram203_right_eq box36653_14_gram204_checked box36653_14_gram213_checked

def box36653_14_gram183 : Tree 11 := .split 1 0x2150 0 8 (52726045636846) box36653_14_gram184 box36653_14_gram203
theorem box36653_14_gram183_checked : box36653_14_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram182_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram183_run box36653_14_gram183_left_eq box36653_14_gram183_right_eq box36653_14_gram184_checked box36653_14_gram203_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
