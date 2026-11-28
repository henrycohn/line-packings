module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram162_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram163_run0 : Option (Grid 11) := box36653_12_gram163_run0Rows.map Grid.ofRows
private theorem box36653_12_gram163_run0_eq : (box36653_12_gram162_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram163_run0 := by decide +kernel

private theorem box36653_12_gram163_run : box36653_12_gram162_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram163_run0 :=
  box36653_12_gram163_run0_eq

private def box36653_12_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram163_run0 0 0 0 8 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram163_left : Option (Grid 11) := box36653_12_gram163_leftRows.map Grid.ofRows
private theorem box36653_12_gram163_left_eq : splitChild? row36653Orientation.signs box36653_12_gram163_run0 0 0 0 8 (50680265935300) false = box36653_12_gram163_left := by decide +kernel

private def box36653_12_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram163_run0 0 0 0 8 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram163_right : Option (Grid 11) := box36653_12_gram163_rightRows.map Grid.ofRows
private theorem box36653_12_gram163_right_eq : splitChild? row36653Orientation.signs box36653_12_gram163_run0 0 0 0 8 (50680265935300) true = box36653_12_gram163_right := by decide +kernel

private def box36653_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram163_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_12_gram164_run0 : Option (Grid 11) := box36653_12_gram164_run0Rows.map Grid.ofRows
private theorem box36653_12_gram164_run0_eq : (box36653_12_gram163_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_12_gram164_run0 := by decide +kernel

private theorem box36653_12_gram164_run : box36653_12_gram163_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_12_gram164_run0 :=
  box36653_12_gram164_run0_eq

private def box36653_12_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram164_run0 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram164_left : Option (Grid 11) := box36653_12_gram164_leftRows.map Grid.ofRows
private theorem box36653_12_gram164_left_eq : splitChild? row36653Orientation.signs box36653_12_gram164_run0 0 0 5 8 (-150097408503961) false = box36653_12_gram164_left := by decide +kernel

private def box36653_12_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram164_run0 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram164_right : Option (Grid 11) := box36653_12_gram164_rightRows.map Grid.ofRows
private theorem box36653_12_gram164_right_eq : splitChild? row36653Orientation.signs box36653_12_gram164_run0 0 0 5 8 (-150097408503961) true = box36653_12_gram164_right := by decide +kernel

private def box36653_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram164_left.bind (run row36653Orientation.signs 7 0xa052a685a2856052821065a881a5))).map Grid.toRows)
private def box36653_12_gram165_run0 : Option (Grid 11) := box36653_12_gram165_run0Rows.map Grid.ofRows
private theorem box36653_12_gram165_run0_eq : (box36653_12_gram164_left.bind (run row36653Orientation.signs 7 0xa052a685a2856052821065a881a5)) = box36653_12_gram165_run0 := by decide +kernel

private theorem box36653_12_gram165_run : box36653_12_gram164_left.bind (run row36653Orientation.signs 7 0xa052a685a2856052821065a881a5) = box36653_12_gram165_run0 :=
  box36653_12_gram165_run0_eq

private def box36653_12_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram165_run0 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram165_left : Option (Grid 11) := box36653_12_gram165_leftRows.map Grid.ofRows
private theorem box36653_12_gram165_left_eq : splitChild? row36653Orientation.signs box36653_12_gram165_run0 0 0 0 5 (125243122861795) false = box36653_12_gram165_left := by decide +kernel

private def box36653_12_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram165_run0 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram165_right : Option (Grid 11) := box36653_12_gram165_rightRows.map Grid.ofRows
private theorem box36653_12_gram165_right_eq : splitChild? row36653Orientation.signs box36653_12_gram165_run0 0 0 0 5 (125243122861795) true = box36653_12_gram165_right := by decide +kernel

private def box36653_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram165_left.bind (run row36653Orientation.signs 8 0x50a880a5a054a063605265a0541040a5a063a3605410408664a0a680a052))).map Grid.toRows)
private def box36653_12_gram166_run0 : Option (Grid 11) := box36653_12_gram166_run0Rows.map Grid.ofRows
private theorem box36653_12_gram166_run0_eq : (box36653_12_gram165_left.bind (run row36653Orientation.signs 8 0x50a880a5a054a063605265a0541040a5a063a3605410408664a0a680a052)) = box36653_12_gram166_run0 := by decide +kernel

private def box36653_12_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram166_run0.bind (run row36653Orientation.signs 7 0x50a880a5a054a063605265a05410))).map Grid.toRows)
private def box36653_12_gram166_run8 : Option (Grid 11) := box36653_12_gram166_run8Rows.map Grid.ofRows
private theorem box36653_12_gram166_run8_eq : (box36653_12_gram166_run0.bind (run row36653Orientation.signs 7 0x50a880a5a054a063605265a05410)) = box36653_12_gram166_run8 := by decide +kernel

private theorem box36653_12_gram166_run : box36653_12_gram165_left.bind (run row36653Orientation.signs 15 0x50a880a5a054a063605265a0541040a5a063a3605410408664a0a680a052) = box36653_12_gram166_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x50a880a5a054a063605265a0541040a5a063a3605410408664a0a680a052 box36653_12_gram166_run0_eq (box36653_12_gram166_run8_eq)

def box36653_12_gram166 : Tree 11 := .close 15 0x50a880a5a054a063605265a0541040a5a063a3605410408664a0a680a052
private theorem box36653_12_gram166_checked : box36653_12_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram165_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram166_run (by decide +kernel)

private def box36653_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram165_right.bind (run row36653Orientation.signs 8 0xa064605265a064a0a680a054a0635410a386408664a0a68060524051))).map Grid.toRows)
private def box36653_12_gram167_run0 : Option (Grid 11) := box36653_12_gram167_run0Rows.map Grid.ofRows
private theorem box36653_12_gram167_run0_eq : (box36653_12_gram165_right.bind (run row36653Orientation.signs 8 0xa064605265a064a0a680a054a0635410a386408664a0a68060524051)) = box36653_12_gram167_run0 := by decide +kernel

private def box36653_12_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram167_run0.bind (run row36653Orientation.signs 6 0xa064605265a064a0a680a054))).map Grid.toRows)
private def box36653_12_gram167_run8 : Option (Grid 11) := box36653_12_gram167_run8Rows.map Grid.ofRows
private theorem box36653_12_gram167_run8_eq : (box36653_12_gram167_run0.bind (run row36653Orientation.signs 6 0xa064605265a064a0a680a054)) = box36653_12_gram167_run8 := by decide +kernel

private theorem box36653_12_gram167_run : box36653_12_gram165_right.bind (run row36653Orientation.signs 14 0xa064605265a064a0a680a054a0635410a386408664a0a68060524051) = box36653_12_gram167_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa064605265a064a0a680a054a0635410a386408664a0a68060524051 box36653_12_gram167_run0_eq (box36653_12_gram167_run8_eq)

def box36653_12_gram167 : Tree 11 := .close 14 0xa064605265a064a0a680a054a0635410a386408664a0a68060524051
private theorem box36653_12_gram167_checked : box36653_12_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram165_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram167_run (by decide +kernel)

def box36653_12_gram165 : Tree 11 := .split 7 0xa052a685a2856052821065a881a5 0 5 (125243122861795) box36653_12_gram166 box36653_12_gram167
private theorem box36653_12_gram165_checked : box36653_12_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram164_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram165_run box36653_12_gram165_left_eq box36653_12_gram165_right_eq box36653_12_gram166_checked box36653_12_gram167_checked

private def box36653_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram164_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_12_gram168_run0 : Option (Grid 11) := box36653_12_gram168_run0Rows.map Grid.ofRows
private theorem box36653_12_gram168_run0_eq : (box36653_12_gram164_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_12_gram168_run0 := by decide +kernel

private theorem box36653_12_gram168_run : box36653_12_gram164_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_12_gram168_run0 :=
  box36653_12_gram168_run0_eq

private def box36653_12_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram168_run0 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram168_left : Option (Grid 11) := box36653_12_gram168_leftRows.map Grid.ofRows
private theorem box36653_12_gram168_left_eq : splitChild? row36653Orientation.signs box36653_12_gram168_run0 0 0 0 5 (125243122861795) false = box36653_12_gram168_left := by decide +kernel

private def box36653_12_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram168_run0 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram168_right : Option (Grid 11) := box36653_12_gram168_rightRows.map Grid.ofRows
private theorem box36653_12_gram168_right_eq : splitChild? row36653Orientation.signs box36653_12_gram168_run0 0 0 0 5 (125243122861795) true = box36653_12_gram168_right := by decide +kernel

private def box36653_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram168_left.bind (run row36653Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box36653_12_gram169_run0 : Option (Grid 11) := box36653_12_gram169_run0Rows.map Grid.ofRows
private theorem box36653_12_gram169_run0_eq : (box36653_12_gram168_left.bind (run row36653Orientation.signs 2 0xa0522150)) = box36653_12_gram169_run0 := by decide +kernel

private theorem box36653_12_gram169_run : box36653_12_gram168_left.bind (run row36653Orientation.signs 2 0xa0522150) = box36653_12_gram169_run0 :=
  box36653_12_gram169_run0_eq

private def box36653_12_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram169_run0 0 0 0 8 (25825980293135) false).map Grid.toRows)
private def box36653_12_gram169_left : Option (Grid 11) := box36653_12_gram169_leftRows.map Grid.ofRows
private theorem box36653_12_gram169_left_eq : splitChild? row36653Orientation.signs box36653_12_gram169_run0 0 0 0 8 (25825980293135) false = box36653_12_gram169_left := by decide +kernel

private def box36653_12_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram169_run0 0 0 0 8 (25825980293135) true).map Grid.toRows)
private def box36653_12_gram169_right : Option (Grid 11) := box36653_12_gram169_rightRows.map Grid.ofRows
private theorem box36653_12_gram169_right_eq : splitChild? row36653Orientation.signs box36653_12_gram169_run0 0 0 0 8 (25825980293135) true = box36653_12_gram169_right := by decide +kernel

private def box36653_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram169_left.bind (run row36653Orientation.signs 8 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365a1656184653264a0a680a18053a8a386a685a085a05265326032612053103210a286a083608340815380318082508150))).map Grid.toRows)
private def box36653_12_gram170_run0 : Option (Grid 11) := box36653_12_gram170_run0Rows.map Grid.ofRows
private theorem box36653_12_gram170_run0_eq : (box36653_12_gram169_left.bind (run row36653Orientation.signs 8 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365a1656184653264a0a680a18053a8a386a685a085a05265326032612053103210a286a083608340815380318082508150)) = box36653_12_gram170_run0 := by decide +kernel

private def box36653_12_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram170_run0.bind (run row36653Orientation.signs 8 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365a1656184653264a0a680a18053a8a386a685a085a05265326032612053103210))).map Grid.toRows)
private def box36653_12_gram170_run8 : Option (Grid 11) := box36653_12_gram170_run8Rows.map Grid.ofRows
private theorem box36653_12_gram170_run8_eq : (box36653_12_gram170_run0.bind (run row36653Orientation.signs 8 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365a1656184653264a0a680a18053a8a386a685a085a05265326032612053103210)) = box36653_12_gram170_run8 := by decide +kernel

private def box36653_12_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram170_run8.bind (run row36653Orientation.signs 8 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365a1656184653264a0a680a18053a8a386))).map Grid.toRows)
private def box36653_12_gram170_run16 : Option (Grid 11) := box36653_12_gram170_run16Rows.map Grid.ofRows
private theorem box36653_12_gram170_run16_eq : (box36653_12_gram170_run8.bind (run row36653Orientation.signs 8 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365a1656184653264a0a680a18053a8a386)) = box36653_12_gram170_run16 := by decide +kernel

private def box36653_12_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram170_run16.bind (run row36653Orientation.signs 8 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365))).map Grid.toRows)
private def box36653_12_gram170_run24 : Option (Grid 11) := box36653_12_gram170_run24Rows.map Grid.ofRows
private theorem box36653_12_gram170_run24_eq : (box36653_12_gram170_run16.bind (run row36653Orientation.signs 8 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365)) = box36653_12_gram170_run24 := by decide +kernel

private def box36653_12_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram170_run24.bind (run row36653Orientation.signs 8 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a165))).map Grid.toRows)
private def box36653_12_gram170_run32 : Option (Grid 11) := box36653_12_gram170_run32Rows.map Grid.ofRows
private theorem box36653_12_gram170_run32_eq : (box36653_12_gram170_run24.bind (run row36653Orientation.signs 8 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a165)) = box36653_12_gram170_run32 := by decide +kernel

private def box36653_12_gram170_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram170_run32.bind (run row36653Orientation.signs 8 0x402121602130421042864086316561a4608465326032))).map Grid.toRows)
private def box36653_12_gram170_run40 : Option (Grid 11) := box36653_12_gram170_run40Rows.map Grid.ofRows
private theorem box36653_12_gram170_run40_eq : (box36653_12_gram170_run32.bind (run row36653Orientation.signs 8 0x402121602130421042864086316561a4608465326032)) = box36653_12_gram170_run40 := by decide +kernel

private def box36653_12_gram170_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram170_run40.bind (run row36653Orientation.signs 3 0x402121602130))).map Grid.toRows)
private def box36653_12_gram170_run48 : Option (Grid 11) := box36653_12_gram170_run48Rows.map Grid.ofRows
private theorem box36653_12_gram170_run48_eq : (box36653_12_gram170_run40.bind (run row36653Orientation.signs 3 0x402121602130)) = box36653_12_gram170_run48 := by decide +kernel

private theorem box36653_12_gram170_run : box36653_12_gram169_left.bind (run row36653Orientation.signs 51 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365a1656184653264a0a680a18053a8a386a685a085a05265326032612053103210a286a083608340815380318082508150) = box36653_12_gram170_run48 :=
  run_from_eq row36653Orientation.signs 8 43 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365a1656184653264a0a680a18053a8a386a685a085a05265326032612053103210a286a083608340815380318082508150 box36653_12_gram170_run0_eq (run_from_eq row36653Orientation.signs 8 35 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365a1656184653264a0a680a18053a8a386a685a085a05265326032612053103210 box36653_12_gram170_run8_eq (run_from_eq row36653Orientation.signs 8 27 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365a1656184653264a0a680a18053a8a386 box36653_12_gram170_run16_eq (run_from_eq row36653Orientation.signs 8 19 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365 box36653_12_gram170_run24_eq (run_from_eq row36653Orientation.signs 8 11 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a165 box36653_12_gram170_run32_eq (run_from_eq row36653Orientation.signs 8 3 0x402121602130421042864086316561a4608465326032 box36653_12_gram170_run40_eq (box36653_12_gram170_run48_eq))))))

def box36653_12_gram170 : Tree 11 := .close 51 0x402121602130421042864086316561a460846532603264a140516120321054a653a64086a16561a4618460536532315064a853a8a365a1656184653264a0a680a18053a8a386a685a085a05265326032612053103210a286a083608340815380318082508150
private theorem box36653_12_gram170_checked : box36653_12_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram169_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram170_run (by decide +kernel)

private def box36653_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram169_right.bind (run row36653Orientation.signs 4 0x3210a08331808150))).map Grid.toRows)
private def box36653_12_gram171_run0 : Option (Grid 11) := box36653_12_gram171_run0Rows.map Grid.ofRows
private theorem box36653_12_gram171_run0_eq : (box36653_12_gram169_right.bind (run row36653Orientation.signs 4 0x3210a08331808150)) = box36653_12_gram171_run0 := by decide +kernel

private theorem box36653_12_gram171_run : box36653_12_gram169_right.bind (run row36653Orientation.signs 4 0x3210a08331808150) = box36653_12_gram171_run0 :=
  box36653_12_gram171_run0_eq

private def box36653_12_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram171_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram171_left : Option (Grid 11) := box36653_12_gram171_leftRows.map Grid.ofRows
private theorem box36653_12_gram171_left_eq : splitChild? row36653Orientation.signs box36653_12_gram171_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram171_left := by decide +kernel

private def box36653_12_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram171_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram171_right : Option (Grid 11) := box36653_12_gram171_rightRows.map Grid.ofRows
private theorem box36653_12_gram171_right_eq : splitChild? row36653Orientation.signs box36653_12_gram171_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram171_right := by decide +kernel

private def box36653_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram171_left.bind (run row36653Orientation.signs 8 0xa083a362a680a685a285a08565828250))).map Grid.toRows)
private def box36653_12_gram172_run0 : Option (Grid 11) := box36653_12_gram172_run0Rows.map Grid.ofRows
private theorem box36653_12_gram172_run0_eq : (box36653_12_gram171_left.bind (run row36653Orientation.signs 8 0xa083a362a680a685a285a08565828250)) = box36653_12_gram172_run0 := by decide +kernel

private theorem box36653_12_gram172_run : box36653_12_gram171_left.bind (run row36653Orientation.signs 8 0xa083a362a680a685a285a08565828250) = box36653_12_gram172_run0 :=
  box36653_12_gram172_run0_eq

def box36653_12_gram172 : Tree 11 := .close 8 0xa083a362a680a685a285a08565828250
private theorem box36653_12_gram172_checked : box36653_12_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram171_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram172_run (by decide +kernel)

private def box36653_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram171_right.bind (run row36653Orientation.signs 8 0xa083a352a38053805310321053a8a386a685a285a0856582318082508150))).map Grid.toRows)
private def box36653_12_gram173_run0 : Option (Grid 11) := box36653_12_gram173_run0Rows.map Grid.ofRows
private theorem box36653_12_gram173_run0_eq : (box36653_12_gram171_right.bind (run row36653Orientation.signs 8 0xa083a352a38053805310321053a8a386a685a285a0856582318082508150)) = box36653_12_gram173_run0 := by decide +kernel

private def box36653_12_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram173_run0.bind (run row36653Orientation.signs 7 0xa083a352a38053805310321053a8))).map Grid.toRows)
private def box36653_12_gram173_run8 : Option (Grid 11) := box36653_12_gram173_run8Rows.map Grid.ofRows
private theorem box36653_12_gram173_run8_eq : (box36653_12_gram173_run0.bind (run row36653Orientation.signs 7 0xa083a352a38053805310321053a8)) = box36653_12_gram173_run8 := by decide +kernel

private theorem box36653_12_gram173_run : box36653_12_gram171_right.bind (run row36653Orientation.signs 15 0xa083a352a38053805310321053a8a386a685a285a0856582318082508150) = box36653_12_gram173_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa083a352a38053805310321053a8a386a685a285a0856582318082508150 box36653_12_gram173_run0_eq (box36653_12_gram173_run8_eq)

def box36653_12_gram173 : Tree 11 := .close 15 0xa083a352a38053805310321053a8a386a685a285a0856582318082508150
private theorem box36653_12_gram173_checked : box36653_12_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram171_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram173_run (by decide +kernel)

def box36653_12_gram171 : Tree 11 := .split 4 0x3210a08331808150 5 8 (-125243122861796) box36653_12_gram172 box36653_12_gram173
private theorem box36653_12_gram171_checked : box36653_12_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram169_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram171_run box36653_12_gram171_left_eq box36653_12_gram171_right_eq box36653_12_gram172_checked box36653_12_gram173_checked

def box36653_12_gram169 : Tree 11 := .split 2 0xa0522150 0 8 (25825980293135) box36653_12_gram170 box36653_12_gram171
private theorem box36653_12_gram169_checked : box36653_12_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram168_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram169_run box36653_12_gram169_left_eq box36653_12_gram169_right_eq box36653_12_gram170_checked box36653_12_gram171_checked

private def box36653_12_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram168_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram174_run0 : Option (Grid 11) := box36653_12_gram174_run0Rows.map Grid.ofRows
private theorem box36653_12_gram174_run0_eq : (box36653_12_gram168_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram174_run0 := by decide +kernel

private theorem box36653_12_gram174_run : box36653_12_gram168_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram174_run0 :=
  box36653_12_gram174_run0_eq

private def box36653_12_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram174_run0 0 0 0 8 (25825980293135) false).map Grid.toRows)
private def box36653_12_gram174_left : Option (Grid 11) := box36653_12_gram174_leftRows.map Grid.ofRows
private theorem box36653_12_gram174_left_eq : splitChild? row36653Orientation.signs box36653_12_gram174_run0 0 0 0 8 (25825980293135) false = box36653_12_gram174_left := by decide +kernel

private def box36653_12_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram174_run0 0 0 0 8 (25825980293135) true).map Grid.toRows)
private def box36653_12_gram174_right : Option (Grid 11) := box36653_12_gram174_rightRows.map Grid.ofRows
private theorem box36653_12_gram174_right_eq : splitChild? row36653Orientation.signs box36653_12_gram174_run0 0 0 0 8 (25825980293135) true = box36653_12_gram174_right := by decide +kernel

private def box36653_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram174_left.bind (run row36653Orientation.signs 8 0x60844052405154205410428640866084603264a1405154a6a16561846532613264a853a8a365a680a180a685a085a0526532612053103210a286a0836083318082508150))).map Grid.toRows)
private def box36653_12_gram175_run0 : Option (Grid 11) := box36653_12_gram175_run0Rows.map Grid.ofRows
private theorem box36653_12_gram175_run0_eq : (box36653_12_gram174_left.bind (run row36653Orientation.signs 8 0x60844052405154205410428640866084603264a1405154a6a16561846532613264a853a8a365a680a180a685a085a0526532612053103210a286a0836083318082508150)) = box36653_12_gram175_run0 := by decide +kernel

private def box36653_12_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram175_run0.bind (run row36653Orientation.signs 8 0x60844052405154205410428640866084603264a1405154a6a16561846532613264a853a8a365a680a180a685a085a05265326120))).map Grid.toRows)
private def box36653_12_gram175_run8 : Option (Grid 11) := box36653_12_gram175_run8Rows.map Grid.ofRows
private theorem box36653_12_gram175_run8_eq : (box36653_12_gram175_run0.bind (run row36653Orientation.signs 8 0x60844052405154205410428640866084603264a1405154a6a16561846532613264a853a8a365a680a180a685a085a05265326120)) = box36653_12_gram175_run8 := by decide +kernel

private def box36653_12_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram175_run8.bind (run row36653Orientation.signs 8 0x60844052405154205410428640866084603264a1405154a6a16561846532613264a853a8))).map Grid.toRows)
private def box36653_12_gram175_run16 : Option (Grid 11) := box36653_12_gram175_run16Rows.map Grid.ofRows
private theorem box36653_12_gram175_run16_eq : (box36653_12_gram175_run8.bind (run row36653Orientation.signs 8 0x60844052405154205410428640866084603264a1405154a6a16561846532613264a853a8)) = box36653_12_gram175_run16 := by decide +kernel

private def box36653_12_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram175_run16.bind (run row36653Orientation.signs 8 0x60844052405154205410428640866084603264a1))).map Grid.toRows)
private def box36653_12_gram175_run24 : Option (Grid 11) := box36653_12_gram175_run24Rows.map Grid.ofRows
private theorem box36653_12_gram175_run24_eq : (box36653_12_gram175_run16.bind (run row36653Orientation.signs 8 0x60844052405154205410428640866084603264a1)) = box36653_12_gram175_run24 := by decide +kernel

private def box36653_12_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram175_run24.bind (run row36653Orientation.signs 2 0x60844052))).map Grid.toRows)
private def box36653_12_gram175_run32 : Option (Grid 11) := box36653_12_gram175_run32Rows.map Grid.ofRows
private theorem box36653_12_gram175_run32_eq : (box36653_12_gram175_run24.bind (run row36653Orientation.signs 2 0x60844052)) = box36653_12_gram175_run32 := by decide +kernel

private theorem box36653_12_gram175_run : box36653_12_gram174_left.bind (run row36653Orientation.signs 34 0x60844052405154205410428640866084603264a1405154a6a16561846532613264a853a8a365a680a180a685a085a0526532612053103210a286a0836083318082508150) = box36653_12_gram175_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x60844052405154205410428640866084603264a1405154a6a16561846532613264a853a8a365a680a180a685a085a0526532612053103210a286a0836083318082508150 box36653_12_gram175_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x60844052405154205410428640866084603264a1405154a6a16561846532613264a853a8a365a680a180a685a085a05265326120 box36653_12_gram175_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x60844052405154205410428640866084603264a1405154a6a16561846532613264a853a8 box36653_12_gram175_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x60844052405154205410428640866084603264a1 box36653_12_gram175_run24_eq (box36653_12_gram175_run32_eq))))

def box36653_12_gram175 : Tree 11 := .close 34 0x60844052405154205410428640866084603264a1405154a6a16561846532613264a853a8a365a680a180a685a085a0526532612053103210a286a0836083318082508150
private theorem box36653_12_gram175_checked : box36653_12_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram174_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram175_run (by decide +kernel)

private theorem box36653_12_gram176_run : box36653_12_gram174_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram174_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram174_right

private def box36653_12_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram174_right 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram176_left : Option (Grid 11) := box36653_12_gram176_leftRows.map Grid.ofRows
private theorem box36653_12_gram176_left_eq : splitChild? row36653Orientation.signs box36653_12_gram174_right 0 0 5 8 (-125243122861796) false = box36653_12_gram176_left := by decide +kernel

private def box36653_12_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram174_right 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram176_right : Option (Grid 11) := box36653_12_gram176_rightRows.map Grid.ofRows
private theorem box36653_12_gram176_right_eq : splitChild? row36653Orientation.signs box36653_12_gram174_right 0 0 5 8 (-125243122861796) true = box36653_12_gram176_right := by decide +kernel

private def box36653_12_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram176_left.bind (run row36653Orientation.signs 8 0x31808150315053a850a880a5a365a083a6806580a380a685a085a083a0526052531065a8a2856582318082508150))).map Grid.toRows)
private def box36653_12_gram177_run0 : Option (Grid 11) := box36653_12_gram177_run0Rows.map Grid.ofRows
private theorem box36653_12_gram177_run0_eq : (box36653_12_gram176_left.bind (run row36653Orientation.signs 8 0x31808150315053a850a880a5a365a083a6806580a380a685a085a083a0526052531065a8a2856582318082508150)) = box36653_12_gram177_run0 := by decide +kernel

private def box36653_12_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram177_run0.bind (run row36653Orientation.signs 8 0x31808150315053a850a880a5a365a083a6806580a380a685a085a083a052))).map Grid.toRows)
private def box36653_12_gram177_run8 : Option (Grid 11) := box36653_12_gram177_run8Rows.map Grid.ofRows
private theorem box36653_12_gram177_run8_eq : (box36653_12_gram177_run0.bind (run row36653Orientation.signs 8 0x31808150315053a850a880a5a365a083a6806580a380a685a085a083a052)) = box36653_12_gram177_run8 := by decide +kernel

private def box36653_12_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram177_run8.bind (run row36653Orientation.signs 7 0x31808150315053a850a880a5a365))).map Grid.toRows)
private def box36653_12_gram177_run16 : Option (Grid 11) := box36653_12_gram177_run16Rows.map Grid.ofRows
private theorem box36653_12_gram177_run16_eq : (box36653_12_gram177_run8.bind (run row36653Orientation.signs 7 0x31808150315053a850a880a5a365)) = box36653_12_gram177_run16 := by decide +kernel

private theorem box36653_12_gram177_run : box36653_12_gram176_left.bind (run row36653Orientation.signs 23 0x31808150315053a850a880a5a365a083a6806580a380a685a085a083a0526052531065a8a2856582318082508150) = box36653_12_gram177_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x31808150315053a850a880a5a365a083a6806580a380a685a085a083a0526052531065a8a2856582318082508150 box36653_12_gram177_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x31808150315053a850a880a5a365a083a6806580a380a685a085a083a052 box36653_12_gram177_run8_eq (box36653_12_gram177_run16_eq))

def box36653_12_gram177 : Tree 11 := .close 23 0x31808150315053a850a880a5a365a083a6806580a380a685a085a083a0526052531065a8a2856582318082508150
private theorem box36653_12_gram177_checked : box36653_12_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram176_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram177_run (by decide +kernel)

private def box36653_12_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram176_right.bind (run row36653Orientation.signs 8 0x80a5a083a085a365a0525310a685a28565825380318082508150))).map Grid.toRows)
private def box36653_12_gram178_run0 : Option (Grid 11) := box36653_12_gram178_run0Rows.map Grid.ofRows
private theorem box36653_12_gram178_run0_eq : (box36653_12_gram176_right.bind (run row36653Orientation.signs 8 0x80a5a083a085a365a0525310a685a28565825380318082508150)) = box36653_12_gram178_run0 := by decide +kernel

private def box36653_12_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram178_run0.bind (run row36653Orientation.signs 5 0x80a5a083a085a365a052))).map Grid.toRows)
private def box36653_12_gram178_run8 : Option (Grid 11) := box36653_12_gram178_run8Rows.map Grid.ofRows
private theorem box36653_12_gram178_run8_eq : (box36653_12_gram178_run0.bind (run row36653Orientation.signs 5 0x80a5a083a085a365a052)) = box36653_12_gram178_run8 := by decide +kernel

private theorem box36653_12_gram178_run : box36653_12_gram176_right.bind (run row36653Orientation.signs 13 0x80a5a083a085a365a0525310a685a28565825380318082508150) = box36653_12_gram178_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x80a5a083a085a365a0525310a685a28565825380318082508150 box36653_12_gram178_run0_eq (box36653_12_gram178_run8_eq)

def box36653_12_gram178 : Tree 11 := .close 13 0x80a5a083a085a365a0525310a685a28565825380318082508150
private theorem box36653_12_gram178_checked : box36653_12_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram176_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram178_run (by decide +kernel)

def box36653_12_gram176 : Tree 11 := .split 0 0x0 5 8 (-125243122861796) box36653_12_gram177 box36653_12_gram178
private theorem box36653_12_gram176_checked : box36653_12_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram174_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram176_run box36653_12_gram176_left_eq box36653_12_gram176_right_eq box36653_12_gram177_checked box36653_12_gram178_checked

def box36653_12_gram174 : Tree 11 := .split 1 0x2150 0 8 (25825980293135) box36653_12_gram175 box36653_12_gram176
private theorem box36653_12_gram174_checked : box36653_12_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram168_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram174_run box36653_12_gram174_left_eq box36653_12_gram174_right_eq box36653_12_gram175_checked box36653_12_gram176_checked

def box36653_12_gram168 : Tree 11 := .split 1 0xa285 0 5 (125243122861795) box36653_12_gram169 box36653_12_gram174
private theorem box36653_12_gram168_checked : box36653_12_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram164_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram168_run box36653_12_gram168_left_eq box36653_12_gram168_right_eq box36653_12_gram169_checked box36653_12_gram174_checked

def box36653_12_gram164 : Tree 11 := .split 1 0xa083 5 8 (-150097408503961) box36653_12_gram165 box36653_12_gram168
private theorem box36653_12_gram164_checked : box36653_12_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram163_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram164_run box36653_12_gram164_left_eq box36653_12_gram164_right_eq box36653_12_gram165_checked box36653_12_gram168_checked

private def box36653_12_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram163_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_12_gram179_run0 : Option (Grid 11) := box36653_12_gram179_run0Rows.map Grid.ofRows
private theorem box36653_12_gram179_run0_eq : (box36653_12_gram163_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_12_gram179_run0 := by decide +kernel

private theorem box36653_12_gram179_run : box36653_12_gram163_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_12_gram179_run0 :=
  box36653_12_gram179_run0_eq

private def box36653_12_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram179_run0 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram179_left : Option (Grid 11) := box36653_12_gram179_leftRows.map Grid.ofRows
private theorem box36653_12_gram179_left_eq : splitChild? row36653Orientation.signs box36653_12_gram179_run0 0 0 5 8 (-150097408503961) false = box36653_12_gram179_left := by decide +kernel

private def box36653_12_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram179_run0 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram179_right : Option (Grid 11) := box36653_12_gram179_rightRows.map Grid.ofRows
private theorem box36653_12_gram179_right_eq : splitChild? row36653Orientation.signs box36653_12_gram179_run0 0 0 5 8 (-150097408503961) true = box36653_12_gram179_right := by decide +kernel

private def box36653_12_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram179_left.bind (run row36653Orientation.signs 6 0x3260a685a154605265a854a8))).map Grid.toRows)
private def box36653_12_gram180_run0 : Option (Grid 11) := box36653_12_gram180_run0Rows.map Grid.ofRows
private theorem box36653_12_gram180_run0_eq : (box36653_12_gram179_left.bind (run row36653Orientation.signs 6 0x3260a685a154605265a854a8)) = box36653_12_gram180_run0 := by decide +kernel

private theorem box36653_12_gram180_run : box36653_12_gram179_left.bind (run row36653Orientation.signs 6 0x3260a685a154605265a854a8) = box36653_12_gram180_run0 :=
  box36653_12_gram180_run0_eq

private def box36653_12_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram180_run0 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram180_left : Option (Grid 11) := box36653_12_gram180_leftRows.map Grid.ofRows
private theorem box36653_12_gram180_left_eq : splitChild? row36653Orientation.signs box36653_12_gram180_run0 0 0 0 5 (125243122861795) false = box36653_12_gram180_left := by decide +kernel

private def box36653_12_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram180_run0 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram180_right : Option (Grid 11) := box36653_12_gram180_rightRows.map Grid.ofRows
private theorem box36653_12_gram180_right_eq : splitChild? row36653Orientation.signs box36653_12_gram180_run0 0 0 0 5 (125243122861795) true = box36653_12_gram180_right := by decide +kernel

private def box36653_12_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram180_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150))).map Grid.toRows)
private def box36653_12_gram181_run0 : Option (Grid 11) := box36653_12_gram181_run0Rows.map Grid.ofRows
private theorem box36653_12_gram181_run0_eq : (box36653_12_gram180_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150)) = box36653_12_gram181_run0 := by decide +kernel

private theorem box36653_12_gram181_run : box36653_12_gram180_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150) = box36653_12_gram181_run0 :=
  box36653_12_gram181_run0_eq

private def box36653_12_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram181_run0 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram181_left : Option (Grid 11) := box36653_12_gram181_leftRows.map Grid.ofRows
private theorem box36653_12_gram181_left_eq : splitChild? row36653Orientation.signs box36653_12_gram181_run0 0 0 0 8 (75534551577465) false = box36653_12_gram181_left := by decide +kernel

private def box36653_12_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram181_run0 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram181_right : Option (Grid 11) := box36653_12_gram181_rightRows.map Grid.ofRows
private theorem box36653_12_gram181_right_eq : splitChild? row36653Orientation.signs box36653_12_gram181_run0 0 0 0 8 (75534551577465) true = box36653_12_gram181_right := by decide +kernel

private def box36653_12_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram181_left.bind (run row36653Orientation.signs 8 0xa150a12050a8a154a054a083a3605410408664a0a680))).map Grid.toRows)
private def box36653_12_gram182_run0 : Option (Grid 11) := box36653_12_gram182_run0Rows.map Grid.ofRows
private theorem box36653_12_gram182_run0_eq : (box36653_12_gram181_left.bind (run row36653Orientation.signs 8 0xa150a12050a8a154a054a083a3605410408664a0a680)) = box36653_12_gram182_run0 := by decide +kernel

private def box36653_12_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram182_run0.bind (run row36653Orientation.signs 3 0xa150a12050a8))).map Grid.toRows)
private def box36653_12_gram182_run8 : Option (Grid 11) := box36653_12_gram182_run8Rows.map Grid.ofRows
private theorem box36653_12_gram182_run8_eq : (box36653_12_gram182_run0.bind (run row36653Orientation.signs 3 0xa150a12050a8)) = box36653_12_gram182_run8 := by decide +kernel

private theorem box36653_12_gram182_run : box36653_12_gram181_left.bind (run row36653Orientation.signs 11 0xa150a12050a8a154a054a083a3605410408664a0a680) = box36653_12_gram182_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa150a12050a8a154a054a083a3605410408664a0a680 box36653_12_gram182_run0_eq (box36653_12_gram182_run8_eq)

def box36653_12_gram182 : Tree 11 := .close 11 0xa150a12050a8a154a054a083a3605410408664a0a680
private theorem box36653_12_gram182_checked : box36653_12_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram181_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram182_run (by decide +kernel)

private def box36653_12_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram181_right.bind (run row36653Orientation.signs 5 0xa2858210a08331808150))).map Grid.toRows)
private def box36653_12_gram183_run0 : Option (Grid 11) := box36653_12_gram183_run0Rows.map Grid.ofRows
private theorem box36653_12_gram183_run0_eq : (box36653_12_gram181_right.bind (run row36653Orientation.signs 5 0xa2858210a08331808150)) = box36653_12_gram183_run0 := by decide +kernel

private theorem box36653_12_gram183_run : box36653_12_gram181_right.bind (run row36653Orientation.signs 5 0xa2858210a08331808150) = box36653_12_gram183_run0 :=
  box36653_12_gram183_run0_eq

private def box36653_12_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram183_run0 0 0 5 8 (-174951694146126) false).map Grid.toRows)
private def box36653_12_gram183_left : Option (Grid 11) := box36653_12_gram183_leftRows.map Grid.ofRows
private theorem box36653_12_gram183_left_eq : splitChild? row36653Orientation.signs box36653_12_gram183_run0 0 0 5 8 (-174951694146126) false = box36653_12_gram183_left := by decide +kernel

private def box36653_12_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram183_run0 0 0 5 8 (-174951694146126) true).map Grid.toRows)
private def box36653_12_gram183_right : Option (Grid 11) := box36653_12_gram183_rightRows.map Grid.ofRows
private theorem box36653_12_gram183_right_eq : splitChild? row36653Orientation.signs box36653_12_gram183_run0 0 0 5 8 (-174951694146126) true = box36653_12_gram183_right := by decide +kernel

private def box36653_12_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram183_left.bind (run row36653Orientation.signs 8 0xa054a08354a0a36054a840a54085a054a083a3215480a18031808150))).map Grid.toRows)
private def box36653_12_gram184_run0 : Option (Grid 11) := box36653_12_gram184_run0Rows.map Grid.ofRows
private theorem box36653_12_gram184_run0_eq : (box36653_12_gram183_left.bind (run row36653Orientation.signs 8 0xa054a08354a0a36054a840a54085a054a083a3215480a18031808150)) = box36653_12_gram184_run0 := by decide +kernel

private def box36653_12_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram184_run0.bind (run row36653Orientation.signs 6 0xa054a08354a0a36054a840a5))).map Grid.toRows)
private def box36653_12_gram184_run8 : Option (Grid 11) := box36653_12_gram184_run8Rows.map Grid.ofRows
private theorem box36653_12_gram184_run8_eq : (box36653_12_gram184_run0.bind (run row36653Orientation.signs 6 0xa054a08354a0a36054a840a5)) = box36653_12_gram184_run8 := by decide +kernel

private theorem box36653_12_gram184_run : box36653_12_gram183_left.bind (run row36653Orientation.signs 14 0xa054a08354a0a36054a840a54085a054a083a3215480a18031808150) = box36653_12_gram184_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa054a08354a0a36054a840a54085a054a083a3215480a18031808150 box36653_12_gram184_run0_eq (box36653_12_gram184_run8_eq)

def box36653_12_gram184 : Tree 11 := .close 14 0xa054a08354a0a36054a840a54085a054a083a3215480a18031808150
private theorem box36653_12_gram184_checked : box36653_12_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram183_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram184_run (by decide +kernel)

private def box36653_12_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram183_right.bind (run row36653Orientation.signs 8 0x80a3a083a380a360a083a321a285a085))).map Grid.toRows)
private def box36653_12_gram185_run0 : Option (Grid 11) := box36653_12_gram185_run0Rows.map Grid.ofRows
private theorem box36653_12_gram185_run0_eq : (box36653_12_gram183_right.bind (run row36653Orientation.signs 8 0x80a3a083a380a360a083a321a285a085)) = box36653_12_gram185_run0 := by decide +kernel

private theorem box36653_12_gram185_run : box36653_12_gram183_right.bind (run row36653Orientation.signs 8 0x80a3a083a380a360a083a321a285a085) = box36653_12_gram185_run0 :=
  box36653_12_gram185_run0_eq

def box36653_12_gram185 : Tree 11 := .close 8 0x80a3a083a380a360a083a321a285a085
private theorem box36653_12_gram185_checked : box36653_12_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram183_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram185_run (by decide +kernel)

def box36653_12_gram183 : Tree 11 := .split 5 0xa2858210a08331808150 5 8 (-174951694146126) box36653_12_gram184 box36653_12_gram185
private theorem box36653_12_gram183_checked : box36653_12_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram181_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram183_run box36653_12_gram183_left_eq box36653_12_gram183_right_eq box36653_12_gram184_checked box36653_12_gram185_checked

def box36653_12_gram181 : Tree 11 := .split 6 0xa054a052a285821081502150 0 8 (75534551577465) box36653_12_gram182 box36653_12_gram183
private theorem box36653_12_gram181_checked : box36653_12_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram180_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram181_run box36653_12_gram181_left_eq box36653_12_gram181_right_eq box36653_12_gram182_checked box36653_12_gram183_checked

private def box36653_12_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram180_right.bind (run row36653Orientation.signs 8 0xa052a685a285652082106052405181502150))).map Grid.toRows)
private def box36653_12_gram186_run0 : Option (Grid 11) := box36653_12_gram186_run0Rows.map Grid.ofRows
private theorem box36653_12_gram186_run0_eq : (box36653_12_gram180_right.bind (run row36653Orientation.signs 8 0xa052a685a285652082106052405181502150)) = box36653_12_gram186_run0 := by decide +kernel

private def box36653_12_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram186_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_12_gram186_run8 : Option (Grid 11) := box36653_12_gram186_run8Rows.map Grid.ofRows
private theorem box36653_12_gram186_run8_eq : (box36653_12_gram186_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_12_gram186_run8 := by decide +kernel

private theorem box36653_12_gram186_run : box36653_12_gram180_right.bind (run row36653Orientation.signs 9 0xa052a685a285652082106052405181502150) = box36653_12_gram186_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052a685a285652082106052405181502150 box36653_12_gram186_run0_eq (box36653_12_gram186_run8_eq)

private def box36653_12_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram186_run8 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram186_left : Option (Grid 11) := box36653_12_gram186_leftRows.map Grid.ofRows
private theorem box36653_12_gram186_left_eq : splitChild? row36653Orientation.signs box36653_12_gram186_run8 0 0 0 8 (75534551577465) false = box36653_12_gram186_left := by decide +kernel

private def box36653_12_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram186_run8 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram186_right : Option (Grid 11) := box36653_12_gram186_rightRows.map Grid.ofRows
private theorem box36653_12_gram186_right_eq : splitChild? row36653Orientation.signs box36653_12_gram186_run8 0 0 0 8 (75534551577465) true = box36653_12_gram186_right := by decide +kernel

private def box36653_12_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram186_left.bind (run row36653Orientation.signs 8 0x8064605265a0a68064804086a054a083a05264a0a360a285a083a052a3608210a285a08381508210))).map Grid.toRows)
private def box36653_12_gram187_run0 : Option (Grid 11) := box36653_12_gram187_run0Rows.map Grid.ofRows
private theorem box36653_12_gram187_run0_eq : (box36653_12_gram186_left.bind (run row36653Orientation.signs 8 0x8064605265a0a68064804086a054a083a05264a0a360a285a083a052a3608210a285a08381508210)) = box36653_12_gram187_run0 := by decide +kernel

private def box36653_12_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram187_run0.bind (run row36653Orientation.signs 8 0x8064605265a0a68064804086a054a083a05264a0a360a285))).map Grid.toRows)
private def box36653_12_gram187_run8 : Option (Grid 11) := box36653_12_gram187_run8Rows.map Grid.ofRows
private theorem box36653_12_gram187_run8_eq : (box36653_12_gram187_run0.bind (run row36653Orientation.signs 8 0x8064605265a0a68064804086a054a083a05264a0a360a285)) = box36653_12_gram187_run8 := by decide +kernel

private def box36653_12_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram187_run8.bind (run row36653Orientation.signs 4 0x8064605265a0a680))).map Grid.toRows)
private def box36653_12_gram187_run16 : Option (Grid 11) := box36653_12_gram187_run16Rows.map Grid.ofRows
private theorem box36653_12_gram187_run16_eq : (box36653_12_gram187_run8.bind (run row36653Orientation.signs 4 0x8064605265a0a680)) = box36653_12_gram187_run16 := by decide +kernel

private theorem box36653_12_gram187_run : box36653_12_gram186_left.bind (run row36653Orientation.signs 20 0x8064605265a0a68064804086a054a083a05264a0a360a285a083a052a3608210a285a08381508210) = box36653_12_gram187_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x8064605265a0a68064804086a054a083a05264a0a360a285a083a052a3608210a285a08381508210 box36653_12_gram187_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x8064605265a0a68064804086a054a083a05264a0a360a285 box36653_12_gram187_run8_eq (box36653_12_gram187_run16_eq))

def box36653_12_gram187 : Tree 11 := .close 20 0x8064605265a0a68064804086a054a083a05264a0a360a285a083a052a3608210a285a08381508210
private theorem box36653_12_gram187_checked : box36653_12_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram186_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram187_run (by decide +kernel)

private def box36653_12_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram186_right.bind (run row36653Orientation.signs 8 0xa450a083a3605410408664a0a680a054a052a2858210))).map Grid.toRows)
private def box36653_12_gram188_run0 : Option (Grid 11) := box36653_12_gram188_run0Rows.map Grid.ofRows
private theorem box36653_12_gram188_run0_eq : (box36653_12_gram186_right.bind (run row36653Orientation.signs 8 0xa450a083a3605410408664a0a680a054a052a2858210)) = box36653_12_gram188_run0 := by decide +kernel

private def box36653_12_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram188_run0.bind (run row36653Orientation.signs 3 0xa450a083a360))).map Grid.toRows)
private def box36653_12_gram188_run8 : Option (Grid 11) := box36653_12_gram188_run8Rows.map Grid.ofRows
private theorem box36653_12_gram188_run8_eq : (box36653_12_gram188_run0.bind (run row36653Orientation.signs 3 0xa450a083a360)) = box36653_12_gram188_run8 := by decide +kernel

private theorem box36653_12_gram188_run : box36653_12_gram186_right.bind (run row36653Orientation.signs 11 0xa450a083a3605410408664a0a680a054a052a2858210) = box36653_12_gram188_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa450a083a3605410408664a0a680a054a052a2858210 box36653_12_gram188_run0_eq (box36653_12_gram188_run8_eq)

def box36653_12_gram188 : Tree 11 := .close 11 0xa450a083a3605410408664a0a680a054a052a2858210
private theorem box36653_12_gram188_checked : box36653_12_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram186_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram188_run (by decide +kernel)

def box36653_12_gram186 : Tree 11 := .split 9 0xa052a685a285652082106052405181502150 0 8 (75534551577465) box36653_12_gram187 box36653_12_gram188
private theorem box36653_12_gram186_checked : box36653_12_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram180_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram186_run box36653_12_gram186_left_eq box36653_12_gram186_right_eq box36653_12_gram187_checked box36653_12_gram188_checked

def box36653_12_gram180 : Tree 11 := .split 6 0x3260a685a154605265a854a8 0 5 (125243122861795) box36653_12_gram181 box36653_12_gram186
private theorem box36653_12_gram180_checked : box36653_12_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram179_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram180_run box36653_12_gram180_left_eq box36653_12_gram180_right_eq box36653_12_gram181_checked box36653_12_gram186_checked

private theorem box36653_12_gram189_run : box36653_12_gram179_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram179_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram179_right

private def box36653_12_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram179_right 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram189_left : Option (Grid 11) := box36653_12_gram189_leftRows.map Grid.ofRows
private theorem box36653_12_gram189_left_eq : splitChild? row36653Orientation.signs box36653_12_gram179_right 0 0 0 5 (125243122861795) false = box36653_12_gram189_left := by decide +kernel

private def box36653_12_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram179_right 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram189_right : Option (Grid 11) := box36653_12_gram189_rightRows.map Grid.ofRows
private theorem box36653_12_gram189_right_eq : splitChild? row36653Orientation.signs box36653_12_gram179_right 0 0 0 5 (125243122861795) true = box36653_12_gram189_right := by decide +kernel

private def box36653_12_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram189_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram190_run0 : Option (Grid 11) := box36653_12_gram190_run0Rows.map Grid.ofRows
private theorem box36653_12_gram190_run0_eq : (box36653_12_gram189_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram190_run0 := by decide +kernel

private theorem box36653_12_gram190_run : box36653_12_gram189_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram190_run0 :=
  box36653_12_gram190_run0_eq

private def box36653_12_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram190_run0 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram190_left : Option (Grid 11) := box36653_12_gram190_leftRows.map Grid.ofRows
private theorem box36653_12_gram190_left_eq : splitChild? row36653Orientation.signs box36653_12_gram190_run0 0 0 0 8 (75534551577465) false = box36653_12_gram190_left := by decide +kernel

private def box36653_12_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram190_run0 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram190_right : Option (Grid 11) := box36653_12_gram190_rightRows.map Grid.ofRows
private theorem box36653_12_gram190_right_eq : splitChild? row36653Orientation.signs box36653_12_gram190_run0 0 0 0 8 (75534551577465) true = box36653_12_gram190_right := by decide +kernel

private def box36653_12_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram190_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_12_gram191_run0 : Option (Grid 11) := box36653_12_gram191_run0Rows.map Grid.ofRows
private theorem box36653_12_gram191_run0_eq : (box36653_12_gram190_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_12_gram191_run0 := by decide +kernel

private theorem box36653_12_gram191_run : box36653_12_gram190_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_12_gram191_run0 :=
  box36653_12_gram191_run0_eq

private def box36653_12_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram191_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram191_left : Option (Grid 11) := box36653_12_gram191_leftRows.map Grid.ofRows
private theorem box36653_12_gram191_left_eq : splitChild? row36653Orientation.signs box36653_12_gram191_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram191_left := by decide +kernel

private def box36653_12_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram191_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram191_right : Option (Grid 11) := box36653_12_gram191_rightRows.map Grid.ofRows
private theorem box36653_12_gram191_right_eq : splitChild? row36653Orientation.signs box36653_12_gram191_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram191_right := by decide +kernel

private def box36653_12_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram191_left.bind (run row36653Orientation.signs 6 0x80a5a083a380a085a052a285))).map Grid.toRows)
private def box36653_12_gram192_run0 : Option (Grid 11) := box36653_12_gram192_run0Rows.map Grid.ofRows
private theorem box36653_12_gram192_run0_eq : (box36653_12_gram191_left.bind (run row36653Orientation.signs 6 0x80a5a083a380a085a052a285)) = box36653_12_gram192_run0 := by decide +kernel

private theorem box36653_12_gram192_run : box36653_12_gram191_left.bind (run row36653Orientation.signs 6 0x80a5a083a380a085a052a285) = box36653_12_gram192_run0 :=
  box36653_12_gram192_run0_eq

def box36653_12_gram192 : Tree 11 := .close 6 0x80a5a083a380a085a052a285
private theorem box36653_12_gram192_checked : box36653_12_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram191_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram192_run (by decide +kernel)

private def box36653_12_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram191_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_12_gram193_run0 : Option (Grid 11) := box36653_12_gram193_run0Rows.map Grid.ofRows
private theorem box36653_12_gram193_run0_eq : (box36653_12_gram191_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250)) = box36653_12_gram193_run0 := by decide +kernel

private theorem box36653_12_gram193_run : box36653_12_gram191_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250) = box36653_12_gram193_run0 :=
  box36653_12_gram193_run0_eq

def box36653_12_gram193 : Tree 11 := .close 8 0x80a5a083a350a085a052a28553808250
private theorem box36653_12_gram193_checked : box36653_12_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram191_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram193_run (by decide +kernel)

def box36653_12_gram191 : Tree 11 := .split 3 0x531031808150 5 8 (-125243122861796) box36653_12_gram192 box36653_12_gram193
private theorem box36653_12_gram191_checked : box36653_12_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram190_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram191_run box36653_12_gram191_left_eq box36653_12_gram191_right_eq box36653_12_gram192_checked box36653_12_gram193_checked

private def box36653_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram190_right.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_12_gram194_run0 : Option (Grid 11) := box36653_12_gram194_run0Rows.map Grid.ofRows
private theorem box36653_12_gram194_run0_eq : (box36653_12_gram190_right.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_12_gram194_run0 := by decide +kernel

private theorem box36653_12_gram194_run : box36653_12_gram190_right.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_12_gram194_run0 :=
  box36653_12_gram194_run0_eq

private def box36653_12_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram194_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram194_left : Option (Grid 11) := box36653_12_gram194_leftRows.map Grid.ofRows
private theorem box36653_12_gram194_left_eq : splitChild? row36653Orientation.signs box36653_12_gram194_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram194_left := by decide +kernel

private def box36653_12_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram194_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram194_right : Option (Grid 11) := box36653_12_gram194_rightRows.map Grid.ofRows
private theorem box36653_12_gram194_right_eq : splitChild? row36653Orientation.signs box36653_12_gram194_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram194_right := by decide +kernel

private def box36653_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram194_left.bind (run row36653Orientation.signs 7 0x3260a285a085a0528210a2858150))).map Grid.toRows)
private def box36653_12_gram195_run0 : Option (Grid 11) := box36653_12_gram195_run0Rows.map Grid.ofRows
private theorem box36653_12_gram195_run0_eq : (box36653_12_gram194_left.bind (run row36653Orientation.signs 7 0x3260a285a085a0528210a2858150)) = box36653_12_gram195_run0 := by decide +kernel

private theorem box36653_12_gram195_run : box36653_12_gram194_left.bind (run row36653Orientation.signs 7 0x3260a285a085a0528210a2858150) = box36653_12_gram195_run0 :=
  box36653_12_gram195_run0_eq

private def box36653_12_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram195_run0 0 0 0 5 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram195_left : Option (Grid 11) := box36653_12_gram195_leftRows.map Grid.ofRows
private theorem box36653_12_gram195_left_eq : splitChild? row36653Orientation.signs box36653_12_gram195_run0 0 0 0 5 (112815980040712) false = box36653_12_gram195_left := by decide +kernel

private def box36653_12_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram195_run0 0 0 0 5 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram195_right : Option (Grid 11) := box36653_12_gram195_rightRows.map Grid.ofRows
private theorem box36653_12_gram195_right_eq : splitChild? row36653Orientation.signs box36653_12_gram195_run0 0 0 0 5 (112815980040712) true = box36653_12_gram195_right := by decide +kernel

private def box36653_12_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram195_left.bind (run row36653Orientation.signs 7 0xa085a083a321a180318081502150))).map Grid.toRows)
private def box36653_12_gram196_run0 : Option (Grid 11) := box36653_12_gram196_run0Rows.map Grid.ofRows
private theorem box36653_12_gram196_run0_eq : (box36653_12_gram195_left.bind (run row36653Orientation.signs 7 0xa085a083a321a180318081502150)) = box36653_12_gram196_run0 := by decide +kernel

private theorem box36653_12_gram196_run : box36653_12_gram195_left.bind (run row36653Orientation.signs 7 0xa085a083a321a180318081502150) = box36653_12_gram196_run0 :=
  box36653_12_gram196_run0_eq

def box36653_12_gram196 : Tree 11 := .close 7 0xa085a083a321a180318081502150
private theorem box36653_12_gram196_checked : box36653_12_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram195_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram196_run (by decide +kernel)

private def box36653_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram195_right.bind (run row36653Orientation.signs 7 0x80a5a083a321a180318081502150))).map Grid.toRows)
private def box36653_12_gram197_run0 : Option (Grid 11) := box36653_12_gram197_run0Rows.map Grid.ofRows
private theorem box36653_12_gram197_run0_eq : (box36653_12_gram195_right.bind (run row36653Orientation.signs 7 0x80a5a083a321a180318081502150)) = box36653_12_gram197_run0 := by decide +kernel

private theorem box36653_12_gram197_run : box36653_12_gram195_right.bind (run row36653Orientation.signs 7 0x80a5a083a321a180318081502150) = box36653_12_gram197_run0 :=
  box36653_12_gram197_run0_eq

def box36653_12_gram197 : Tree 11 := .close 7 0x80a5a083a321a180318081502150
private theorem box36653_12_gram197_checked : box36653_12_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram195_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram197_run (by decide +kernel)

def box36653_12_gram195 : Tree 11 := .split 7 0x3260a285a085a0528210a2858150 0 5 (112815980040712) box36653_12_gram196 box36653_12_gram197
private theorem box36653_12_gram195_checked : box36653_12_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram194_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram195_run box36653_12_gram195_left_eq box36653_12_gram195_right_eq box36653_12_gram196_checked box36653_12_gram197_checked

private def box36653_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram194_right.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_12_gram198_run0 : Option (Grid 11) := box36653_12_gram198_run0Rows.map Grid.ofRows
private theorem box36653_12_gram198_run0_eq : (box36653_12_gram194_right.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150)) = box36653_12_gram198_run0 := by decide +kernel

private def box36653_12_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram198_run0.bind (run row36653Orientation.signs 2 0xa083a350))).map Grid.toRows)
private def box36653_12_gram198_run8 : Option (Grid 11) := box36653_12_gram198_run8Rows.map Grid.ofRows
private theorem box36653_12_gram198_run8_eq : (box36653_12_gram198_run0.bind (run row36653Orientation.signs 2 0xa083a350)) = box36653_12_gram198_run8 := by decide +kernel

private theorem box36653_12_gram198_run : box36653_12_gram194_right.bind (run row36653Orientation.signs 10 0xa083a350a085a05253805310a285318082508150) = box36653_12_gram198_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a350a085a05253805310a285318082508150 box36653_12_gram198_run0_eq (box36653_12_gram198_run8_eq)

def box36653_12_gram198 : Tree 11 := .close 10 0xa083a350a085a05253805310a285318082508150
private theorem box36653_12_gram198_checked : box36653_12_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram194_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram198_run (by decide +kernel)

def box36653_12_gram194 : Tree 11 := .split 3 0x8210a0838150 5 8 (-125243122861796) box36653_12_gram195 box36653_12_gram198
private theorem box36653_12_gram194_checked : box36653_12_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram190_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram194_run box36653_12_gram194_left_eq box36653_12_gram194_right_eq box36653_12_gram195_checked box36653_12_gram198_checked

def box36653_12_gram190 : Tree 11 := .split 1 0x2150 0 8 (75534551577465) box36653_12_gram191 box36653_12_gram194
private theorem box36653_12_gram190_checked : box36653_12_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram189_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram190_run box36653_12_gram190_left_eq box36653_12_gram190_right_eq box36653_12_gram191_checked box36653_12_gram194_checked

private theorem box36653_12_gram199_run : box36653_12_gram189_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram189_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram189_right

private def box36653_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram189_right 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram199_left : Option (Grid 11) := box36653_12_gram199_leftRows.map Grid.ofRows
private theorem box36653_12_gram199_left_eq : splitChild? row36653Orientation.signs box36653_12_gram189_right 0 0 0 8 (75534551577465) false = box36653_12_gram199_left := by decide +kernel

private def box36653_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram189_right 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram199_right : Option (Grid 11) := box36653_12_gram199_rightRows.map Grid.ofRows
private theorem box36653_12_gram199_right_eq : splitChild? row36653Orientation.signs box36653_12_gram189_right 0 0 0 8 (75534551577465) true = box36653_12_gram199_right := by decide +kernel

private def box36653_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram199_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_12_gram200_run0 : Option (Grid 11) := box36653_12_gram200_run0Rows.map Grid.ofRows
private theorem box36653_12_gram200_run0_eq : (box36653_12_gram199_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_12_gram200_run0 := by decide +kernel

private theorem box36653_12_gram200_run : box36653_12_gram199_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_12_gram200_run0 :=
  box36653_12_gram200_run0_eq

private def box36653_12_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram200_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram200_left : Option (Grid 11) := box36653_12_gram200_leftRows.map Grid.ofRows
private theorem box36653_12_gram200_left_eq : splitChild? row36653Orientation.signs box36653_12_gram200_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram200_left := by decide +kernel

private def box36653_12_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram200_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram200_right : Option (Grid 11) := box36653_12_gram200_rightRows.map Grid.ofRows
private theorem box36653_12_gram200_right_eq : splitChild? row36653Orientation.signs box36653_12_gram200_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram200_right := by decide +kernel

private def box36653_12_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram200_left.bind (run row36653Orientation.signs 3 0xa05265a8a285))).map Grid.toRows)
private def box36653_12_gram201_run0 : Option (Grid 11) := box36653_12_gram201_run0Rows.map Grid.ofRows
private theorem box36653_12_gram201_run0_eq : (box36653_12_gram200_left.bind (run row36653Orientation.signs 3 0xa05265a8a285)) = box36653_12_gram201_run0 := by decide +kernel

private theorem box36653_12_gram201_run : box36653_12_gram200_left.bind (run row36653Orientation.signs 3 0xa05265a8a285) = box36653_12_gram201_run0 :=
  box36653_12_gram201_run0_eq

private def box36653_12_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram201_run0 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram201_left : Option (Grid 11) := box36653_12_gram201_leftRows.map Grid.ofRows
private theorem box36653_12_gram201_left_eq : splitChild? row36653Orientation.signs box36653_12_gram201_run0 0 0 0 5 (137670265682877) false = box36653_12_gram201_left := by decide +kernel

private def box36653_12_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram201_run0 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram201_right : Option (Grid 11) := box36653_12_gram201_rightRows.map Grid.ofRows
private theorem box36653_12_gram201_right_eq : splitChild? row36653Orientation.signs box36653_12_gram201_run0 0 0 0 5 (137670265682877) true = box36653_12_gram201_right := by decide +kernel

private def box36653_12_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram201_left.bind (run row36653Orientation.signs 8 0x80a5a083a321a1803210a085a052318081502150))).map Grid.toRows)
private def box36653_12_gram202_run0 : Option (Grid 11) := box36653_12_gram202_run0Rows.map Grid.ofRows
private theorem box36653_12_gram202_run0_eq : (box36653_12_gram201_left.bind (run row36653Orientation.signs 8 0x80a5a083a321a1803210a085a052318081502150)) = box36653_12_gram202_run0 := by decide +kernel

private def box36653_12_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram202_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_12_gram202_run8 : Option (Grid 11) := box36653_12_gram202_run8Rows.map Grid.ofRows
private theorem box36653_12_gram202_run8_eq : (box36653_12_gram202_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_12_gram202_run8 := by decide +kernel

private theorem box36653_12_gram202_run : box36653_12_gram201_left.bind (run row36653Orientation.signs 10 0x80a5a083a321a1803210a085a052318081502150) = box36653_12_gram202_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a321a1803210a085a052318081502150 box36653_12_gram202_run0_eq (box36653_12_gram202_run8_eq)

def box36653_12_gram202 : Tree 11 := .close 10 0x80a5a083a321a1803210a085a052318081502150
private theorem box36653_12_gram202_checked : box36653_12_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram201_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram202_run (by decide +kernel)

private def box36653_12_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram201_right.bind (run row36653Orientation.signs 8 0x8160814061406430431040866184605264a065106184a052605264a06510a685a2856184658264a061208210a6856582605240513180825081502150))).map Grid.toRows)
private def box36653_12_gram203_run0 : Option (Grid 11) := box36653_12_gram203_run0Rows.map Grid.ofRows
private theorem box36653_12_gram203_run0_eq : (box36653_12_gram201_right.bind (run row36653Orientation.signs 8 0x8160814061406430431040866184605264a065106184a052605264a06510a685a2856184658264a061208210a6856582605240513180825081502150)) = box36653_12_gram203_run0 := by decide +kernel

private def box36653_12_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram203_run0.bind (run row36653Orientation.signs 8 0x8160814061406430431040866184605264a065106184a052605264a06510a685a2856184658264a061208210))).map Grid.toRows)
private def box36653_12_gram203_run8 : Option (Grid 11) := box36653_12_gram203_run8Rows.map Grid.ofRows
private theorem box36653_12_gram203_run8_eq : (box36653_12_gram203_run0.bind (run row36653Orientation.signs 8 0x8160814061406430431040866184605264a065106184a052605264a06510a685a2856184658264a061208210)) = box36653_12_gram203_run8 := by decide +kernel

private def box36653_12_gram203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram203_run8.bind (run row36653Orientation.signs 8 0x8160814061406430431040866184605264a065106184a052605264a0))).map Grid.toRows)
private def box36653_12_gram203_run16 : Option (Grid 11) := box36653_12_gram203_run16Rows.map Grid.ofRows
private theorem box36653_12_gram203_run16_eq : (box36653_12_gram203_run8.bind (run row36653Orientation.signs 8 0x8160814061406430431040866184605264a065106184a052605264a0)) = box36653_12_gram203_run16 := by decide +kernel

private def box36653_12_gram203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram203_run16.bind (run row36653Orientation.signs 6 0x816081406140643043104086))).map Grid.toRows)
private def box36653_12_gram203_run24 : Option (Grid 11) := box36653_12_gram203_run24Rows.map Grid.ofRows
private theorem box36653_12_gram203_run24_eq : (box36653_12_gram203_run16.bind (run row36653Orientation.signs 6 0x816081406140643043104086)) = box36653_12_gram203_run24 := by decide +kernel

private theorem box36653_12_gram203_run : box36653_12_gram201_right.bind (run row36653Orientation.signs 30 0x8160814061406430431040866184605264a065106184a052605264a06510a685a2856184658264a061208210a6856582605240513180825081502150) = box36653_12_gram203_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x8160814061406430431040866184605264a065106184a052605264a06510a685a2856184658264a061208210a6856582605240513180825081502150 box36653_12_gram203_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x8160814061406430431040866184605264a065106184a052605264a06510a685a2856184658264a061208210 box36653_12_gram203_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x8160814061406430431040866184605264a065106184a052605264a0 box36653_12_gram203_run16_eq (box36653_12_gram203_run24_eq)))

def box36653_12_gram203 : Tree 11 := .close 30 0x8160814061406430431040866184605264a065106184a052605264a06510a685a2856184658264a061208210a6856582605240513180825081502150
private theorem box36653_12_gram203_checked : box36653_12_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram201_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram203_run (by decide +kernel)

def box36653_12_gram201 : Tree 11 := .split 3 0xa05265a8a285 0 5 (137670265682877) box36653_12_gram202 box36653_12_gram203
private theorem box36653_12_gram201_checked : box36653_12_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram200_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram201_run box36653_12_gram201_left_eq box36653_12_gram201_right_eq box36653_12_gram202_checked box36653_12_gram203_checked

private def box36653_12_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram200_right.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_12_gram204_run0 : Option (Grid 11) := box36653_12_gram204_run0Rows.map Grid.ofRows
private theorem box36653_12_gram204_run0_eq : (box36653_12_gram200_right.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150)) = box36653_12_gram204_run0 := by decide +kernel

private def box36653_12_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram204_run0.bind (run row36653Orientation.signs 2 0xa083a350))).map Grid.toRows)
private def box36653_12_gram204_run8 : Option (Grid 11) := box36653_12_gram204_run8Rows.map Grid.ofRows
private theorem box36653_12_gram204_run8_eq : (box36653_12_gram204_run0.bind (run row36653Orientation.signs 2 0xa083a350)) = box36653_12_gram204_run8 := by decide +kernel

private theorem box36653_12_gram204_run : box36653_12_gram200_right.bind (run row36653Orientation.signs 10 0xa083a350a085a05253805310a285318082508150) = box36653_12_gram204_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a350a085a05253805310a285318082508150 box36653_12_gram204_run0_eq (box36653_12_gram204_run8_eq)

private def box36653_12_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram204_run8 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram204_left : Option (Grid 11) := box36653_12_gram204_leftRows.map Grid.ofRows
private theorem box36653_12_gram204_left_eq : splitChild? row36653Orientation.signs box36653_12_gram204_run8 0 0 0 5 (137670265682877) false = box36653_12_gram204_left := by decide +kernel

private def box36653_12_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram204_run8 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram204_right : Option (Grid 11) := box36653_12_gram204_rightRows.map Grid.ofRows
private theorem box36653_12_gram204_right_eq : splitChild? row36653Orientation.signs box36653_12_gram204_run8 0 0 0 5 (137670265682877) true = box36653_12_gram204_right := by decide +kernel

private def box36653_12_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram204_left.bind (run row36653Orientation.signs 6 0xa085a08385a0a350a0855380))).map Grid.toRows)
private def box36653_12_gram205_run0 : Option (Grid 11) := box36653_12_gram205_run0Rows.map Grid.ofRows
private theorem box36653_12_gram205_run0_eq : (box36653_12_gram204_left.bind (run row36653Orientation.signs 6 0xa085a08385a0a350a0855380)) = box36653_12_gram205_run0 := by decide +kernel

private theorem box36653_12_gram205_run : box36653_12_gram204_left.bind (run row36653Orientation.signs 6 0xa085a08385a0a350a0855380) = box36653_12_gram205_run0 :=
  box36653_12_gram205_run0_eq

def box36653_12_gram205 : Tree 11 := .close 6 0xa085a08385a0a350a0855380
private theorem box36653_12_gram205_checked : box36653_12_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram204_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram205_run (by decide +kernel)

private def box36653_12_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram204_right.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_12_gram206_run0 : Option (Grid 11) := box36653_12_gram206_run0Rows.map Grid.ofRows
private theorem box36653_12_gram206_run0_eq : (box36653_12_gram204_right.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_12_gram206_run0 := by decide +kernel

private theorem box36653_12_gram206_run : box36653_12_gram204_right.bind (run row36653Orientation.signs 3 0x80a5a083a350) = box36653_12_gram206_run0 :=
  box36653_12_gram206_run0_eq

def box36653_12_gram206 : Tree 11 := .close 3 0x80a5a083a350
private theorem box36653_12_gram206_checked : box36653_12_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram204_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram206_run (by decide +kernel)

def box36653_12_gram204 : Tree 11 := .split 10 0xa083a350a085a05253805310a285318082508150 0 5 (137670265682877) box36653_12_gram205 box36653_12_gram206
private theorem box36653_12_gram204_checked : box36653_12_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram200_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram204_run box36653_12_gram204_left_eq box36653_12_gram204_right_eq box36653_12_gram205_checked box36653_12_gram206_checked

def box36653_12_gram200 : Tree 11 := .split 1 0xa083 5 8 (-125243122861796) box36653_12_gram201 box36653_12_gram204
private theorem box36653_12_gram200_checked : box36653_12_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram199_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram200_run box36653_12_gram200_left_eq box36653_12_gram200_right_eq box36653_12_gram201_checked box36653_12_gram204_checked

private theorem box36653_12_gram207_run : box36653_12_gram199_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram199_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram199_right

private def box36653_12_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram199_right 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram207_left : Option (Grid 11) := box36653_12_gram207_leftRows.map Grid.ofRows
private theorem box36653_12_gram207_left_eq : splitChild? row36653Orientation.signs box36653_12_gram199_right 0 0 5 8 (-125243122861796) false = box36653_12_gram207_left := by decide +kernel

private def box36653_12_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram199_right 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram207_right : Option (Grid 11) := box36653_12_gram207_rightRows.map Grid.ofRows
private theorem box36653_12_gram207_right_eq : splitChild? row36653Orientation.signs box36653_12_gram199_right 0 0 5 8 (-125243122861796) true = box36653_12_gram207_right := by decide +kernel

private def box36653_12_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram207_left.bind (run row36653Orientation.signs 4 0xa052a285605265a8))).map Grid.toRows)
private def box36653_12_gram208_run0 : Option (Grid 11) := box36653_12_gram208_run0Rows.map Grid.ofRows
private theorem box36653_12_gram208_run0_eq : (box36653_12_gram207_left.bind (run row36653Orientation.signs 4 0xa052a285605265a8)) = box36653_12_gram208_run0 := by decide +kernel

private theorem box36653_12_gram208_run : box36653_12_gram207_left.bind (run row36653Orientation.signs 4 0xa052a285605265a8) = box36653_12_gram208_run0 :=
  box36653_12_gram208_run0_eq

private def box36653_12_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram208_run0 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram208_left : Option (Grid 11) := box36653_12_gram208_leftRows.map Grid.ofRows
private theorem box36653_12_gram208_left_eq : splitChild? row36653Orientation.signs box36653_12_gram208_run0 0 0 0 5 (137670265682877) false = box36653_12_gram208_left := by decide +kernel

private def box36653_12_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram208_run0 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram208_right : Option (Grid 11) := box36653_12_gram208_rightRows.map Grid.ofRows
private theorem box36653_12_gram208_right_eq : splitChild? row36653Orientation.signs box36653_12_gram208_run0 0 0 0 5 (137670265682877) true = box36653_12_gram208_right := by decide +kernel

private def box36653_12_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram208_left.bind (run row36653Orientation.signs 8 0xa083a360a083a321a180a085a052a685a285658282103210318081502150))).map Grid.toRows)
private def box36653_12_gram209_run0 : Option (Grid 11) := box36653_12_gram209_run0Rows.map Grid.ofRows
private theorem box36653_12_gram209_run0_eq : (box36653_12_gram208_left.bind (run row36653Orientation.signs 8 0xa083a360a083a321a180a085a052a685a285658282103210318081502150)) = box36653_12_gram209_run0 := by decide +kernel

private def box36653_12_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram209_run0.bind (run row36653Orientation.signs 7 0xa083a360a083a321a180a085a052))).map Grid.toRows)
private def box36653_12_gram209_run8 : Option (Grid 11) := box36653_12_gram209_run8Rows.map Grid.ofRows
private theorem box36653_12_gram209_run8_eq : (box36653_12_gram209_run0.bind (run row36653Orientation.signs 7 0xa083a360a083a321a180a085a052)) = box36653_12_gram209_run8 := by decide +kernel

private theorem box36653_12_gram209_run : box36653_12_gram208_left.bind (run row36653Orientation.signs 15 0xa083a360a083a321a180a085a052a685a285658282103210318081502150) = box36653_12_gram209_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa083a360a083a321a180a085a052a685a285658282103210318081502150 box36653_12_gram209_run0_eq (box36653_12_gram209_run8_eq)

def box36653_12_gram209 : Tree 11 := .close 15 0xa083a360a083a321a180a085a052a685a285658282103210318081502150
private theorem box36653_12_gram209_checked : box36653_12_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram208_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram209_run (by decide +kernel)

private def box36653_12_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram208_right.bind (run row36653Orientation.signs 8 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a34242504286a285a054a0524251643164a0548043803260612031208210a685a28540856184605240513180825081502150))).map Grid.toRows)
private def box36653_12_gram210_run0 : Option (Grid 11) := box36653_12_gram210_run0Rows.map Grid.ofRows
private theorem box36653_12_gram210_run0_eq : (box36653_12_gram208_right.bind (run row36653Orientation.signs 8 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a34242504286a285a054a0524251643164a0548043803260612031208210a685a28540856184605240513180825081502150)) = box36653_12_gram210_run0 := by decide +kernel

private def box36653_12_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram210_run0.bind (run row36653Orientation.signs 8 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a34242504286a285a054a0524251643164a0548043803260612031208210a685a285))).map Grid.toRows)
private def box36653_12_gram210_run8 : Option (Grid 11) := box36653_12_gram210_run8Rows.map Grid.ofRows
private theorem box36653_12_gram210_run8_eq : (box36653_12_gram210_run0.bind (run row36653Orientation.signs 8 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a34242504286a285a054a0524251643164a0548043803260612031208210a685a285)) = box36653_12_gram210_run8 := by decide +kernel

private def box36653_12_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram210_run8.bind (run row36653Orientation.signs 8 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a34242504286a285a054a0524251643164a0))).map Grid.toRows)
private def box36653_12_gram210_run16 : Option (Grid 11) := box36653_12_gram210_run16Rows.map Grid.ofRows
private theorem box36653_12_gram210_run16_eq : (box36653_12_gram210_run8.bind (run row36653Orientation.signs 8 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a34242504286a285a054a0524251643164a0)) = box36653_12_gram210_run16 := by decide +kernel

private def box36653_12_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram210_run16.bind (run row36653Orientation.signs 8 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a342))).map Grid.toRows)
private def box36653_12_gram210_run24 : Option (Grid 11) := box36653_12_gram210_run24Rows.map Grid.ofRows
private theorem box36653_12_gram210_run24_eq : (box36653_12_gram210_run16.bind (run row36653Orientation.signs 8 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a342)) = box36653_12_gram210_run24 := by decide +kernel

private def box36653_12_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram210_run24.bind (run row36653Orientation.signs 7 0xa4505410408680a5a085a08340a2))).map Grid.toRows)
private def box36653_12_gram210_run32 : Option (Grid 11) := box36653_12_gram210_run32Rows.map Grid.ofRows
private theorem box36653_12_gram210_run32_eq : (box36653_12_gram210_run24.bind (run row36653Orientation.signs 7 0xa4505410408680a5a085a08340a2)) = box36653_12_gram210_run32 := by decide +kernel

private theorem box36653_12_gram210_run : box36653_12_gram208_right.bind (run row36653Orientation.signs 39 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a34242504286a285a054a0524251643164a0548043803260612031208210a685a28540856184605240513180825081502150) = box36653_12_gram210_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a34242504286a285a054a0524251643164a0548043803260612031208210a685a28540856184605240513180825081502150 box36653_12_gram210_run0_eq (run_from_eq row36653Orientation.signs 8 23 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a34242504286a285a054a0524251643164a0548043803260612031208210a685a285 box36653_12_gram210_run8_eq (run_from_eq row36653Orientation.signs 8 15 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a34242504286a285a054a0524251643164a0 box36653_12_gram210_run16_eq (run_from_eq row36653Orientation.signs 8 7 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a342 box36653_12_gram210_run24_eq (box36653_12_gram210_run32_eq))))

def box36653_12_gram210 : Tree 11 := .close 39 0xa4505410408680a5a085a08340a2a05164a042a0a360a250a120a083a34242504286a285a054a0524251643164a0548043803260612031208210a685a28540856184605240513180825081502150
private theorem box36653_12_gram210_checked : box36653_12_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram208_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram210_run (by decide +kernel)

def box36653_12_gram208 : Tree 11 := .split 4 0xa052a285605265a8 0 5 (137670265682877) box36653_12_gram209 box36653_12_gram210
private theorem box36653_12_gram208_checked : box36653_12_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram207_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram208_run box36653_12_gram208_left_eq box36653_12_gram208_right_eq box36653_12_gram209_checked box36653_12_gram210_checked

private def box36653_12_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram207_right.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_12_gram211_run0 : Option (Grid 11) := box36653_12_gram211_run0Rows.map Grid.ofRows
private theorem box36653_12_gram211_run0_eq : (box36653_12_gram207_right.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_12_gram211_run0 := by decide +kernel

private theorem box36653_12_gram211_run : box36653_12_gram207_right.bind (run row36653Orientation.signs 2 0x31808150) = box36653_12_gram211_run0 :=
  box36653_12_gram211_run0_eq

private def box36653_12_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram211_run0 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram211_left : Option (Grid 11) := box36653_12_gram211_leftRows.map Grid.ofRows
private theorem box36653_12_gram211_left_eq : splitChild? row36653Orientation.signs box36653_12_gram211_run0 0 0 0 5 (137670265682877) false = box36653_12_gram211_left := by decide +kernel

private def box36653_12_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram211_run0 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram211_right : Option (Grid 11) := box36653_12_gram211_rightRows.map Grid.ofRows
private theorem box36653_12_gram211_right_eq : splitChild? row36653Orientation.signs box36653_12_gram211_run0 0 0 0 5 (137670265682877) true = box36653_12_gram211_right := by decide +kernel

private def box36653_12_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram211_left.bind (run row36653Orientation.signs 8 0xa083a350a085a052a285538082505310))).map Grid.toRows)
private def box36653_12_gram212_run0 : Option (Grid 11) := box36653_12_gram212_run0Rows.map Grid.ofRows
private theorem box36653_12_gram212_run0_eq : (box36653_12_gram211_left.bind (run row36653Orientation.signs 8 0xa083a350a085a052a285538082505310)) = box36653_12_gram212_run0 := by decide +kernel

private theorem box36653_12_gram212_run : box36653_12_gram211_left.bind (run row36653Orientation.signs 8 0xa083a350a085a052a285538082505310) = box36653_12_gram212_run0 :=
  box36653_12_gram212_run0_eq

def box36653_12_gram212 : Tree 11 := .close 8 0xa083a350a085a052a285538082505310
private theorem box36653_12_gram212_checked : box36653_12_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram211_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram212_run (by decide +kernel)

private def box36653_12_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram211_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_12_gram213_run0 : Option (Grid 11) := box36653_12_gram213_run0Rows.map Grid.ofRows
private theorem box36653_12_gram213_run0_eq : (box36653_12_gram211_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_12_gram213_run0 := by decide +kernel

private def box36653_12_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram213_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_12_gram213_run8 : Option (Grid 11) := box36653_12_gram213_run8Rows.map Grid.ofRows
private theorem box36653_12_gram213_run8_eq : (box36653_12_gram213_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_12_gram213_run8 := by decide +kernel

private theorem box36653_12_gram213_run : box36653_12_gram211_right.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_12_gram213_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_12_gram213_run0_eq (box36653_12_gram213_run8_eq)

def box36653_12_gram213 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_12_gram213_checked : box36653_12_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram211_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram213_run (by decide +kernel)

def box36653_12_gram211 : Tree 11 := .split 2 0x31808150 0 5 (137670265682877) box36653_12_gram212 box36653_12_gram213
private theorem box36653_12_gram211_checked : box36653_12_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram207_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram211_run box36653_12_gram211_left_eq box36653_12_gram211_right_eq box36653_12_gram212_checked box36653_12_gram213_checked

def box36653_12_gram207 : Tree 11 := .split 0 0x0 5 8 (-125243122861796) box36653_12_gram208 box36653_12_gram211
private theorem box36653_12_gram207_checked : box36653_12_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram199_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram207_run box36653_12_gram207_left_eq box36653_12_gram207_right_eq box36653_12_gram208_checked box36653_12_gram211_checked

def box36653_12_gram199 : Tree 11 := .split 0 0x0 0 8 (75534551577465) box36653_12_gram200 box36653_12_gram207
private theorem box36653_12_gram199_checked : box36653_12_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram189_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram199_run box36653_12_gram199_left_eq box36653_12_gram199_right_eq box36653_12_gram200_checked box36653_12_gram207_checked

def box36653_12_gram189 : Tree 11 := .split 0 0x0 0 5 (125243122861795) box36653_12_gram190 box36653_12_gram199
private theorem box36653_12_gram189_checked : box36653_12_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram179_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram189_run box36653_12_gram189_left_eq box36653_12_gram189_right_eq box36653_12_gram190_checked box36653_12_gram199_checked

def box36653_12_gram179 : Tree 11 := .split 1 0xa083 5 8 (-150097408503961) box36653_12_gram180 box36653_12_gram189
private theorem box36653_12_gram179_checked : box36653_12_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram163_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram179_run box36653_12_gram179_left_eq box36653_12_gram179_right_eq box36653_12_gram180_checked box36653_12_gram189_checked

def box36653_12_gram163 : Tree 11 := .split 1 0x2150 0 8 (50680265935300) box36653_12_gram164 box36653_12_gram179
theorem box36653_12_gram163_checked : box36653_12_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram162_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram163_run box36653_12_gram163_left_eq box36653_12_gram163_right_eq box36653_12_gram164_checked box36653_12_gram179_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
