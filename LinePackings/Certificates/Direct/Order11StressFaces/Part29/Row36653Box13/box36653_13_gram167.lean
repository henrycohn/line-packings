module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram166_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram167_run0 : Option (Grid 11) := box36653_13_gram167_run0Rows.map Grid.ofRows
private theorem box36653_13_gram167_run0_eq : (box36653_13_gram166_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram167_run0 := by decide +kernel

private theorem box36653_13_gram167_run : box36653_13_gram166_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram167_run0 :=
  box36653_13_gram167_run0_eq

private def box36653_13_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram167_run0 0 0 0 8 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram167_left : Option (Grid 11) := box36653_13_gram167_leftRows.map Grid.ofRows
private theorem box36653_13_gram167_left_eq : splitChild? row36653Orientation.signs box36653_13_gram167_run0 0 0 0 8 (51702171059239) false = box36653_13_gram167_left := by decide +kernel

private def box36653_13_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram167_run0 0 0 0 8 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram167_right : Option (Grid 11) := box36653_13_gram167_rightRows.map Grid.ofRows
private theorem box36653_13_gram167_right_eq : splitChild? row36653Orientation.signs box36653_13_gram167_run0 0 0 0 8 (51702171059239) true = box36653_13_gram167_right := by decide +kernel

private def box36653_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram167_left.bind (run row36653Orientation.signs 2 0xa0833180))).map Grid.toRows)
private def box36653_13_gram168_run0 : Option (Grid 11) := box36653_13_gram168_run0Rows.map Grid.ofRows
private theorem box36653_13_gram168_run0_eq : (box36653_13_gram167_left.bind (run row36653Orientation.signs 2 0xa0833180)) = box36653_13_gram168_run0 := by decide +kernel

private theorem box36653_13_gram168_run : box36653_13_gram167_left.bind (run row36653Orientation.signs 2 0xa0833180) = box36653_13_gram168_run0 :=
  box36653_13_gram168_run0_eq

private def box36653_13_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram168_run0 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram168_left : Option (Grid 11) := box36653_13_gram168_leftRows.map Grid.ofRows
private theorem box36653_13_gram168_left_eq : splitChild? row36653Orientation.signs box36653_13_gram168_run0 0 0 5 8 (-150724620255938) false = box36653_13_gram168_left := by decide +kernel

private def box36653_13_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram168_run0 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram168_right : Option (Grid 11) := box36653_13_gram168_rightRows.map Grid.ofRows
private theorem box36653_13_gram168_right_eq : splitChild? row36653Orientation.signs box36653_13_gram168_run0 0 0 5 8 (-150724620255938) true = box36653_13_gram168_right := by decide +kernel

private def box36653_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram168_left.bind (run row36653Orientation.signs 7 0xa052a685a2856052821065a881a5))).map Grid.toRows)
private def box36653_13_gram169_run0 : Option (Grid 11) := box36653_13_gram169_run0Rows.map Grid.ofRows
private theorem box36653_13_gram169_run0_eq : (box36653_13_gram168_left.bind (run row36653Orientation.signs 7 0xa052a685a2856052821065a881a5)) = box36653_13_gram169_run0 := by decide +kernel

private theorem box36653_13_gram169_run : box36653_13_gram168_left.bind (run row36653Orientation.signs 7 0xa052a685a2856052821065a881a5) = box36653_13_gram169_run0 :=
  box36653_13_gram169_run0_eq

private def box36653_13_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram169_run0 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram169_left : Option (Grid 11) := box36653_13_gram169_leftRows.map Grid.ofRows
private theorem box36653_13_gram169_left_eq : splitChild? row36653Orientation.signs box36653_13_gram169_run0 0 0 0 5 (125969007956762) false = box36653_13_gram169_left := by decide +kernel

private def box36653_13_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram169_run0 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram169_right : Option (Grid 11) := box36653_13_gram169_rightRows.map Grid.ofRows
private theorem box36653_13_gram169_right_eq : splitChild? row36653Orientation.signs box36653_13_gram169_run0 0 0 0 5 (125969007956762) true = box36653_13_gram169_right := by decide +kernel

private def box36653_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram169_left.bind (run row36653Orientation.signs 8 0x653265a0325053a8a063a680a360a0545410408664a242104286408664a0a68082103210a05240815360815021505310))).map Grid.toRows)
private def box36653_13_gram170_run0 : Option (Grid 11) := box36653_13_gram170_run0Rows.map Grid.ofRows
private theorem box36653_13_gram170_run0_eq : (box36653_13_gram169_left.bind (run row36653Orientation.signs 8 0x653265a0325053a8a063a680a360a0545410408664a242104286408664a0a68082103210a05240815360815021505310)) = box36653_13_gram170_run0 := by decide +kernel

private def box36653_13_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram170_run0.bind (run row36653Orientation.signs 8 0x653265a0325053a8a063a680a360a0545410408664a242104286408664a0a680))).map Grid.toRows)
private def box36653_13_gram170_run8 : Option (Grid 11) := box36653_13_gram170_run8Rows.map Grid.ofRows
private theorem box36653_13_gram170_run8_eq : (box36653_13_gram170_run0.bind (run row36653Orientation.signs 8 0x653265a0325053a8a063a680a360a0545410408664a242104286408664a0a680)) = box36653_13_gram170_run8 := by decide +kernel

private def box36653_13_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram170_run8.bind (run row36653Orientation.signs 8 0x653265a0325053a8a063a680a360a054))).map Grid.toRows)
private def box36653_13_gram170_run16 : Option (Grid 11) := box36653_13_gram170_run16Rows.map Grid.ofRows
private theorem box36653_13_gram170_run16_eq : (box36653_13_gram170_run8.bind (run row36653Orientation.signs 8 0x653265a0325053a8a063a680a360a054)) = box36653_13_gram170_run16 := by decide +kernel

private theorem box36653_13_gram170_run : box36653_13_gram169_left.bind (run row36653Orientation.signs 24 0x653265a0325053a8a063a680a360a0545410408664a242104286408664a0a68082103210a05240815360815021505310) = box36653_13_gram170_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x653265a0325053a8a063a680a360a0545410408664a242104286408664a0a68082103210a05240815360815021505310 box36653_13_gram170_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x653265a0325053a8a063a680a360a0545410408664a242104286408664a0a680 box36653_13_gram170_run8_eq (box36653_13_gram170_run16_eq))

def box36653_13_gram170 : Tree 11 := .close 24 0x653265a0325053a8a063a680a360a0545410408664a242104286408664a0a68082103210a05240815360815021505310
private theorem box36653_13_gram170_checked : box36653_13_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram169_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram170_run (by decide +kernel)

private def box36653_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram169_right.bind (run row36653Orientation.signs 8 0xa064a063605265a064a0a6806084a054a063a3605410408664a0a68060524051))).map Grid.toRows)
private def box36653_13_gram171_run0 : Option (Grid 11) := box36653_13_gram171_run0Rows.map Grid.ofRows
private theorem box36653_13_gram171_run0_eq : (box36653_13_gram169_right.bind (run row36653Orientation.signs 8 0xa064a063605265a064a0a6806084a054a063a3605410408664a0a68060524051)) = box36653_13_gram171_run0 := by decide +kernel

private def box36653_13_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram171_run0.bind (run row36653Orientation.signs 8 0xa064a063605265a064a0a6806084a054))).map Grid.toRows)
private def box36653_13_gram171_run8 : Option (Grid 11) := box36653_13_gram171_run8Rows.map Grid.ofRows
private theorem box36653_13_gram171_run8_eq : (box36653_13_gram171_run0.bind (run row36653Orientation.signs 8 0xa064a063605265a064a0a6806084a054)) = box36653_13_gram171_run8 := by decide +kernel

private theorem box36653_13_gram171_run : box36653_13_gram169_right.bind (run row36653Orientation.signs 16 0xa064a063605265a064a0a6806084a054a063a3605410408664a0a68060524051) = box36653_13_gram171_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa064a063605265a064a0a6806084a054a063a3605410408664a0a68060524051 box36653_13_gram171_run0_eq (box36653_13_gram171_run8_eq)

def box36653_13_gram171 : Tree 11 := .close 16 0xa064a063605265a064a0a6806084a054a063a3605410408664a0a68060524051
private theorem box36653_13_gram171_checked : box36653_13_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram169_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram171_run (by decide +kernel)

def box36653_13_gram169 : Tree 11 := .split 7 0xa052a685a2856052821065a881a5 0 5 (125969007956762) box36653_13_gram170 box36653_13_gram171
private theorem box36653_13_gram169_checked : box36653_13_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram168_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram169_run box36653_13_gram169_left_eq box36653_13_gram169_right_eq box36653_13_gram170_checked box36653_13_gram171_checked

private def box36653_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram168_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_13_gram172_run0 : Option (Grid 11) := box36653_13_gram172_run0Rows.map Grid.ofRows
private theorem box36653_13_gram172_run0_eq : (box36653_13_gram168_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_13_gram172_run0 := by decide +kernel

private theorem box36653_13_gram172_run : box36653_13_gram168_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_13_gram172_run0 :=
  box36653_13_gram172_run0_eq

private def box36653_13_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram172_run0 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram172_left : Option (Grid 11) := box36653_13_gram172_leftRows.map Grid.ofRows
private theorem box36653_13_gram172_left_eq : splitChild? row36653Orientation.signs box36653_13_gram172_run0 0 0 0 5 (125969007956762) false = box36653_13_gram172_left := by decide +kernel

private def box36653_13_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram172_run0 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram172_right : Option (Grid 11) := box36653_13_gram172_rightRows.map Grid.ofRows
private theorem box36653_13_gram172_right_eq : splitChild? row36653Orientation.signs box36653_13_gram172_run0 0 0 0 5 (125969007956762) true = box36653_13_gram172_right := by decide +kernel

private def box36653_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram172_left.bind (run row36653Orientation.signs 3 0x3120a0522150))).map Grid.toRows)
private def box36653_13_gram173_run0 : Option (Grid 11) := box36653_13_gram173_run0Rows.map Grid.ofRows
private theorem box36653_13_gram173_run0_eq : (box36653_13_gram172_left.bind (run row36653Orientation.signs 3 0x3120a0522150)) = box36653_13_gram173_run0 := by decide +kernel

private theorem box36653_13_gram173_run : box36653_13_gram172_left.bind (run row36653Orientation.signs 3 0x3120a0522150) = box36653_13_gram173_run0 :=
  box36653_13_gram173_run0_eq

private def box36653_13_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram173_run0 0 0 0 8 (26946558760064) false).map Grid.toRows)
private def box36653_13_gram173_left : Option (Grid 11) := box36653_13_gram173_leftRows.map Grid.ofRows
private theorem box36653_13_gram173_left_eq : splitChild? row36653Orientation.signs box36653_13_gram173_run0 0 0 0 8 (26946558760064) false = box36653_13_gram173_left := by decide +kernel

private def box36653_13_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram173_run0 0 0 0 8 (26946558760064) true).map Grid.toRows)
private def box36653_13_gram173_right : Option (Grid 11) := box36653_13_gram173_rightRows.map Grid.ofRows
private theorem box36653_13_gram173_right_eq : splitChild? row36653Orientation.signs box36653_13_gram173_run0 0 0 0 8 (26946558760064) true = box36653_13_gram173_right := by decide +kernel

private def box36653_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram173_left.bind (run row36653Orientation.signs 8 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a16561846053a1526532315064a853a8a365a263a680a685a085a05265326032612053103210a286a0836083318082508150))).map Grid.toRows)
private def box36653_13_gram174_run0 : Option (Grid 11) := box36653_13_gram174_run0Rows.map Grid.ofRows
private theorem box36653_13_gram174_run0_eq : (box36653_13_gram173_left.bind (run row36653Orientation.signs 8 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a16561846053a1526532315064a853a8a365a263a680a685a085a05265326032612053103210a286a0836083318082508150)) = box36653_13_gram174_run0 := by decide +kernel

private def box36653_13_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram174_run0.bind (run row36653Orientation.signs 8 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a16561846053a1526532315064a853a8a365a263a680a685a085a052653260326120))).map Grid.toRows)
private def box36653_13_gram174_run8 : Option (Grid 11) := box36653_13_gram174_run8Rows.map Grid.ofRows
private theorem box36653_13_gram174_run8_eq : (box36653_13_gram174_run0.bind (run row36653Orientation.signs 8 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a16561846053a1526532315064a853a8a365a263a680a685a085a052653260326120)) = box36653_13_gram174_run8 := by decide +kernel

private def box36653_13_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram174_run8.bind (run row36653Orientation.signs 8 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a16561846053a1526532315064a853a8a365))).map Grid.toRows)
private def box36653_13_gram174_run16 : Option (Grid 11) := box36653_13_gram174_run16Rows.map Grid.ofRows
private theorem box36653_13_gram174_run16_eq : (box36653_13_gram174_run8.bind (run row36653Orientation.signs 8 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a16561846053a1526532315064a853a8a365)) = box36653_13_gram174_run16 := by decide +kernel

private def box36653_13_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram174_run16.bind (run row36653Orientation.signs 8 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a165))).map Grid.toRows)
private def box36653_13_gram174_run24 : Option (Grid 11) := box36653_13_gram174_run24Rows.map Grid.ofRows
private theorem box36653_13_gram174_run24_eq : (box36653_13_gram174_run16.bind (run row36653Orientation.signs 8 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a165)) = box36653_13_gram174_run24 := by decide +kernel

private def box36653_13_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram174_run24.bind (run row36653Orientation.signs 8 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a1))).map Grid.toRows)
private def box36653_13_gram174_run32 : Option (Grid 11) := box36653_13_gram174_run32Rows.map Grid.ofRows
private theorem box36653_13_gram174_run32_eq : (box36653_13_gram174_run24.bind (run row36653Orientation.signs 8 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a1)) = box36653_13_gram174_run32 := by decide +kernel

private def box36653_13_gram174_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram174_run32.bind (run row36653Orientation.signs 8 0x5064653264a1a461546160514051a641648061205410321054a653a6))).map Grid.toRows)
private def box36653_13_gram174_run40 : Option (Grid 11) := box36653_13_gram174_run40Rows.map Grid.ofRows
private theorem box36653_13_gram174_run40_eq : (box36653_13_gram174_run32.bind (run row36653Orientation.signs 8 0x5064653264a1a461546160514051a641648061205410321054a653a6)) = box36653_13_gram174_run40 := by decide +kernel

private def box36653_13_gram174_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram174_run40.bind (run row36653Orientation.signs 6 0x5064653264a1a46154616051))).map Grid.toRows)
private def box36653_13_gram174_run48 : Option (Grid 11) := box36653_13_gram174_run48Rows.map Grid.ofRows
private theorem box36653_13_gram174_run48_eq : (box36653_13_gram174_run40.bind (run row36653Orientation.signs 6 0x5064653264a1a46154616051)) = box36653_13_gram174_run48 := by decide +kernel

private theorem box36653_13_gram174_run : box36653_13_gram173_left.bind (run row36653Orientation.signs 54 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a16561846053a1526532315064a853a8a365a263a680a685a085a05265326032612053103210a286a0836083318082508150) = box36653_13_gram174_run48 :=
  run_from_eq row36653Orientation.signs 8 46 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a16561846053a1526532315064a853a8a365a263a680a685a085a05265326032612053103210a286a0836083318082508150 box36653_13_gram174_run0_eq (run_from_eq row36653Orientation.signs 8 38 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a16561846053a1526532315064a853a8a365a263a680a685a085a052653260326120 box36653_13_gram174_run8_eq (run_from_eq row36653Orientation.signs 8 30 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a16561846053a1526532315064a853a8a365 box36653_13_gram174_run16_eq (run_from_eq row36653Orientation.signs 8 22 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a165 box36653_13_gram174_run24_eq (run_from_eq row36653Orientation.signs 8 14 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a1 box36653_13_gram174_run32_eq (run_from_eq row36653Orientation.signs 8 6 0x5064653264a1a461546160514051a641648061205410321054a653a6 box36653_13_gram174_run40_eq (box36653_13_gram174_run48_eq))))))

def box36653_13_gram174 : Tree 11 := .close 54 0x5064653264a1a461546160514051a641648061205410321054a653a64086a165316561a460846532603264a14051a6806120321054a653a64086a16561846053a1526532315064a853a8a365a263a680a685a085a05265326032612053103210a286a0836083318082508150
private theorem box36653_13_gram174_checked : box36653_13_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram173_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram174_run (by decide +kernel)

private theorem box36653_13_gram175_run : box36653_13_gram173_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram173_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram173_right

private def box36653_13_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram173_right 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram175_left : Option (Grid 11) := box36653_13_gram175_leftRows.map Grid.ofRows
private theorem box36653_13_gram175_left_eq : splitChild? row36653Orientation.signs box36653_13_gram173_right 0 0 5 8 (-125969007956764) false = box36653_13_gram175_left := by decide +kernel

private def box36653_13_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram173_right 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram175_right : Option (Grid 11) := box36653_13_gram175_rightRows.map Grid.ofRows
private theorem box36653_13_gram175_right_eq : splitChild? row36653Orientation.signs box36653_13_gram173_right 0 0 5 8 (-125969007956764) true = box36653_13_gram175_right := by decide +kernel

private def box36653_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram175_left.bind (run row36653Orientation.signs 4 0x80a5a083a380a085))).map Grid.toRows)
private def box36653_13_gram176_run0 : Option (Grid 11) := box36653_13_gram176_run0Rows.map Grid.ofRows
private theorem box36653_13_gram176_run0_eq : (box36653_13_gram175_left.bind (run row36653Orientation.signs 4 0x80a5a083a380a085)) = box36653_13_gram176_run0 := by decide +kernel

private theorem box36653_13_gram176_run : box36653_13_gram175_left.bind (run row36653Orientation.signs 4 0x80a5a083a380a085) = box36653_13_gram176_run0 :=
  box36653_13_gram176_run0_eq

def box36653_13_gram176 : Tree 11 := .close 4 0x80a5a083a380a085
private theorem box36653_13_gram176_checked : box36653_13_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram175_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram176_run (by decide +kernel)

private def box36653_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram175_right.bind (run row36653Orientation.signs 4 0x80a5a083a380a085))).map Grid.toRows)
private def box36653_13_gram177_run0 : Option (Grid 11) := box36653_13_gram177_run0Rows.map Grid.ofRows
private theorem box36653_13_gram177_run0_eq : (box36653_13_gram175_right.bind (run row36653Orientation.signs 4 0x80a5a083a380a085)) = box36653_13_gram177_run0 := by decide +kernel

private theorem box36653_13_gram177_run : box36653_13_gram175_right.bind (run row36653Orientation.signs 4 0x80a5a083a380a085) = box36653_13_gram177_run0 :=
  box36653_13_gram177_run0_eq

def box36653_13_gram177 : Tree 11 := .close 4 0x80a5a083a380a085
private theorem box36653_13_gram177_checked : box36653_13_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram175_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram177_run (by decide +kernel)

def box36653_13_gram175 : Tree 11 := .split 0 0x0 5 8 (-125969007956764) box36653_13_gram176 box36653_13_gram177
private theorem box36653_13_gram175_checked : box36653_13_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram173_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram175_run box36653_13_gram175_left_eq box36653_13_gram175_right_eq box36653_13_gram176_checked box36653_13_gram177_checked

def box36653_13_gram173 : Tree 11 := .split 3 0x3120a0522150 0 8 (26946558760064) box36653_13_gram174 box36653_13_gram175
private theorem box36653_13_gram173_checked : box36653_13_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram172_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram173_run box36653_13_gram173_left_eq box36653_13_gram173_right_eq box36653_13_gram174_checked box36653_13_gram175_checked

private def box36653_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram172_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_13_gram178_run0 : Option (Grid 11) := box36653_13_gram178_run0Rows.map Grid.ofRows
private theorem box36653_13_gram178_run0_eq : (box36653_13_gram172_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_13_gram178_run0 := by decide +kernel

private theorem box36653_13_gram178_run : box36653_13_gram172_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_13_gram178_run0 :=
  box36653_13_gram178_run0_eq

private def box36653_13_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram178_run0 0 0 0 8 (26946558760064) false).map Grid.toRows)
private def box36653_13_gram178_left : Option (Grid 11) := box36653_13_gram178_leftRows.map Grid.ofRows
private theorem box36653_13_gram178_left_eq : splitChild? row36653Orientation.signs box36653_13_gram178_run0 0 0 0 8 (26946558760064) false = box36653_13_gram178_left := by decide +kernel

private def box36653_13_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram178_run0 0 0 0 8 (26946558760064) true).map Grid.toRows)
private def box36653_13_gram178_right : Option (Grid 11) := box36653_13_gram178_rightRows.map Grid.ofRows
private theorem box36653_13_gram178_right_eq : splitChild? row36653Orientation.signs box36653_13_gram178_run0 0 0 0 8 (26946558760064) true = box36653_13_gram178_right := by decide +kernel

private def box36653_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram178_left.bind (run row36653Orientation.signs 8 0xa68565326120531032106083538031808150))).map Grid.toRows)
private def box36653_13_gram179_run0 : Option (Grid 11) := box36653_13_gram179_run0Rows.map Grid.ofRows
private theorem box36653_13_gram179_run0_eq : (box36653_13_gram178_left.bind (run row36653Orientation.signs 8 0xa68565326120531032106083538031808150)) = box36653_13_gram179_run0 := by decide +kernel

private def box36653_13_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram179_run0.bind (run row36653Orientation.signs 1 0xa685))).map Grid.toRows)
private def box36653_13_gram179_run8 : Option (Grid 11) := box36653_13_gram179_run8Rows.map Grid.ofRows
private theorem box36653_13_gram179_run8_eq : (box36653_13_gram179_run0.bind (run row36653Orientation.signs 1 0xa685)) = box36653_13_gram179_run8 := by decide +kernel

private theorem box36653_13_gram179_run : box36653_13_gram178_left.bind (run row36653Orientation.signs 9 0xa68565326120531032106083538031808150) = box36653_13_gram179_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa68565326120531032106083538031808150 box36653_13_gram179_run0_eq (box36653_13_gram179_run8_eq)

private def box36653_13_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram179_run8 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram179_left : Option (Grid 11) := box36653_13_gram179_leftRows.map Grid.ofRows
private theorem box36653_13_gram179_left_eq : splitChild? row36653Orientation.signs box36653_13_gram179_run8 0 0 5 8 (-125969007956764) false = box36653_13_gram179_left := by decide +kernel

private def box36653_13_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram179_run8 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram179_right : Option (Grid 11) := box36653_13_gram179_rightRows.map Grid.ofRows
private theorem box36653_13_gram179_right_eq : splitChild? row36653Orientation.signs box36653_13_gram179_run8 0 0 5 8 (-125969007956764) true = box36653_13_gram179_right := by decide +kernel

private def box36653_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram179_left.bind (run row36653Orientation.signs 8 0x60844051645054a64086a6856052653265a864a854a853a8a685a36565325380))).map Grid.toRows)
private def box36653_13_gram180_run0 : Option (Grid 11) := box36653_13_gram180_run0Rows.map Grid.ofRows
private theorem box36653_13_gram180_run0_eq : (box36653_13_gram179_left.bind (run row36653Orientation.signs 8 0x60844051645054a64086a6856052653265a864a854a853a8a685a36565325380)) = box36653_13_gram180_run0 := by decide +kernel

private def box36653_13_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram180_run0.bind (run row36653Orientation.signs 8 0x60844051645054a64086a68560526532))).map Grid.toRows)
private def box36653_13_gram180_run8 : Option (Grid 11) := box36653_13_gram180_run8Rows.map Grid.ofRows
private theorem box36653_13_gram180_run8_eq : (box36653_13_gram180_run0.bind (run row36653Orientation.signs 8 0x60844051645054a64086a68560526532)) = box36653_13_gram180_run8 := by decide +kernel

private theorem box36653_13_gram180_run : box36653_13_gram179_left.bind (run row36653Orientation.signs 16 0x60844051645054a64086a6856052653265a864a854a853a8a685a36565325380) = box36653_13_gram180_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x60844051645054a64086a6856052653265a864a854a853a8a685a36565325380 box36653_13_gram180_run0_eq (box36653_13_gram180_run8_eq)

def box36653_13_gram180 : Tree 11 := .close 16 0x60844051645054a64086a6856052653265a864a854a853a8a685a36565325380
private theorem box36653_13_gram180_checked : box36653_13_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram179_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram180_run (by decide +kernel)

private def box36653_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram179_right.bind (run row36653Orientation.signs 8 0x5420541042864086608464a1405154a6a685a165618465326132321064a853a8a685a185a36565325380318082508150))).map Grid.toRows)
private def box36653_13_gram181_run0 : Option (Grid 11) := box36653_13_gram181_run0Rows.map Grid.ofRows
private theorem box36653_13_gram181_run0_eq : (box36653_13_gram179_right.bind (run row36653Orientation.signs 8 0x5420541042864086608464a1405154a6a685a165618465326132321064a853a8a685a185a36565325380318082508150)) = box36653_13_gram181_run0 := by decide +kernel

private def box36653_13_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram181_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608464a1405154a6a685a165618465326132321064a853a8))).map Grid.toRows)
private def box36653_13_gram181_run8 : Option (Grid 11) := box36653_13_gram181_run8Rows.map Grid.ofRows
private theorem box36653_13_gram181_run8_eq : (box36653_13_gram181_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608464a1405154a6a685a165618465326132321064a853a8)) = box36653_13_gram181_run8 := by decide +kernel

private def box36653_13_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram181_run8.bind (run row36653Orientation.signs 8 0x5420541042864086608464a1405154a6))).map Grid.toRows)
private def box36653_13_gram181_run16 : Option (Grid 11) := box36653_13_gram181_run16Rows.map Grid.ofRows
private theorem box36653_13_gram181_run16_eq : (box36653_13_gram181_run8.bind (run row36653Orientation.signs 8 0x5420541042864086608464a1405154a6)) = box36653_13_gram181_run16 := by decide +kernel

private theorem box36653_13_gram181_run : box36653_13_gram179_right.bind (run row36653Orientation.signs 24 0x5420541042864086608464a1405154a6a685a165618465326132321064a853a8a685a185a36565325380318082508150) = box36653_13_gram181_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x5420541042864086608464a1405154a6a685a165618465326132321064a853a8a685a185a36565325380318082508150 box36653_13_gram181_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5420541042864086608464a1405154a6a685a165618465326132321064a853a8 box36653_13_gram181_run8_eq (box36653_13_gram181_run16_eq))

def box36653_13_gram181 : Tree 11 := .close 24 0x5420541042864086608464a1405154a6a685a165618465326132321064a853a8a685a185a36565325380318082508150
private theorem box36653_13_gram181_checked : box36653_13_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram179_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram181_run (by decide +kernel)

def box36653_13_gram179 : Tree 11 := .split 9 0xa68565326120531032106083538031808150 5 8 (-125969007956764) box36653_13_gram180 box36653_13_gram181
private theorem box36653_13_gram179_checked : box36653_13_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram178_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram179_run box36653_13_gram179_left_eq box36653_13_gram179_right_eq box36653_13_gram180_checked box36653_13_gram181_checked

private def box36653_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram178_right.bind (run row36653Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36653_13_gram182_run0 : Option (Grid 11) := box36653_13_gram182_run0Rows.map Grid.ofRows
private theorem box36653_13_gram182_run0_eq : (box36653_13_gram178_right.bind (run row36653Orientation.signs 1 0x3210)) = box36653_13_gram182_run0 := by decide +kernel

private theorem box36653_13_gram182_run : box36653_13_gram178_right.bind (run row36653Orientation.signs 1 0x3210) = box36653_13_gram182_run0 :=
  box36653_13_gram182_run0_eq

private def box36653_13_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram182_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram182_left : Option (Grid 11) := box36653_13_gram182_leftRows.map Grid.ofRows
private theorem box36653_13_gram182_left_eq : splitChild? row36653Orientation.signs box36653_13_gram182_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram182_left := by decide +kernel

private def box36653_13_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram182_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram182_right : Option (Grid 11) := box36653_13_gram182_rightRows.map Grid.ofRows
private theorem box36653_13_gram182_right_eq : splitChild? row36653Orientation.signs box36653_13_gram182_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram182_right := by decide +kernel

private def box36653_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram182_left.bind (run row36653Orientation.signs 8 0xa06565a4a654a083605265323250541053a850a840a6a365a083a6806580a380a685a085a0526052531065a8a2856582318082508150))).map Grid.toRows)
private def box36653_13_gram183_run0 : Option (Grid 11) := box36653_13_gram183_run0Rows.map Grid.ofRows
private theorem box36653_13_gram183_run0_eq : (box36653_13_gram182_left.bind (run row36653Orientation.signs 8 0xa06565a4a654a083605265323250541053a850a840a6a365a083a6806580a380a685a085a0526052531065a8a2856582318082508150)) = box36653_13_gram183_run0 := by decide +kernel

private def box36653_13_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram183_run0.bind (run row36653Orientation.signs 8 0xa06565a4a654a083605265323250541053a850a840a6a365a083a6806580a380a685a085a052))).map Grid.toRows)
private def box36653_13_gram183_run8 : Option (Grid 11) := box36653_13_gram183_run8Rows.map Grid.ofRows
private theorem box36653_13_gram183_run8_eq : (box36653_13_gram183_run0.bind (run row36653Orientation.signs 8 0xa06565a4a654a083605265323250541053a850a840a6a365a083a6806580a380a685a085a052)) = box36653_13_gram183_run8 := by decide +kernel

private def box36653_13_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram183_run8.bind (run row36653Orientation.signs 8 0xa06565a4a654a083605265323250541053a850a840a6))).map Grid.toRows)
private def box36653_13_gram183_run16 : Option (Grid 11) := box36653_13_gram183_run16Rows.map Grid.ofRows
private theorem box36653_13_gram183_run16_eq : (box36653_13_gram183_run8.bind (run row36653Orientation.signs 8 0xa06565a4a654a083605265323250541053a850a840a6)) = box36653_13_gram183_run16 := by decide +kernel

private def box36653_13_gram183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram183_run16.bind (run row36653Orientation.signs 3 0xa06565a4a654))).map Grid.toRows)
private def box36653_13_gram183_run24 : Option (Grid 11) := box36653_13_gram183_run24Rows.map Grid.ofRows
private theorem box36653_13_gram183_run24_eq : (box36653_13_gram183_run16.bind (run row36653Orientation.signs 3 0xa06565a4a654)) = box36653_13_gram183_run24 := by decide +kernel

private theorem box36653_13_gram183_run : box36653_13_gram182_left.bind (run row36653Orientation.signs 27 0xa06565a4a654a083605265323250541053a850a840a6a365a083a6806580a380a685a085a0526052531065a8a2856582318082508150) = box36653_13_gram183_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0xa06565a4a654a083605265323250541053a850a840a6a365a083a6806580a380a685a085a0526052531065a8a2856582318082508150 box36653_13_gram183_run0_eq (run_from_eq row36653Orientation.signs 8 11 0xa06565a4a654a083605265323250541053a850a840a6a365a083a6806580a380a685a085a052 box36653_13_gram183_run8_eq (run_from_eq row36653Orientation.signs 8 3 0xa06565a4a654a083605265323250541053a850a840a6 box36653_13_gram183_run16_eq (box36653_13_gram183_run24_eq)))

def box36653_13_gram183 : Tree 11 := .close 27 0xa06565a4a654a083605265323250541053a850a840a6a365a083a6806580a380a685a085a0526052531065a8a2856582318082508150
private theorem box36653_13_gram183_checked : box36653_13_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram182_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram183_run (by decide +kernel)

private def box36653_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram182_right.bind (run row36653Orientation.signs 8 0x80a5a083a085a365a05265325310321053a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_13_gram184_run0 : Option (Grid 11) := box36653_13_gram184_run0Rows.map Grid.ofRows
private theorem box36653_13_gram184_run0_eq : (box36653_13_gram182_right.bind (run row36653Orientation.signs 8 0x80a5a083a085a365a05265325310321053a8a386a685a2856582318082508150)) = box36653_13_gram184_run0 := by decide +kernel

private def box36653_13_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram184_run0.bind (run row36653Orientation.signs 8 0x80a5a083a085a365a052653253103210))).map Grid.toRows)
private def box36653_13_gram184_run8 : Option (Grid 11) := box36653_13_gram184_run8Rows.map Grid.ofRows
private theorem box36653_13_gram184_run8_eq : (box36653_13_gram184_run0.bind (run row36653Orientation.signs 8 0x80a5a083a085a365a052653253103210)) = box36653_13_gram184_run8 := by decide +kernel

private theorem box36653_13_gram184_run : box36653_13_gram182_right.bind (run row36653Orientation.signs 16 0x80a5a083a085a365a05265325310321053a8a386a685a2856582318082508150) = box36653_13_gram184_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x80a5a083a085a365a05265325310321053a8a386a685a2856582318082508150 box36653_13_gram184_run0_eq (box36653_13_gram184_run8_eq)

def box36653_13_gram184 : Tree 11 := .close 16 0x80a5a083a085a365a05265325310321053a8a386a685a2856582318082508150
private theorem box36653_13_gram184_checked : box36653_13_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram182_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram184_run (by decide +kernel)

def box36653_13_gram182 : Tree 11 := .split 1 0x3210 5 8 (-125969007956764) box36653_13_gram183 box36653_13_gram184
private theorem box36653_13_gram182_checked : box36653_13_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram178_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram182_run box36653_13_gram182_left_eq box36653_13_gram182_right_eq box36653_13_gram183_checked box36653_13_gram184_checked

def box36653_13_gram178 : Tree 11 := .split 2 0x40512150 0 8 (26946558760064) box36653_13_gram179 box36653_13_gram182
private theorem box36653_13_gram178_checked : box36653_13_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram172_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram178_run box36653_13_gram178_left_eq box36653_13_gram178_right_eq box36653_13_gram179_checked box36653_13_gram182_checked

def box36653_13_gram172 : Tree 11 := .split 1 0xa285 0 5 (125969007956762) box36653_13_gram173 box36653_13_gram178
private theorem box36653_13_gram172_checked : box36653_13_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram168_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram172_run box36653_13_gram172_left_eq box36653_13_gram172_right_eq box36653_13_gram173_checked box36653_13_gram178_checked

def box36653_13_gram168 : Tree 11 := .split 2 0xa0833180 5 8 (-150724620255938) box36653_13_gram169 box36653_13_gram172
private theorem box36653_13_gram168_checked : box36653_13_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram167_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram168_run box36653_13_gram168_left_eq box36653_13_gram168_right_eq box36653_13_gram169_checked box36653_13_gram172_checked

private def box36653_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram167_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_13_gram185_run0 : Option (Grid 11) := box36653_13_gram185_run0Rows.map Grid.ofRows
private theorem box36653_13_gram185_run0_eq : (box36653_13_gram167_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_13_gram185_run0 := by decide +kernel

private theorem box36653_13_gram185_run : box36653_13_gram167_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_13_gram185_run0 :=
  box36653_13_gram185_run0_eq

private def box36653_13_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram185_run0 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram185_left : Option (Grid 11) := box36653_13_gram185_leftRows.map Grid.ofRows
private theorem box36653_13_gram185_left_eq : splitChild? row36653Orientation.signs box36653_13_gram185_run0 0 0 5 8 (-150724620255938) false = box36653_13_gram185_left := by decide +kernel

private def box36653_13_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram185_run0 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram185_right : Option (Grid 11) := box36653_13_gram185_rightRows.map Grid.ofRows
private theorem box36653_13_gram185_right_eq : splitChild? row36653Orientation.signs box36653_13_gram185_run0 0 0 5 8 (-150724620255938) true = box36653_13_gram185_right := by decide +kernel

private def box36653_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram185_left.bind (run row36653Orientation.signs 5 0xa685a154605265a854a8))).map Grid.toRows)
private def box36653_13_gram186_run0 : Option (Grid 11) := box36653_13_gram186_run0Rows.map Grid.ofRows
private theorem box36653_13_gram186_run0_eq : (box36653_13_gram185_left.bind (run row36653Orientation.signs 5 0xa685a154605265a854a8)) = box36653_13_gram186_run0 := by decide +kernel

private theorem box36653_13_gram186_run : box36653_13_gram185_left.bind (run row36653Orientation.signs 5 0xa685a154605265a854a8) = box36653_13_gram186_run0 :=
  box36653_13_gram186_run0_eq

private def box36653_13_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram186_run0 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram186_left : Option (Grid 11) := box36653_13_gram186_leftRows.map Grid.ofRows
private theorem box36653_13_gram186_left_eq : splitChild? row36653Orientation.signs box36653_13_gram186_run0 0 0 0 5 (125969007956762) false = box36653_13_gram186_left := by decide +kernel

private def box36653_13_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram186_run0 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram186_right : Option (Grid 11) := box36653_13_gram186_rightRows.map Grid.ofRows
private theorem box36653_13_gram186_right_eq : splitChild? row36653Orientation.signs box36653_13_gram186_run0 0 0 0 5 (125969007956762) true = box36653_13_gram186_right := by decide +kernel

private def box36653_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram186_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150))).map Grid.toRows)
private def box36653_13_gram187_run0 : Option (Grid 11) := box36653_13_gram187_run0Rows.map Grid.ofRows
private theorem box36653_13_gram187_run0_eq : (box36653_13_gram186_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150)) = box36653_13_gram187_run0 := by decide +kernel

private theorem box36653_13_gram187_run : box36653_13_gram186_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150) = box36653_13_gram187_run0 :=
  box36653_13_gram187_run0_eq

private def box36653_13_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram187_run0 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram187_left : Option (Grid 11) := box36653_13_gram187_leftRows.map Grid.ofRows
private theorem box36653_13_gram187_left_eq : splitChild? row36653Orientation.signs box36653_13_gram187_run0 0 0 0 8 (76457783358413) false = box36653_13_gram187_left := by decide +kernel

private def box36653_13_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram187_run0 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram187_right : Option (Grid 11) := box36653_13_gram187_rightRows.map Grid.ofRows
private theorem box36653_13_gram187_right_eq : splitChild? row36653Orientation.signs box36653_13_gram187_run0 0 0 0 8 (76457783358413) true = box36653_13_gram187_right := by decide +kernel

private def box36653_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram187_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a680))).map Grid.toRows)
private def box36653_13_gram188_run0 : Option (Grid 11) := box36653_13_gram188_run0Rows.map Grid.ofRows
private theorem box36653_13_gram188_run0_eq : (box36653_13_gram187_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a680)) = box36653_13_gram188_run0 := by decide +kernel

private theorem box36653_13_gram188_run : box36653_13_gram187_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a680) = box36653_13_gram188_run0 :=
  box36653_13_gram188_run0_eq

def box36653_13_gram188 : Tree 11 := .close 6 0xa450541040a5a083a360a680
private theorem box36653_13_gram188_checked : box36653_13_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram187_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram188_run (by decide +kernel)

private def box36653_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram187_right.bind (run row36653Orientation.signs 2 0xa2858210))).map Grid.toRows)
private def box36653_13_gram189_run0 : Option (Grid 11) := box36653_13_gram189_run0Rows.map Grid.ofRows
private theorem box36653_13_gram189_run0_eq : (box36653_13_gram187_right.bind (run row36653Orientation.signs 2 0xa2858210)) = box36653_13_gram189_run0 := by decide +kernel

private theorem box36653_13_gram189_run : box36653_13_gram187_right.bind (run row36653Orientation.signs 2 0xa2858210) = box36653_13_gram189_run0 :=
  box36653_13_gram189_run0_eq

private def box36653_13_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram189_run0 0 0 5 8 (-175480232555113) false).map Grid.toRows)
private def box36653_13_gram189_left : Option (Grid 11) := box36653_13_gram189_leftRows.map Grid.ofRows
private theorem box36653_13_gram189_left_eq : splitChild? row36653Orientation.signs box36653_13_gram189_run0 0 0 5 8 (-175480232555113) false = box36653_13_gram189_left := by decide +kernel

private def box36653_13_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram189_run0 0 0 5 8 (-175480232555113) true).map Grid.toRows)
private def box36653_13_gram189_right : Option (Grid 11) := box36653_13_gram189_rightRows.map Grid.ofRows
private theorem box36653_13_gram189_right_eq : splitChild? row36653Orientation.signs box36653_13_gram189_run0 0 0 5 8 (-175480232555113) true = box36653_13_gram189_right := by decide +kernel

private def box36653_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram189_left.bind (run row36653Orientation.signs 8 0xa520a210a28550a4a154a054a083a36054a8a685a083a32131808150))).map Grid.toRows)
private def box36653_13_gram190_run0 : Option (Grid 11) := box36653_13_gram190_run0Rows.map Grid.ofRows
private theorem box36653_13_gram190_run0_eq : (box36653_13_gram189_left.bind (run row36653Orientation.signs 8 0xa520a210a28550a4a154a054a083a36054a8a685a083a32131808150)) = box36653_13_gram190_run0 := by decide +kernel

private def box36653_13_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram190_run0.bind (run row36653Orientation.signs 6 0xa520a210a28550a4a154a054))).map Grid.toRows)
private def box36653_13_gram190_run8 : Option (Grid 11) := box36653_13_gram190_run8Rows.map Grid.ofRows
private theorem box36653_13_gram190_run8_eq : (box36653_13_gram190_run0.bind (run row36653Orientation.signs 6 0xa520a210a28550a4a154a054)) = box36653_13_gram190_run8 := by decide +kernel

private theorem box36653_13_gram190_run : box36653_13_gram189_left.bind (run row36653Orientation.signs 14 0xa520a210a28550a4a154a054a083a36054a8a685a083a32131808150) = box36653_13_gram190_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa520a210a28550a4a154a054a083a36054a8a685a083a32131808150 box36653_13_gram190_run0_eq (box36653_13_gram190_run8_eq)

def box36653_13_gram190 : Tree 11 := .close 14 0xa520a210a28550a4a154a054a083a36054a8a685a083a32131808150
private theorem box36653_13_gram190_checked : box36653_13_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram189_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram190_run (by decide +kernel)

private def box36653_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram189_right.bind (run row36653Orientation.signs 6 0x80a5a083a360a680a685a085))).map Grid.toRows)
private def box36653_13_gram191_run0 : Option (Grid 11) := box36653_13_gram191_run0Rows.map Grid.ofRows
private theorem box36653_13_gram191_run0_eq : (box36653_13_gram189_right.bind (run row36653Orientation.signs 6 0x80a5a083a360a680a685a085)) = box36653_13_gram191_run0 := by decide +kernel

private theorem box36653_13_gram191_run : box36653_13_gram189_right.bind (run row36653Orientation.signs 6 0x80a5a083a360a680a685a085) = box36653_13_gram191_run0 :=
  box36653_13_gram191_run0_eq

def box36653_13_gram191 : Tree 11 := .close 6 0x80a5a083a360a680a685a085
private theorem box36653_13_gram191_checked : box36653_13_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram189_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram191_run (by decide +kernel)

def box36653_13_gram189 : Tree 11 := .split 2 0xa2858210 5 8 (-175480232555113) box36653_13_gram190 box36653_13_gram191
private theorem box36653_13_gram189_checked : box36653_13_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram187_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram189_run box36653_13_gram189_left_eq box36653_13_gram189_right_eq box36653_13_gram190_checked box36653_13_gram191_checked

def box36653_13_gram187 : Tree 11 := .split 6 0xa054a052a285821081502150 0 8 (76457783358413) box36653_13_gram188 box36653_13_gram189
private theorem box36653_13_gram187_checked : box36653_13_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram186_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram187_run box36653_13_gram187_left_eq box36653_13_gram187_right_eq box36653_13_gram188_checked box36653_13_gram189_checked

private def box36653_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram186_right.bind (run row36653Orientation.signs 4 0x6052405181502150))).map Grid.toRows)
private def box36653_13_gram192_run0 : Option (Grid 11) := box36653_13_gram192_run0Rows.map Grid.ofRows
private theorem box36653_13_gram192_run0_eq : (box36653_13_gram186_right.bind (run row36653Orientation.signs 4 0x6052405181502150)) = box36653_13_gram192_run0 := by decide +kernel

private theorem box36653_13_gram192_run : box36653_13_gram186_right.bind (run row36653Orientation.signs 4 0x6052405181502150) = box36653_13_gram192_run0 :=
  box36653_13_gram192_run0_eq

private def box36653_13_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram192_run0 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram192_left : Option (Grid 11) := box36653_13_gram192_leftRows.map Grid.ofRows
private theorem box36653_13_gram192_left_eq : splitChild? row36653Orientation.signs box36653_13_gram192_run0 0 0 0 8 (76457783358413) false = box36653_13_gram192_left := by decide +kernel

private def box36653_13_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram192_run0 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram192_right : Option (Grid 11) := box36653_13_gram192_rightRows.map Grid.ofRows
private theorem box36653_13_gram192_right_eq : splitChild? row36653Orientation.signs box36653_13_gram192_run0 0 0 0 8 (76457783358413) true = box36653_13_gram192_right := by decide +kernel

private def box36653_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram192_left.bind (run row36653Orientation.signs 8 0xa42042a6a254a054a083a3605410421042a64286408664a0a680a054a052a28582108150))).map Grid.toRows)
private def box36653_13_gram193_run0 : Option (Grid 11) := box36653_13_gram193_run0Rows.map Grid.ofRows
private theorem box36653_13_gram193_run0_eq : (box36653_13_gram192_left.bind (run row36653Orientation.signs 8 0xa42042a6a254a054a083a3605410421042a64286408664a0a680a054a052a28582108150)) = box36653_13_gram193_run0 := by decide +kernel

private def box36653_13_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram193_run0.bind (run row36653Orientation.signs 8 0xa42042a6a254a054a083a3605410421042a64286))).map Grid.toRows)
private def box36653_13_gram193_run8 : Option (Grid 11) := box36653_13_gram193_run8Rows.map Grid.ofRows
private theorem box36653_13_gram193_run8_eq : (box36653_13_gram193_run0.bind (run row36653Orientation.signs 8 0xa42042a6a254a054a083a3605410421042a64286)) = box36653_13_gram193_run8 := by decide +kernel

private def box36653_13_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram193_run8.bind (run row36653Orientation.signs 2 0xa42042a6))).map Grid.toRows)
private def box36653_13_gram193_run16 : Option (Grid 11) := box36653_13_gram193_run16Rows.map Grid.ofRows
private theorem box36653_13_gram193_run16_eq : (box36653_13_gram193_run8.bind (run row36653Orientation.signs 2 0xa42042a6)) = box36653_13_gram193_run16 := by decide +kernel

private theorem box36653_13_gram193_run : box36653_13_gram192_left.bind (run row36653Orientation.signs 18 0xa42042a6a254a054a083a3605410421042a64286408664a0a680a054a052a28582108150) = box36653_13_gram193_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa42042a6a254a054a083a3605410421042a64286408664a0a680a054a052a28582108150 box36653_13_gram193_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa42042a6a254a054a083a3605410421042a64286 box36653_13_gram193_run8_eq (box36653_13_gram193_run16_eq))

def box36653_13_gram193 : Tree 11 := .close 18 0xa42042a6a254a054a083a3605410421042a64286408664a0a680a054a052a28582108150
private theorem box36653_13_gram193_checked : box36653_13_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram192_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram193_run (by decide +kernel)

private def box36653_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram192_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a680a054a052a28540858210))).map Grid.toRows)
private def box36653_13_gram194_run0 : Option (Grid 11) := box36653_13_gram194_run0Rows.map Grid.ofRows
private theorem box36653_13_gram194_run0_eq : (box36653_13_gram192_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a680a054a052a28540858210)) = box36653_13_gram194_run0 := by decide +kernel

private def box36653_13_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram194_run0.bind (run row36653Orientation.signs 3 0xa450541040a5))).map Grid.toRows)
private def box36653_13_gram194_run8 : Option (Grid 11) := box36653_13_gram194_run8Rows.map Grid.ofRows
private theorem box36653_13_gram194_run8_eq : (box36653_13_gram194_run0.bind (run row36653Orientation.signs 3 0xa450541040a5)) = box36653_13_gram194_run8 := by decide +kernel

private theorem box36653_13_gram194_run : box36653_13_gram192_right.bind (run row36653Orientation.signs 11 0xa450541040a5a083a360a680a054a052a28540858210) = box36653_13_gram194_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa450541040a5a083a360a680a054a052a28540858210 box36653_13_gram194_run0_eq (box36653_13_gram194_run8_eq)

def box36653_13_gram194 : Tree 11 := .close 11 0xa450541040a5a083a360a680a054a052a28540858210
private theorem box36653_13_gram194_checked : box36653_13_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram192_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram194_run (by decide +kernel)

def box36653_13_gram192 : Tree 11 := .split 4 0x6052405181502150 0 8 (76457783358413) box36653_13_gram193 box36653_13_gram194
private theorem box36653_13_gram192_checked : box36653_13_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram186_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram192_run box36653_13_gram192_left_eq box36653_13_gram192_right_eq box36653_13_gram193_checked box36653_13_gram194_checked

def box36653_13_gram186 : Tree 11 := .split 5 0xa685a154605265a854a8 0 5 (125969007956762) box36653_13_gram187 box36653_13_gram192
private theorem box36653_13_gram186_checked : box36653_13_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram185_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram186_run box36653_13_gram186_left_eq box36653_13_gram186_right_eq box36653_13_gram187_checked box36653_13_gram192_checked

private theorem box36653_13_gram195_run : box36653_13_gram185_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram185_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram185_right

private def box36653_13_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram185_right 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram195_left : Option (Grid 11) := box36653_13_gram195_leftRows.map Grid.ofRows
private theorem box36653_13_gram195_left_eq : splitChild? row36653Orientation.signs box36653_13_gram185_right 0 0 0 5 (125969007956762) false = box36653_13_gram195_left := by decide +kernel

private def box36653_13_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram185_right 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram195_right : Option (Grid 11) := box36653_13_gram195_rightRows.map Grid.ofRows
private theorem box36653_13_gram195_right_eq : splitChild? row36653Orientation.signs box36653_13_gram185_right 0 0 0 5 (125969007956762) true = box36653_13_gram195_right := by decide +kernel

private def box36653_13_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram195_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram196_run0 : Option (Grid 11) := box36653_13_gram196_run0Rows.map Grid.ofRows
private theorem box36653_13_gram196_run0_eq : (box36653_13_gram195_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram196_run0 := by decide +kernel

private theorem box36653_13_gram196_run : box36653_13_gram195_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram196_run0 :=
  box36653_13_gram196_run0_eq

private def box36653_13_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram196_run0 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram196_left : Option (Grid 11) := box36653_13_gram196_leftRows.map Grid.ofRows
private theorem box36653_13_gram196_left_eq : splitChild? row36653Orientation.signs box36653_13_gram196_run0 0 0 0 8 (76457783358413) false = box36653_13_gram196_left := by decide +kernel

private def box36653_13_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram196_run0 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram196_right : Option (Grid 11) := box36653_13_gram196_rightRows.map Grid.ofRows
private theorem box36653_13_gram196_right_eq : splitChild? row36653Orientation.signs box36653_13_gram196_run0 0 0 0 8 (76457783358413) true = box36653_13_gram196_right := by decide +kernel

private def box36653_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram196_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_13_gram197_run0 : Option (Grid 11) := box36653_13_gram197_run0Rows.map Grid.ofRows
private theorem box36653_13_gram197_run0_eq : (box36653_13_gram196_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_13_gram197_run0 := by decide +kernel

private theorem box36653_13_gram197_run : box36653_13_gram196_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_13_gram197_run0 :=
  box36653_13_gram197_run0_eq

private def box36653_13_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram197_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram197_left : Option (Grid 11) := box36653_13_gram197_leftRows.map Grid.ofRows
private theorem box36653_13_gram197_left_eq : splitChild? row36653Orientation.signs box36653_13_gram197_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram197_left := by decide +kernel

private def box36653_13_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram197_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram197_right : Option (Grid 11) := box36653_13_gram197_rightRows.map Grid.ofRows
private theorem box36653_13_gram197_right_eq : splitChild? row36653Orientation.signs box36653_13_gram197_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram197_right := by decide +kernel

private def box36653_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram197_left.bind (run row36653Orientation.signs 6 0x80a5a083a380a085a052a285))).map Grid.toRows)
private def box36653_13_gram198_run0 : Option (Grid 11) := box36653_13_gram198_run0Rows.map Grid.ofRows
private theorem box36653_13_gram198_run0_eq : (box36653_13_gram197_left.bind (run row36653Orientation.signs 6 0x80a5a083a380a085a052a285)) = box36653_13_gram198_run0 := by decide +kernel

private theorem box36653_13_gram198_run : box36653_13_gram197_left.bind (run row36653Orientation.signs 6 0x80a5a083a380a085a052a285) = box36653_13_gram198_run0 :=
  box36653_13_gram198_run0_eq

def box36653_13_gram198 : Tree 11 := .close 6 0x80a5a083a380a085a052a285
private theorem box36653_13_gram198_checked : box36653_13_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram197_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram198_run (by decide +kernel)

private def box36653_13_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram197_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_13_gram199_run0 : Option (Grid 11) := box36653_13_gram199_run0Rows.map Grid.ofRows
private theorem box36653_13_gram199_run0_eq : (box36653_13_gram197_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250)) = box36653_13_gram199_run0 := by decide +kernel

private theorem box36653_13_gram199_run : box36653_13_gram197_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250) = box36653_13_gram199_run0 :=
  box36653_13_gram199_run0_eq

def box36653_13_gram199 : Tree 11 := .close 8 0x80a5a083a350a085a052a28553808250
private theorem box36653_13_gram199_checked : box36653_13_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram197_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram199_run (by decide +kernel)

def box36653_13_gram197 : Tree 11 := .split 3 0x531031808150 5 8 (-125969007956764) box36653_13_gram198 box36653_13_gram199
private theorem box36653_13_gram197_checked : box36653_13_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram196_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram197_run box36653_13_gram197_left_eq box36653_13_gram197_right_eq box36653_13_gram198_checked box36653_13_gram199_checked

private def box36653_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram196_right.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_13_gram200_run0 : Option (Grid 11) := box36653_13_gram200_run0Rows.map Grid.ofRows
private theorem box36653_13_gram200_run0_eq : (box36653_13_gram196_right.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_13_gram200_run0 := by decide +kernel

private theorem box36653_13_gram200_run : box36653_13_gram196_right.bind (run row36653Orientation.signs 2 0x82108150) = box36653_13_gram200_run0 :=
  box36653_13_gram200_run0_eq

private def box36653_13_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram200_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram200_left : Option (Grid 11) := box36653_13_gram200_leftRows.map Grid.ofRows
private theorem box36653_13_gram200_left_eq : splitChild? row36653Orientation.signs box36653_13_gram200_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram200_left := by decide +kernel

private def box36653_13_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram200_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram200_right : Option (Grid 11) := box36653_13_gram200_rightRows.map Grid.ofRows
private theorem box36653_13_gram200_right_eq : splitChild? row36653Orientation.signs box36653_13_gram200_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram200_right := by decide +kernel

private def box36653_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram200_left.bind (run row36653Orientation.signs 6 0xa285a085a0528210a2858150))).map Grid.toRows)
private def box36653_13_gram201_run0 : Option (Grid 11) := box36653_13_gram201_run0Rows.map Grid.ofRows
private theorem box36653_13_gram201_run0_eq : (box36653_13_gram200_left.bind (run row36653Orientation.signs 6 0xa285a085a0528210a2858150)) = box36653_13_gram201_run0 := by decide +kernel

private theorem box36653_13_gram201_run : box36653_13_gram200_left.bind (run row36653Orientation.signs 6 0xa285a085a0528210a2858150) = box36653_13_gram201_run0 :=
  box36653_13_gram201_run0_eq

private def box36653_13_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram201_run0 0 0 0 8 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram201_left : Option (Grid 11) := box36653_13_gram201_leftRows.map Grid.ofRows
private theorem box36653_13_gram201_left_eq : splitChild? row36653Orientation.signs box36653_13_gram201_run0 0 0 0 8 (88835589508000) false = box36653_13_gram201_left := by decide +kernel

private def box36653_13_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram201_run0 0 0 0 8 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram201_right : Option (Grid 11) := box36653_13_gram201_rightRows.map Grid.ofRows
private theorem box36653_13_gram201_right_eq : splitChild? row36653Orientation.signs box36653_13_gram201_run0 0 0 0 8 (88835589508000) true = box36653_13_gram201_right := by decide +kernel

private def box36653_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram201_left.bind (run row36653Orientation.signs 6 0x80a5a083a321a18031808150))).map Grid.toRows)
private def box36653_13_gram202_run0 : Option (Grid 11) := box36653_13_gram202_run0Rows.map Grid.ofRows
private theorem box36653_13_gram202_run0_eq : (box36653_13_gram201_left.bind (run row36653Orientation.signs 6 0x80a5a083a321a18031808150)) = box36653_13_gram202_run0 := by decide +kernel

private theorem box36653_13_gram202_run : box36653_13_gram201_left.bind (run row36653Orientation.signs 6 0x80a5a083a321a18031808150) = box36653_13_gram202_run0 :=
  box36653_13_gram202_run0_eq

def box36653_13_gram202 : Tree 11 := .close 6 0x80a5a083a321a18031808150
private theorem box36653_13_gram202_checked : box36653_13_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram201_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram202_run (by decide +kernel)

private def box36653_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram201_right.bind (run row36653Orientation.signs 6 0x80a5a083a321a18031808150))).map Grid.toRows)
private def box36653_13_gram203_run0 : Option (Grid 11) := box36653_13_gram203_run0Rows.map Grid.ofRows
private theorem box36653_13_gram203_run0_eq : (box36653_13_gram201_right.bind (run row36653Orientation.signs 6 0x80a5a083a321a18031808150)) = box36653_13_gram203_run0 := by decide +kernel

private theorem box36653_13_gram203_run : box36653_13_gram201_right.bind (run row36653Orientation.signs 6 0x80a5a083a321a18031808150) = box36653_13_gram203_run0 :=
  box36653_13_gram203_run0_eq

def box36653_13_gram203 : Tree 11 := .close 6 0x80a5a083a321a18031808150
private theorem box36653_13_gram203_checked : box36653_13_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram201_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram203_run (by decide +kernel)

def box36653_13_gram201 : Tree 11 := .split 6 0xa285a085a0528210a2858150 0 8 (88835589508000) box36653_13_gram202 box36653_13_gram203
private theorem box36653_13_gram201_checked : box36653_13_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram200_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram201_run box36653_13_gram201_left_eq box36653_13_gram201_right_eq box36653_13_gram202_checked box36653_13_gram203_checked

private def box36653_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram200_right.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_13_gram204_run0 : Option (Grid 11) := box36653_13_gram204_run0Rows.map Grid.ofRows
private theorem box36653_13_gram204_run0_eq : (box36653_13_gram200_right.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150)) = box36653_13_gram204_run0 := by decide +kernel

private def box36653_13_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram204_run0.bind (run row36653Orientation.signs 2 0xa083a350))).map Grid.toRows)
private def box36653_13_gram204_run8 : Option (Grid 11) := box36653_13_gram204_run8Rows.map Grid.ofRows
private theorem box36653_13_gram204_run8_eq : (box36653_13_gram204_run0.bind (run row36653Orientation.signs 2 0xa083a350)) = box36653_13_gram204_run8 := by decide +kernel

private theorem box36653_13_gram204_run : box36653_13_gram200_right.bind (run row36653Orientation.signs 10 0xa083a350a085a05253805310a285318082508150) = box36653_13_gram204_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a350a085a05253805310a285318082508150 box36653_13_gram204_run0_eq (box36653_13_gram204_run8_eq)

def box36653_13_gram204 : Tree 11 := .close 10 0xa083a350a085a05253805310a285318082508150
private theorem box36653_13_gram204_checked : box36653_13_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram200_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram204_run (by decide +kernel)

def box36653_13_gram200 : Tree 11 := .split 2 0x82108150 5 8 (-125969007956764) box36653_13_gram201 box36653_13_gram204
private theorem box36653_13_gram200_checked : box36653_13_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram196_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram200_run box36653_13_gram200_left_eq box36653_13_gram200_right_eq box36653_13_gram201_checked box36653_13_gram204_checked

def box36653_13_gram196 : Tree 11 := .split 1 0x2150 0 8 (76457783358413) box36653_13_gram197 box36653_13_gram200
private theorem box36653_13_gram196_checked : box36653_13_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram195_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram196_run box36653_13_gram196_left_eq box36653_13_gram196_right_eq box36653_13_gram197_checked box36653_13_gram200_checked

private theorem box36653_13_gram205_run : box36653_13_gram195_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram195_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram195_right

private def box36653_13_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram195_right 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram205_left : Option (Grid 11) := box36653_13_gram205_leftRows.map Grid.ofRows
private theorem box36653_13_gram205_left_eq : splitChild? row36653Orientation.signs box36653_13_gram195_right 0 0 0 8 (76457783358413) false = box36653_13_gram205_left := by decide +kernel

private def box36653_13_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram195_right 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram205_right : Option (Grid 11) := box36653_13_gram205_rightRows.map Grid.ofRows
private theorem box36653_13_gram205_right_eq : splitChild? row36653Orientation.signs box36653_13_gram195_right 0 0 0 8 (76457783358413) true = box36653_13_gram205_right := by decide +kernel

private theorem box36653_13_gram206_run : box36653_13_gram205_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram205_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram205_left

private def box36653_13_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram205_left 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram206_left : Option (Grid 11) := box36653_13_gram206_leftRows.map Grid.ofRows
private theorem box36653_13_gram206_left_eq : splitChild? row36653Orientation.signs box36653_13_gram205_left 0 0 5 8 (-125969007956764) false = box36653_13_gram206_left := by decide +kernel

private def box36653_13_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram205_left 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram206_right : Option (Grid 11) := box36653_13_gram206_rightRows.map Grid.ofRows
private theorem box36653_13_gram206_right_eq : splitChild? row36653Orientation.signs box36653_13_gram205_left 0 0 5 8 (-125969007956764) true = box36653_13_gram206_right := by decide +kernel

private def box36653_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram206_left.bind (run row36653Orientation.signs 4 0x605265a853a8a285))).map Grid.toRows)
private def box36653_13_gram207_run0 : Option (Grid 11) := box36653_13_gram207_run0Rows.map Grid.ofRows
private theorem box36653_13_gram207_run0_eq : (box36653_13_gram206_left.bind (run row36653Orientation.signs 4 0x605265a853a8a285)) = box36653_13_gram207_run0 := by decide +kernel

private theorem box36653_13_gram207_run : box36653_13_gram206_left.bind (run row36653Orientation.signs 4 0x605265a853a8a285) = box36653_13_gram207_run0 :=
  box36653_13_gram207_run0_eq

private def box36653_13_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram207_run0 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram207_left : Option (Grid 11) := box36653_13_gram207_leftRows.map Grid.ofRows
private theorem box36653_13_gram207_left_eq : splitChild? row36653Orientation.signs box36653_13_gram207_run0 0 0 0 5 (138346814106349) false = box36653_13_gram207_left := by decide +kernel

private def box36653_13_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram207_run0 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram207_right : Option (Grid 11) := box36653_13_gram207_rightRows.map Grid.ofRows
private theorem box36653_13_gram207_right_eq : splitChild? row36653Orientation.signs box36653_13_gram207_run0 0 0 0 5 (138346814106349) true = box36653_13_gram207_right := by decide +kernel

private def box36653_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram207_left.bind (run row36653Orientation.signs 8 0x30a880a5a365a0836582a321a6805380a180531082103210a685a285a0856582a0523180825081502150))).map Grid.toRows)
private def box36653_13_gram208_run0 : Option (Grid 11) := box36653_13_gram208_run0Rows.map Grid.ofRows
private theorem box36653_13_gram208_run0_eq : (box36653_13_gram207_left.bind (run row36653Orientation.signs 8 0x30a880a5a365a0836582a321a6805380a180531082103210a685a285a0856582a0523180825081502150)) = box36653_13_gram208_run0 := by decide +kernel

private def box36653_13_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram208_run0.bind (run row36653Orientation.signs 8 0x30a880a5a365a0836582a321a6805380a180531082103210a685))).map Grid.toRows)
private def box36653_13_gram208_run8 : Option (Grid 11) := box36653_13_gram208_run8Rows.map Grid.ofRows
private theorem box36653_13_gram208_run8_eq : (box36653_13_gram208_run0.bind (run row36653Orientation.signs 8 0x30a880a5a365a0836582a321a6805380a180531082103210a685)) = box36653_13_gram208_run8 := by decide +kernel

private def box36653_13_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram208_run8.bind (run row36653Orientation.signs 5 0x30a880a5a365a0836582))).map Grid.toRows)
private def box36653_13_gram208_run16 : Option (Grid 11) := box36653_13_gram208_run16Rows.map Grid.ofRows
private theorem box36653_13_gram208_run16_eq : (box36653_13_gram208_run8.bind (run row36653Orientation.signs 5 0x30a880a5a365a0836582)) = box36653_13_gram208_run16 := by decide +kernel

private theorem box36653_13_gram208_run : box36653_13_gram207_left.bind (run row36653Orientation.signs 21 0x30a880a5a365a0836582a321a6805380a180531082103210a685a285a0856582a0523180825081502150) = box36653_13_gram208_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x30a880a5a365a0836582a321a6805380a180531082103210a685a285a0856582a0523180825081502150 box36653_13_gram208_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x30a880a5a365a0836582a321a6805380a180531082103210a685 box36653_13_gram208_run8_eq (box36653_13_gram208_run16_eq))

def box36653_13_gram208 : Tree 11 := .close 21 0x30a880a5a365a0836582a321a6805380a180531082103210a685a285a0856582a0523180825081502150
private theorem box36653_13_gram208_checked : box36653_13_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram207_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram208_run (by decide +kernel)

private def box36653_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram207_right.bind (run row36653Orientation.signs 6 0x618461206052405181502150))).map Grid.toRows)
private def box36653_13_gram209_run0 : Option (Grid 11) := box36653_13_gram209_run0Rows.map Grid.ofRows
private theorem box36653_13_gram209_run0_eq : (box36653_13_gram207_right.bind (run row36653Orientation.signs 6 0x618461206052405181502150)) = box36653_13_gram209_run0 := by decide +kernel

private theorem box36653_13_gram209_run : box36653_13_gram207_right.bind (run row36653Orientation.signs 6 0x618461206052405181502150) = box36653_13_gram209_run0 :=
  box36653_13_gram209_run0_eq

private def box36653_13_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram209_run0 0 0 0 8 (64079977208826) false).map Grid.toRows)
private def box36653_13_gram209_left : Option (Grid 11) := box36653_13_gram209_leftRows.map Grid.ofRows
private theorem box36653_13_gram209_left_eq : splitChild? row36653Orientation.signs box36653_13_gram209_run0 0 0 0 8 (64079977208826) false = box36653_13_gram209_left := by decide +kernel

private def box36653_13_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram209_run0 0 0 0 8 (64079977208826) true).map Grid.toRows)
private def box36653_13_gram209_right : Option (Grid 11) := box36653_13_gram209_rightRows.map Grid.ofRows
private theorem box36653_13_gram209_right_eq : splitChild? row36653Orientation.signs box36653_13_gram209_run0 0 0 0 8 (64079977208826) true = box36653_13_gram209_right := by decide +kernel

private def box36653_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram209_left.bind (run row36653Orientation.signs 8 0x6321321021866184643143806180318082508150))).map Grid.toRows)
private def box36653_13_gram210_run0 : Option (Grid 11) := box36653_13_gram210_run0Rows.map Grid.ofRows
private theorem box36653_13_gram210_run0_eq : (box36653_13_gram209_left.bind (run row36653Orientation.signs 8 0x6321321021866184643143806180318082508150)) = box36653_13_gram210_run0 := by decide +kernel

private def box36653_13_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram210_run0.bind (run row36653Orientation.signs 2 0x63213210))).map Grid.toRows)
private def box36653_13_gram210_run8 : Option (Grid 11) := box36653_13_gram210_run8Rows.map Grid.ofRows
private theorem box36653_13_gram210_run8_eq : (box36653_13_gram210_run0.bind (run row36653Orientation.signs 2 0x63213210)) = box36653_13_gram210_run8 := by decide +kernel

private theorem box36653_13_gram210_run : box36653_13_gram209_left.bind (run row36653Orientation.signs 10 0x6321321021866184643143806180318082508150) = box36653_13_gram210_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6321321021866184643143806180318082508150 box36653_13_gram210_run0_eq (box36653_13_gram210_run8_eq)

def box36653_13_gram210 : Tree 11 := .close 10 0x6321321021866184643143806180318082508150
private theorem box36653_13_gram210_checked : box36653_13_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram209_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram210_run (by decide +kernel)

private def box36653_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram209_right.bind (run row36653Orientation.signs 8 0x826181608210618464314380618031808150))).map Grid.toRows)
private def box36653_13_gram211_run0 : Option (Grid 11) := box36653_13_gram211_run0Rows.map Grid.ofRows
private theorem box36653_13_gram211_run0_eq : (box36653_13_gram209_right.bind (run row36653Orientation.signs 8 0x826181608210618464314380618031808150)) = box36653_13_gram211_run0 := by decide +kernel

private def box36653_13_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram211_run0.bind (run row36653Orientation.signs 1 0x8261))).map Grid.toRows)
private def box36653_13_gram211_run8 : Option (Grid 11) := box36653_13_gram211_run8Rows.map Grid.ofRows
private theorem box36653_13_gram211_run8_eq : (box36653_13_gram211_run0.bind (run row36653Orientation.signs 1 0x8261)) = box36653_13_gram211_run8 := by decide +kernel

private theorem box36653_13_gram211_run : box36653_13_gram209_right.bind (run row36653Orientation.signs 9 0x826181608210618464314380618031808150) = box36653_13_gram211_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x826181608210618464314380618031808150 box36653_13_gram211_run0_eq (box36653_13_gram211_run8_eq)

def box36653_13_gram211 : Tree 11 := .close 9 0x826181608210618464314380618031808150
private theorem box36653_13_gram211_checked : box36653_13_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram209_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram211_run (by decide +kernel)

def box36653_13_gram209 : Tree 11 := .split 6 0x618461206052405181502150 0 8 (64079977208826) box36653_13_gram210 box36653_13_gram211
private theorem box36653_13_gram209_checked : box36653_13_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram207_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram209_run box36653_13_gram209_left_eq box36653_13_gram209_right_eq box36653_13_gram210_checked box36653_13_gram211_checked

def box36653_13_gram207 : Tree 11 := .split 4 0x605265a853a8a285 0 5 (138346814106349) box36653_13_gram208 box36653_13_gram209
private theorem box36653_13_gram207_checked : box36653_13_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram206_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram207_run box36653_13_gram207_left_eq box36653_13_gram207_right_eq box36653_13_gram208_checked box36653_13_gram209_checked

private def box36653_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram206_right.bind (run row36653Orientation.signs 8 0xa085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_13_gram212_run0 : Option (Grid 11) := box36653_13_gram212_run0Rows.map Grid.ofRows
private theorem box36653_13_gram212_run0_eq : (box36653_13_gram206_right.bind (run row36653Orientation.signs 8 0xa085a05253805310a285318082508150)) = box36653_13_gram212_run0 := by decide +kernel

private theorem box36653_13_gram212_run : box36653_13_gram206_right.bind (run row36653Orientation.signs 8 0xa085a05253805310a285318082508150) = box36653_13_gram212_run0 :=
  box36653_13_gram212_run0_eq

private def box36653_13_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram212_run0 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram212_left : Option (Grid 11) := box36653_13_gram212_leftRows.map Grid.ofRows
private theorem box36653_13_gram212_left_eq : splitChild? row36653Orientation.signs box36653_13_gram212_run0 0 0 0 5 (138346814106349) false = box36653_13_gram212_left := by decide +kernel

private def box36653_13_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram212_run0 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram212_right : Option (Grid 11) := box36653_13_gram212_rightRows.map Grid.ofRows
private theorem box36653_13_gram212_right_eq : splitChild? row36653Orientation.signs box36653_13_gram212_run0 0 0 0 5 (138346814106349) true = box36653_13_gram212_right := by decide +kernel

private def box36653_13_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram212_left.bind (run row36653Orientation.signs 4 0x80a5a083a350a085))).map Grid.toRows)
private def box36653_13_gram213_run0 : Option (Grid 11) := box36653_13_gram213_run0Rows.map Grid.ofRows
private theorem box36653_13_gram213_run0_eq : (box36653_13_gram212_left.bind (run row36653Orientation.signs 4 0x80a5a083a350a085)) = box36653_13_gram213_run0 := by decide +kernel

private theorem box36653_13_gram213_run : box36653_13_gram212_left.bind (run row36653Orientation.signs 4 0x80a5a083a350a085) = box36653_13_gram213_run0 :=
  box36653_13_gram213_run0_eq

def box36653_13_gram213 : Tree 11 := .close 4 0x80a5a083a350a085
private theorem box36653_13_gram213_checked : box36653_13_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram212_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram213_run (by decide +kernel)

private def box36653_13_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram212_right.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_13_gram214_run0 : Option (Grid 11) := box36653_13_gram214_run0Rows.map Grid.ofRows
private theorem box36653_13_gram214_run0_eq : (box36653_13_gram212_right.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_13_gram214_run0 := by decide +kernel

private theorem box36653_13_gram214_run : box36653_13_gram212_right.bind (run row36653Orientation.signs 3 0x80a5a083a350) = box36653_13_gram214_run0 :=
  box36653_13_gram214_run0_eq

def box36653_13_gram214 : Tree 11 := .close 3 0x80a5a083a350
private theorem box36653_13_gram214_checked : box36653_13_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram212_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram214_run (by decide +kernel)

def box36653_13_gram212 : Tree 11 := .split 8 0xa085a05253805310a285318082508150 0 5 (138346814106349) box36653_13_gram213 box36653_13_gram214
private theorem box36653_13_gram212_checked : box36653_13_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram206_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram212_run box36653_13_gram212_left_eq box36653_13_gram212_right_eq box36653_13_gram213_checked box36653_13_gram214_checked

def box36653_13_gram206 : Tree 11 := .split 0 0x0 5 8 (-125969007956764) box36653_13_gram207 box36653_13_gram212
private theorem box36653_13_gram206_checked : box36653_13_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram205_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram206_run box36653_13_gram206_left_eq box36653_13_gram206_right_eq box36653_13_gram207_checked box36653_13_gram212_checked

private def box36653_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram205_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_13_gram215_run0 : Option (Grid 11) := box36653_13_gram215_run0Rows.map Grid.ofRows
private theorem box36653_13_gram215_run0_eq : (box36653_13_gram205_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_13_gram215_run0 := by decide +kernel

private theorem box36653_13_gram215_run : box36653_13_gram205_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_13_gram215_run0 :=
  box36653_13_gram215_run0_eq

private def box36653_13_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram215_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram215_left : Option (Grid 11) := box36653_13_gram215_leftRows.map Grid.ofRows
private theorem box36653_13_gram215_left_eq : splitChild? row36653Orientation.signs box36653_13_gram215_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram215_left := by decide +kernel

private def box36653_13_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram215_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram215_right : Option (Grid 11) := box36653_13_gram215_rightRows.map Grid.ofRows
private theorem box36653_13_gram215_right_eq : splitChild? row36653Orientation.signs box36653_13_gram215_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram215_right := by decide +kernel

private def box36653_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram215_left.bind (run row36653Orientation.signs 6 0xa052a2856052821065a88150))).map Grid.toRows)
private def box36653_13_gram216_run0 : Option (Grid 11) := box36653_13_gram216_run0Rows.map Grid.ofRows
private theorem box36653_13_gram216_run0_eq : (box36653_13_gram215_left.bind (run row36653Orientation.signs 6 0xa052a2856052821065a88150)) = box36653_13_gram216_run0 := by decide +kernel

private theorem box36653_13_gram216_run : box36653_13_gram215_left.bind (run row36653Orientation.signs 6 0xa052a2856052821065a88150) = box36653_13_gram216_run0 :=
  box36653_13_gram216_run0_eq

private def box36653_13_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram216_run0 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram216_left : Option (Grid 11) := box36653_13_gram216_leftRows.map Grid.ofRows
private theorem box36653_13_gram216_left_eq : splitChild? row36653Orientation.signs box36653_13_gram216_run0 0 0 0 5 (138346814106349) false = box36653_13_gram216_left := by decide +kernel

private def box36653_13_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram216_run0 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram216_right : Option (Grid 11) := box36653_13_gram216_rightRows.map Grid.ofRows
private theorem box36653_13_gram216_right_eq : splitChild? row36653Orientation.signs box36653_13_gram216_run0 0 0 0 5 (138346814106349) true = box36653_13_gram216_right := by decide +kernel

private def box36653_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram216_left.bind (run row36653Orientation.signs 8 0x428664a0a052a685a285658282104251405181502150))).map Grid.toRows)
private def box36653_13_gram217_run0 : Option (Grid 11) := box36653_13_gram217_run0Rows.map Grid.ofRows
private theorem box36653_13_gram217_run0_eq : (box36653_13_gram216_left.bind (run row36653Orientation.signs 8 0x428664a0a052a685a285658282104251405181502150)) = box36653_13_gram217_run0 := by decide +kernel

private def box36653_13_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram217_run0.bind (run row36653Orientation.signs 3 0x428664a0a052))).map Grid.toRows)
private def box36653_13_gram217_run8 : Option (Grid 11) := box36653_13_gram217_run8Rows.map Grid.ofRows
private theorem box36653_13_gram217_run8_eq : (box36653_13_gram217_run0.bind (run row36653Orientation.signs 3 0x428664a0a052)) = box36653_13_gram217_run8 := by decide +kernel

private theorem box36653_13_gram217_run : box36653_13_gram216_left.bind (run row36653Orientation.signs 11 0x428664a0a052a685a285658282104251405181502150) = box36653_13_gram217_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x428664a0a052a685a285658282104251405181502150 box36653_13_gram217_run0_eq (box36653_13_gram217_run8_eq)

private def box36653_13_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram217_run8 0 0 0 8 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram217_left : Option (Grid 11) := box36653_13_gram217_leftRows.map Grid.ofRows
private theorem box36653_13_gram217_left_eq : splitChild? row36653Orientation.signs box36653_13_gram217_run8 0 0 0 8 (88835589508000) false = box36653_13_gram217_left := by decide +kernel

private def box36653_13_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram217_run8 0 0 0 8 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram217_right : Option (Grid 11) := box36653_13_gram217_rightRows.map Grid.ofRows
private theorem box36653_13_gram217_right_eq : splitChild? row36653Orientation.signs box36653_13_gram217_run8 0 0 0 8 (88835589508000) true = box36653_13_gram217_right := by decide +kernel

private def box36653_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram217_left.bind (run row36653Orientation.signs 8 0xa85050a8a085a083a342438032808250))).map Grid.toRows)
private def box36653_13_gram218_run0 : Option (Grid 11) := box36653_13_gram218_run0Rows.map Grid.ofRows
private theorem box36653_13_gram218_run0_eq : (box36653_13_gram217_left.bind (run row36653Orientation.signs 8 0xa85050a8a085a083a342438032808250)) = box36653_13_gram218_run0 := by decide +kernel

private theorem box36653_13_gram218_run : box36653_13_gram217_left.bind (run row36653Orientation.signs 8 0xa85050a8a085a083a342438032808250) = box36653_13_gram218_run0 :=
  box36653_13_gram218_run0_eq

def box36653_13_gram218 : Tree 11 := .close 8 0xa85050a8a085a083a342438032808250
private theorem box36653_13_gram218_checked : box36653_13_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram217_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram218_run (by decide +kernel)

private def box36653_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram217_right.bind (run row36653Orientation.signs 7 0xa850a085a054a083a34254804380))).map Grid.toRows)
private def box36653_13_gram219_run0 : Option (Grid 11) := box36653_13_gram219_run0Rows.map Grid.ofRows
private theorem box36653_13_gram219_run0_eq : (box36653_13_gram217_right.bind (run row36653Orientation.signs 7 0xa850a085a054a083a34254804380)) = box36653_13_gram219_run0 := by decide +kernel

private theorem box36653_13_gram219_run : box36653_13_gram217_right.bind (run row36653Orientation.signs 7 0xa850a085a054a083a34254804380) = box36653_13_gram219_run0 :=
  box36653_13_gram219_run0_eq

def box36653_13_gram219 : Tree 11 := .close 7 0xa850a085a054a083a34254804380
private theorem box36653_13_gram219_checked : box36653_13_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram217_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram219_run (by decide +kernel)

def box36653_13_gram217 : Tree 11 := .split 11 0x428664a0a052a685a285658282104251405181502150 0 8 (88835589508000) box36653_13_gram218 box36653_13_gram219
private theorem box36653_13_gram217_checked : box36653_13_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram216_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram217_run box36653_13_gram217_left_eq box36653_13_gram217_right_eq box36653_13_gram218_checked box36653_13_gram219_checked

private def box36653_13_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram216_right.bind (run row36653Orientation.signs 8 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083a3424286a685a285a154a054643164a0548043806520612031208210a685408561846052425140513180815021506520))).map Grid.toRows)
private def box36653_13_gram220_run0 : Option (Grid 11) := box36653_13_gram220_run0Rows.map Grid.ofRows
private theorem box36653_13_gram220_run0_eq : (box36653_13_gram216_right.bind (run row36653Orientation.signs 8 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083a3424286a685a285a154a054643164a0548043806520612031208210a685408561846052425140513180815021506520)) = box36653_13_gram220_run0 := by decide +kernel

private def box36653_13_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram220_run0.bind (run row36653Orientation.signs 8 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083a3424286a685a285a154a054643164a0548043806520612031208210a6854085))).map Grid.toRows)
private def box36653_13_gram220_run8 : Option (Grid 11) := box36653_13_gram220_run8Rows.map Grid.ofRows
private theorem box36653_13_gram220_run8_eq : (box36653_13_gram220_run0.bind (run row36653Orientation.signs 8 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083a3424286a685a285a154a054643164a0548043806520612031208210a6854085)) = box36653_13_gram220_run8 := by decide +kernel

private def box36653_13_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram220_run8.bind (run row36653Orientation.signs 8 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083a3424286a685a285a154a054643164a0))).map Grid.toRows)
private def box36653_13_gram220_run16 : Option (Grid 11) := box36653_13_gram220_run16Rows.map Grid.ofRows
private theorem box36653_13_gram220_run16_eq : (box36653_13_gram220_run8.bind (run row36653Orientation.signs 8 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083a3424286a685a285a154a054643164a0)) = box36653_13_gram220_run16 := by decide +kernel

private def box36653_13_gram220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram220_run16.bind (run row36653Orientation.signs 8 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083))).map Grid.toRows)
private def box36653_13_gram220_run24 : Option (Grid 11) := box36653_13_gram220_run24Rows.map Grid.ofRows
private theorem box36653_13_gram220_run24_eq : (box36653_13_gram220_run16.bind (run row36653Orientation.signs 8 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083)) = box36653_13_gram220_run24 := by decide +kernel

private def box36653_13_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram220_run24.bind (run row36653Orientation.signs 6 0x542154a042a0a45054104286))).map Grid.toRows)
private def box36653_13_gram220_run32 : Option (Grid 11) := box36653_13_gram220_run32Rows.map Grid.ofRows
private theorem box36653_13_gram220_run32_eq : (box36653_13_gram220_run24.bind (run row36653Orientation.signs 6 0x542154a042a0a45054104286)) = box36653_13_gram220_run32 := by decide +kernel

private theorem box36653_13_gram220_run : box36653_13_gram216_right.bind (run row36653Orientation.signs 38 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083a3424286a685a285a154a054643164a0548043806520612031208210a685408561846052425140513180815021506520) = box36653_13_gram220_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083a3424286a685a285a154a054643164a0548043806520612031208210a685408561846052425140513180815021506520 box36653_13_gram220_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083a3424286a685a285a154a054643164a0548043806520612031208210a6854085 box36653_13_gram220_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083a3424286a685a285a154a054643164a0 box36653_13_gram220_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083 box36653_13_gram220_run24_eq (box36653_13_gram220_run32_eq))))

def box36653_13_gram220 : Tree 11 := .close 38 0x542154a042a0a45054104286a085a08340a2a05164a0a360a120a083a3424286a685a285a154a054643164a0548043806520612031208210a685408561846052425140513180815021506520
private theorem box36653_13_gram220_checked : box36653_13_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram216_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram220_run (by decide +kernel)

def box36653_13_gram216 : Tree 11 := .split 6 0xa052a2856052821065a88150 0 5 (138346814106349) box36653_13_gram217 box36653_13_gram220
private theorem box36653_13_gram216_checked : box36653_13_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram215_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram216_run box36653_13_gram216_left_eq box36653_13_gram216_right_eq box36653_13_gram217_checked box36653_13_gram220_checked

private theorem box36653_13_gram221_run : box36653_13_gram215_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram215_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram215_right

private def box36653_13_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram215_right 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram221_left : Option (Grid 11) := box36653_13_gram221_leftRows.map Grid.ofRows
private theorem box36653_13_gram221_left_eq : splitChild? row36653Orientation.signs box36653_13_gram215_right 0 0 0 5 (138346814106349) false = box36653_13_gram221_left := by decide +kernel

private def box36653_13_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram215_right 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram221_right : Option (Grid 11) := box36653_13_gram221_rightRows.map Grid.ofRows
private theorem box36653_13_gram221_right_eq : splitChild? row36653Orientation.signs box36653_13_gram215_right 0 0 0 5 (138346814106349) true = box36653_13_gram221_right := by decide +kernel

private def box36653_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram221_left.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_13_gram222_run0 : Option (Grid 11) := box36653_13_gram222_run0Rows.map Grid.ofRows
private theorem box36653_13_gram222_run0_eq : (box36653_13_gram221_left.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150)) = box36653_13_gram222_run0 := by decide +kernel

private def box36653_13_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram222_run0.bind (run row36653Orientation.signs 2 0xa083a350))).map Grid.toRows)
private def box36653_13_gram222_run8 : Option (Grid 11) := box36653_13_gram222_run8Rows.map Grid.ofRows
private theorem box36653_13_gram222_run8_eq : (box36653_13_gram222_run0.bind (run row36653Orientation.signs 2 0xa083a350)) = box36653_13_gram222_run8 := by decide +kernel

private theorem box36653_13_gram222_run : box36653_13_gram221_left.bind (run row36653Orientation.signs 10 0xa083a350a085a05253805310a285318082508150) = box36653_13_gram222_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a350a085a05253805310a285318082508150 box36653_13_gram222_run0_eq (box36653_13_gram222_run8_eq)

def box36653_13_gram222 : Tree 11 := .close 10 0xa083a350a085a05253805310a285318082508150
private theorem box36653_13_gram222_checked : box36653_13_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram221_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram222_run (by decide +kernel)

private def box36653_13_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram221_right.bind (run row36653Orientation.signs 8 0x83a0a380a34080a5a083a350a085a052538043805310a2854051318082508150))).map Grid.toRows)
private def box36653_13_gram223_run0 : Option (Grid 11) := box36653_13_gram223_run0Rows.map Grid.ofRows
private theorem box36653_13_gram223_run0_eq : (box36653_13_gram221_right.bind (run row36653Orientation.signs 8 0x83a0a380a34080a5a083a350a085a052538043805310a2854051318082508150)) = box36653_13_gram223_run0 := by decide +kernel

private def box36653_13_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram223_run0.bind (run row36653Orientation.signs 8 0x83a0a380a34080a5a083a350a085a052))).map Grid.toRows)
private def box36653_13_gram223_run8 : Option (Grid 11) := box36653_13_gram223_run8Rows.map Grid.ofRows
private theorem box36653_13_gram223_run8_eq : (box36653_13_gram223_run0.bind (run row36653Orientation.signs 8 0x83a0a380a34080a5a083a350a085a052)) = box36653_13_gram223_run8 := by decide +kernel

private theorem box36653_13_gram223_run : box36653_13_gram221_right.bind (run row36653Orientation.signs 16 0x83a0a380a34080a5a083a350a085a052538043805310a2854051318082508150) = box36653_13_gram223_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x83a0a380a34080a5a083a350a085a052538043805310a2854051318082508150 box36653_13_gram223_run0_eq (box36653_13_gram223_run8_eq)

def box36653_13_gram223 : Tree 11 := .close 16 0x83a0a380a34080a5a083a350a085a052538043805310a2854051318082508150
private theorem box36653_13_gram223_checked : box36653_13_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram221_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram223_run (by decide +kernel)

def box36653_13_gram221 : Tree 11 := .split 0 0x0 0 5 (138346814106349) box36653_13_gram222 box36653_13_gram223
private theorem box36653_13_gram221_checked : box36653_13_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram215_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram221_run box36653_13_gram221_left_eq box36653_13_gram221_right_eq box36653_13_gram222_checked box36653_13_gram223_checked

def box36653_13_gram215 : Tree 11 := .split 1 0xa083 5 8 (-125969007956764) box36653_13_gram216 box36653_13_gram221
private theorem box36653_13_gram215_checked : box36653_13_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram205_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram215_run box36653_13_gram215_left_eq box36653_13_gram215_right_eq box36653_13_gram216_checked box36653_13_gram221_checked

def box36653_13_gram205 : Tree 11 := .split 0 0x0 0 8 (76457783358413) box36653_13_gram206 box36653_13_gram215
private theorem box36653_13_gram205_checked : box36653_13_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram195_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram205_run box36653_13_gram205_left_eq box36653_13_gram205_right_eq box36653_13_gram206_checked box36653_13_gram215_checked

def box36653_13_gram195 : Tree 11 := .split 0 0x0 0 5 (125969007956762) box36653_13_gram196 box36653_13_gram205
private theorem box36653_13_gram195_checked : box36653_13_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram185_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram195_run box36653_13_gram195_left_eq box36653_13_gram195_right_eq box36653_13_gram196_checked box36653_13_gram205_checked

def box36653_13_gram185 : Tree 11 := .split 1 0xa083 5 8 (-150724620255938) box36653_13_gram186 box36653_13_gram195
private theorem box36653_13_gram185_checked : box36653_13_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram167_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram185_run box36653_13_gram185_left_eq box36653_13_gram185_right_eq box36653_13_gram186_checked box36653_13_gram195_checked

def box36653_13_gram167 : Tree 11 := .split 1 0x2150 0 8 (51702171059239) box36653_13_gram168 box36653_13_gram185
theorem box36653_13_gram167_checked : box36653_13_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram166_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram167_run box36653_13_gram167_left_eq box36653_13_gram167_right_eq box36653_13_gram168_checked box36653_13_gram185_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
