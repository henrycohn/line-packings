module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

/-! # Gram checks for row 36653 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram120_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram121_run0 : Option (Grid 11) := box36653_4_gram121_run0Rows.map Grid.ofRows
private theorem box36653_4_gram121_run0_eq : (box36653_4_gram120_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram121_run0 := by decide +kernel

private theorem box36653_4_gram121_run : box36653_4_gram120_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram121_run0 :=
  box36653_4_gram121_run0_eq

private def box36653_4_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram121_run0 0 0 0 8 (42575925275774) false).map Grid.toRows)
private def box36653_4_gram121_left : Option (Grid 11) := box36653_4_gram121_leftRows.map Grid.ofRows
private theorem box36653_4_gram121_left_eq : splitChild? row36653Orientation.signs box36653_4_gram121_run0 0 0 0 8 (42575925275774) false = box36653_4_gram121_left := by decide +kernel

private def box36653_4_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram121_run0 0 0 0 8 (42575925275774) true).map Grid.toRows)
private def box36653_4_gram121_right : Option (Grid 11) := box36653_4_gram121_rightRows.map Grid.ofRows
private theorem box36653_4_gram121_right_eq : splitChild? row36653Orientation.signs box36653_4_gram121_run0 0 0 0 8 (42575925275774) true = box36653_4_gram121_right := by decide +kernel

private def box36653_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram121_left.bind (run row36653Orientation.signs 6 0x603253103210a08360833180))).map Grid.toRows)
private def box36653_4_gram122_run0 : Option (Grid 11) := box36653_4_gram122_run0Rows.map Grid.ofRows
private theorem box36653_4_gram122_run0_eq : (box36653_4_gram121_left.bind (run row36653Orientation.signs 6 0x603253103210a08360833180)) = box36653_4_gram122_run0 := by decide +kernel

private theorem box36653_4_gram122_run : box36653_4_gram121_left.bind (run row36653Orientation.signs 6 0x603253103210a08360833180) = box36653_4_gram122_run0 :=
  box36653_4_gram122_run0_eq

private def box36653_4_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram122_run0 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram122_left : Option (Grid 11) := box36653_4_gram122_leftRows.map Grid.ofRows
private theorem box36653_4_gram122_left_eq : splitChild? row36653Orientation.signs box36653_4_gram122_run0 0 0 5 8 (-145103347932144) false = box36653_4_gram122_left := by decide +kernel

private def box36653_4_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram122_run0 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram122_right : Option (Grid 11) := box36653_4_gram122_rightRows.map Grid.ofRows
private theorem box36653_4_gram122_right_eq : splitChild? row36653Orientation.signs box36653_4_gram122_run0 0 0 5 8 (-145103347932144) true = box36653_4_gram122_right := by decide +kernel

private def box36653_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram122_left.bind (run row36653Orientation.signs 8 0xa650652050a880a560a4a0636052a0516530a12053a8a254a154a063a3605410421042a64286408664a0a680a052a2856052821065a881a5))).map Grid.toRows)
private def box36653_4_gram123_run0 : Option (Grid 11) := box36653_4_gram123_run0Rows.map Grid.ofRows
private theorem box36653_4_gram123_run0_eq : (box36653_4_gram122_left.bind (run row36653Orientation.signs 8 0xa650652050a880a560a4a0636052a0516530a12053a8a254a154a063a3605410421042a64286408664a0a680a052a2856052821065a881a5)) = box36653_4_gram123_run0 := by decide +kernel

private def box36653_4_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram123_run0.bind (run row36653Orientation.signs 8 0xa650652050a880a560a4a0636052a0516530a12053a8a254a154a063a3605410421042a642864086))).map Grid.toRows)
private def box36653_4_gram123_run8 : Option (Grid 11) := box36653_4_gram123_run8Rows.map Grid.ofRows
private theorem box36653_4_gram123_run8_eq : (box36653_4_gram123_run0.bind (run row36653Orientation.signs 8 0xa650652050a880a560a4a0636052a0516530a12053a8a254a154a063a3605410421042a642864086)) = box36653_4_gram123_run8 := by decide +kernel

private def box36653_4_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram123_run8.bind (run row36653Orientation.signs 8 0xa650652050a880a560a4a0636052a0516530a12053a8a254))).map Grid.toRows)
private def box36653_4_gram123_run16 : Option (Grid 11) := box36653_4_gram123_run16Rows.map Grid.ofRows
private theorem box36653_4_gram123_run16_eq : (box36653_4_gram123_run8.bind (run row36653Orientation.signs 8 0xa650652050a880a560a4a0636052a0516530a12053a8a254)) = box36653_4_gram123_run16 := by decide +kernel

private def box36653_4_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram123_run16.bind (run row36653Orientation.signs 4 0xa650652050a880a5))).map Grid.toRows)
private def box36653_4_gram123_run24 : Option (Grid 11) := box36653_4_gram123_run24Rows.map Grid.ofRows
private theorem box36653_4_gram123_run24_eq : (box36653_4_gram123_run16.bind (run row36653Orientation.signs 4 0xa650652050a880a5)) = box36653_4_gram123_run24 := by decide +kernel

private theorem box36653_4_gram123_run : box36653_4_gram122_left.bind (run row36653Orientation.signs 28 0xa650652050a880a560a4a0636052a0516530a12053a8a254a154a063a3605410421042a64286408664a0a680a052a2856052821065a881a5) = box36653_4_gram123_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0xa650652050a880a560a4a0636052a0516530a12053a8a254a154a063a3605410421042a64286408664a0a680a052a2856052821065a881a5 box36653_4_gram123_run0_eq (run_from_eq row36653Orientation.signs 8 12 0xa650652050a880a560a4a0636052a0516530a12053a8a254a154a063a3605410421042a642864086 box36653_4_gram123_run8_eq (run_from_eq row36653Orientation.signs 8 4 0xa650652050a880a560a4a0636052a0516530a12053a8a254 box36653_4_gram123_run16_eq (box36653_4_gram123_run24_eq)))

def box36653_4_gram123 : Tree 11 := .close 28 0xa650652050a880a560a4a0636052a0516530a12053a8a254a154a063a3605410421042a64286408664a0a680a052a2856052821065a881a5
private theorem box36653_4_gram123_checked : box36653_4_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram122_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram123_run (by decide +kernel)

private theorem box36653_4_gram124_run : box36653_4_gram122_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram122_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram122_right

private def box36653_4_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram122_right 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram124_left : Option (Grid 11) := box36653_4_gram124_leftRows.map Grid.ofRows
private theorem box36653_4_gram124_left_eq : splitChild? row36653Orientation.signs box36653_4_gram122_right 0 0 5 8 (-119471492268052) false = box36653_4_gram124_left := by decide +kernel

private def box36653_4_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram122_right 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram124_right : Option (Grid 11) := box36653_4_gram124_rightRows.map Grid.ofRows
private theorem box36653_4_gram124_right_eq : splitChild? row36653Orientation.signs box36653_4_gram122_right 0 0 5 8 (-119471492268052) true = box36653_4_gram124_right := by decide +kernel

private def box36653_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram124_left.bind (run row36653Orientation.signs 8 0x605350415360653053a854a640a6a365a6806580a380a685a08560856582a05260528250821065a8a2858150))).map Grid.toRows)
private def box36653_4_gram125_run0 : Option (Grid 11) := box36653_4_gram125_run0Rows.map Grid.ofRows
private theorem box36653_4_gram125_run0_eq : (box36653_4_gram124_left.bind (run row36653Orientation.signs 8 0x605350415360653053a854a640a6a365a6806580a380a685a08560856582a05260528250821065a8a2858150)) = box36653_4_gram125_run0 := by decide +kernel

private def box36653_4_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram125_run0.bind (run row36653Orientation.signs 8 0x605350415360653053a854a640a6a365a6806580a380a685a0856085))).map Grid.toRows)
private def box36653_4_gram125_run8 : Option (Grid 11) := box36653_4_gram125_run8Rows.map Grid.ofRows
private theorem box36653_4_gram125_run8_eq : (box36653_4_gram125_run0.bind (run row36653Orientation.signs 8 0x605350415360653053a854a640a6a365a6806580a380a685a0856085)) = box36653_4_gram125_run8 := by decide +kernel

private def box36653_4_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram125_run8.bind (run row36653Orientation.signs 6 0x605350415360653053a854a6))).map Grid.toRows)
private def box36653_4_gram125_run16 : Option (Grid 11) := box36653_4_gram125_run16Rows.map Grid.ofRows
private theorem box36653_4_gram125_run16_eq : (box36653_4_gram125_run8.bind (run row36653Orientation.signs 6 0x605350415360653053a854a6)) = box36653_4_gram125_run16 := by decide +kernel

private theorem box36653_4_gram125_run : box36653_4_gram124_left.bind (run row36653Orientation.signs 22 0x605350415360653053a854a640a6a365a6806580a380a685a08560856582a05260528250821065a8a2858150) = box36653_4_gram125_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x605350415360653053a854a640a6a365a6806580a380a685a08560856582a05260528250821065a8a2858150 box36653_4_gram125_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x605350415360653053a854a640a6a365a6806580a380a685a0856085 box36653_4_gram125_run8_eq (box36653_4_gram125_run16_eq))

def box36653_4_gram125 : Tree 11 := .close 22 0x605350415360653053a854a640a6a365a6806580a380a685a08560856582a05260528250821065a8a2858150
private theorem box36653_4_gram125_checked : box36653_4_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram124_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram125_run (by decide +kernel)

private def box36653_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram124_right.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8a685a365653253a8a685a380a1806520a0856085a0626520a6856085652060856032652053103210a285608531808150))).map Grid.toRows)
private def box36653_4_gram126_run0 : Option (Grid 11) := box36653_4_gram126_run0Rows.map Grid.ofRows
private theorem box36653_4_gram126_run0_eq : (box36653_4_gram124_right.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8a685a365653253a8a685a380a1806520a0856085a0626520a6856085652060856032652053103210a285608531808150)) = box36653_4_gram126_run0 := by decide +kernel

private def box36653_4_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram126_run0.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8a685a365653253a8a685a380a1806520a0856085a0626520a685608565206085))).map Grid.toRows)
private def box36653_4_gram126_run8 : Option (Grid 11) := box36653_4_gram126_run8Rows.map Grid.ofRows
private theorem box36653_4_gram126_run8_eq : (box36653_4_gram126_run0.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8a685a365653253a8a685a380a1806520a0856085a0626520a685608565206085)) = box36653_4_gram126_run8 := by decide +kernel

private def box36653_4_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram126_run8.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8a685a365653253a8a685a380a1806520))).map Grid.toRows)
private def box36653_4_gram126_run16 : Option (Grid 11) := box36653_4_gram126_run16Rows.map Grid.ofRows
private theorem box36653_4_gram126_run16_eq : (box36653_4_gram126_run8.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8a685a365653253a8a685a380a1806520)) = box36653_4_gram126_run16 := by decide +kernel

private def box36653_4_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram126_run16.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8))).map Grid.toRows)
private def box36653_4_gram126_run24 : Option (Grid 11) := box36653_4_gram126_run24Rows.map Grid.ofRows
private theorem box36653_4_gram126_run24_eq : (box36653_4_gram126_run16.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8)) = box36653_4_gram126_run24 := by decide +kernel

private def box36653_4_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram126_run24.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a3656053))).map Grid.toRows)
private def box36653_4_gram126_run32 : Option (Grid 11) := box36653_4_gram126_run32Rows.map Grid.ofRows
private theorem box36653_4_gram126_run32_eq : (box36653_4_gram126_run24.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a3656053)) = box36653_4_gram126_run32 := by decide +kernel

private def box36653_4_gram126_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram126_run32.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210a685a165316560a46184653240513250))).map Grid.toRows)
private def box36653_4_gram126_run40 : Option (Grid 11) := box36653_4_gram126_run40Rows.map Grid.ofRows
private theorem box36653_4_gram126_run40_eq : (box36653_4_gram126_run32.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210a685a165316560a46184653240513250)) = box36653_4_gram126_run40 := by decide +kernel

private def box36653_4_gram126_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram126_run40.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210))).map Grid.toRows)
private def box36653_4_gram126_run48 : Option (Grid 11) := box36653_4_gram126_run48Rows.map Grid.ofRows
private theorem box36653_4_gram126_run48_eq : (box36653_4_gram126_run40.bind (run row36653Orientation.signs 8 0x312021a6a685a165316561a46532612053103210)) = box36653_4_gram126_run48 := by decide +kernel

private def box36653_4_gram126_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram126_run48.bind (run row36653Orientation.signs 2 0x312021a6))).map Grid.toRows)
private def box36653_4_gram126_run56 : Option (Grid 11) := box36653_4_gram126_run56Rows.map Grid.ofRows
private theorem box36653_4_gram126_run56_eq : (box36653_4_gram126_run48.bind (run row36653Orientation.signs 2 0x312021a6)) = box36653_4_gram126_run56 := by decide +kernel

private theorem box36653_4_gram126_run : box36653_4_gram124_right.bind (run row36653Orientation.signs 58 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8a685a365653253a8a685a380a1806520a0856085a0626520a6856085652060856032652053103210a285608531808150) = box36653_4_gram126_run56 :=
  run_from_eq row36653Orientation.signs 8 50 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8a685a365653253a8a685a380a1806520a0856085a0626520a6856085652060856032652053103210a285608531808150 box36653_4_gram126_run0_eq (run_from_eq row36653Orientation.signs 8 42 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8a685a365653253a8a685a380a1806520a0856085a0626520a685608565206085 box36653_4_gram126_run8_eq (run_from_eq row36653Orientation.signs 8 34 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8a685a365653253a8a685a380a1806520 box36653_4_gram126_run16_eq (run_from_eq row36653Orientation.signs 8 26 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8 box36653_4_gram126_run24_eq (run_from_eq row36653Orientation.signs 8 18 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a3656053 box36653_4_gram126_run32_eq (run_from_eq row36653Orientation.signs 8 10 0x312021a6a685a165316561a46532612053103210a685a165316560a46184653240513250 box36653_4_gram126_run40_eq (run_from_eq row36653Orientation.signs 8 2 0x312021a6a685a165316561a46532612053103210 box36653_4_gram126_run48_eq (box36653_4_gram126_run56_eq)))))))

def box36653_4_gram126 : Tree 11 := .close 58 0x312021a6a685a165316561a46532612053103210a685a165316560a461846532405132506120531064a853a854a6a685a365605331526532325053a8a3656532a68053a8a685a365653253a8a685a380a1806520a0856085a0626520a6856085652060856032652053103210a285608531808150
private theorem box36653_4_gram126_checked : box36653_4_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram124_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram126_run (by decide +kernel)

def box36653_4_gram124 : Tree 11 := .split 0 0x0 5 8 (-119471492268052) box36653_4_gram125 box36653_4_gram126
private theorem box36653_4_gram124_checked : box36653_4_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram122_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram124_run box36653_4_gram124_left_eq box36653_4_gram124_right_eq box36653_4_gram125_checked box36653_4_gram126_checked

def box36653_4_gram122 : Tree 11 := .split 6 0x603253103210a08360833180 5 8 (-145103347932144) box36653_4_gram123 box36653_4_gram124
private theorem box36653_4_gram122_checked : box36653_4_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram121_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram122_run box36653_4_gram122_left_eq box36653_4_gram122_right_eq box36653_4_gram123_checked box36653_4_gram124_checked

private theorem box36653_4_gram127_run : box36653_4_gram121_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram121_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram121_right

private def box36653_4_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram121_right 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram127_left : Option (Grid 11) := box36653_4_gram127_leftRows.map Grid.ofRows
private theorem box36653_4_gram127_left_eq : splitChild? row36653Orientation.signs box36653_4_gram121_right 0 0 5 8 (-145103347932144) false = box36653_4_gram127_left := by decide +kernel

private def box36653_4_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram121_right 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram127_right : Option (Grid 11) := box36653_4_gram127_rightRows.map Grid.ofRows
private theorem box36653_4_gram127_right_eq : splitChild? row36653Orientation.signs box36653_4_gram121_right 0 0 5 8 (-145103347932144) true = box36653_4_gram127_right := by decide +kernel

private def box36653_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram127_left.bind (run row36653Orientation.signs 5 0xa685605265a854a881a5))).map Grid.toRows)
private def box36653_4_gram128_run0 : Option (Grid 11) := box36653_4_gram128_run0Rows.map Grid.ofRows
private theorem box36653_4_gram128_run0_eq : (box36653_4_gram127_left.bind (run row36653Orientation.signs 5 0xa685605265a854a881a5)) = box36653_4_gram128_run0 := by decide +kernel

private theorem box36653_4_gram128_run : box36653_4_gram127_left.bind (run row36653Orientation.signs 5 0xa685605265a854a881a5) = box36653_4_gram128_run0 :=
  box36653_4_gram128_run0_eq

private def box36653_4_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram128_run0 0 0 0 8 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram128_left : Option (Grid 11) := box36653_4_gram128_leftRows.map Grid.ofRows
private theorem box36653_4_gram128_left_eq : splitChild? row36653Orientation.signs box36653_4_gram128_run0 0 0 0 8 (68207780939866) false = box36653_4_gram128_left := by decide +kernel

private def box36653_4_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram128_run0 0 0 0 8 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram128_right : Option (Grid 11) := box36653_4_gram128_rightRows.map Grid.ofRows
private theorem box36653_4_gram128_right_eq : splitChild? row36653Orientation.signs box36653_4_gram128_run0 0 0 0 8 (68207780939866) true = box36653_4_gram128_right := by decide +kernel

private def box36653_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram128_left.bind (run row36653Orientation.signs 8 0x51a0a150a14050a8a154a054a083a3605410408664a0a680a083a052a2858210))).map Grid.toRows)
private def box36653_4_gram129_run0 : Option (Grid 11) := box36653_4_gram129_run0Rows.map Grid.ofRows
private theorem box36653_4_gram129_run0_eq : (box36653_4_gram128_left.bind (run row36653Orientation.signs 8 0x51a0a150a14050a8a154a054a083a3605410408664a0a680a083a052a2858210)) = box36653_4_gram129_run0 := by decide +kernel

private def box36653_4_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram129_run0.bind (run row36653Orientation.signs 8 0x51a0a150a14050a8a154a054a083a360))).map Grid.toRows)
private def box36653_4_gram129_run8 : Option (Grid 11) := box36653_4_gram129_run8Rows.map Grid.ofRows
private theorem box36653_4_gram129_run8_eq : (box36653_4_gram129_run0.bind (run row36653Orientation.signs 8 0x51a0a150a14050a8a154a054a083a360)) = box36653_4_gram129_run8 := by decide +kernel

private theorem box36653_4_gram129_run : box36653_4_gram128_left.bind (run row36653Orientation.signs 16 0x51a0a150a14050a8a154a054a083a3605410408664a0a680a083a052a2858210) = box36653_4_gram129_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x51a0a150a14050a8a154a054a083a3605410408664a0a680a083a052a2858210 box36653_4_gram129_run0_eq (box36653_4_gram129_run8_eq)

def box36653_4_gram129 : Tree 11 := .close 16 0x51a0a150a14050a8a154a054a083a3605410408664a0a680a083a052a2858210
private theorem box36653_4_gram129_checked : box36653_4_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram128_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram129_run (by decide +kernel)

private def box36653_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram128_right.bind (run row36653Orientation.signs 4 0xa052a285a0838210))).map Grid.toRows)
private def box36653_4_gram130_run0 : Option (Grid 11) := box36653_4_gram130_run0Rows.map Grid.ofRows
private theorem box36653_4_gram130_run0_eq : (box36653_4_gram128_right.bind (run row36653Orientation.signs 4 0xa052a285a0838210)) = box36653_4_gram130_run0 := by decide +kernel

private theorem box36653_4_gram130_run : box36653_4_gram128_right.bind (run row36653Orientation.signs 4 0xa052a285a0838210) = box36653_4_gram130_run0 :=
  box36653_4_gram130_run0_eq

private def box36653_4_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram130_run0 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram130_left : Option (Grid 11) := box36653_4_gram130_leftRows.map Grid.ofRows
private theorem box36653_4_gram130_left_eq : splitChild? row36653Orientation.signs box36653_4_gram130_run0 0 0 0 5 (119471492268051) false = box36653_4_gram130_left := by decide +kernel

private def box36653_4_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram130_run0 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram130_right : Option (Grid 11) := box36653_4_gram130_rightRows.map Grid.ofRows
private theorem box36653_4_gram130_right_eq : splitChild? row36653Orientation.signs box36653_4_gram130_run0 0 0 0 5 (119471492268051) true = box36653_4_gram130_right := by decide +kernel

private def box36653_4_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram130_left.bind (run row36653Orientation.signs 8 0x50626052654254a042a0a450a25065306520541053a850a8a386428640a560a4a06364a0a680a054a052a2858210405181502150))).map Grid.toRows)
private def box36653_4_gram131_run0 : Option (Grid 11) := box36653_4_gram131_run0Rows.map Grid.ofRows
private theorem box36653_4_gram131_run0_eq : (box36653_4_gram130_left.bind (run row36653Orientation.signs 8 0x50626052654254a042a0a450a25065306520541053a850a8a386428640a560a4a06364a0a680a054a052a2858210405181502150)) = box36653_4_gram131_run0 := by decide +kernel

private def box36653_4_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram131_run0.bind (run row36653Orientation.signs 8 0x50626052654254a042a0a450a25065306520541053a850a8a386428640a560a4a06364a0))).map Grid.toRows)
private def box36653_4_gram131_run8 : Option (Grid 11) := box36653_4_gram131_run8Rows.map Grid.ofRows
private theorem box36653_4_gram131_run8_eq : (box36653_4_gram131_run0.bind (run row36653Orientation.signs 8 0x50626052654254a042a0a450a25065306520541053a850a8a386428640a560a4a06364a0)) = box36653_4_gram131_run8 := by decide +kernel

private def box36653_4_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram131_run8.bind (run row36653Orientation.signs 8 0x50626052654254a042a0a450a250653065205410))).map Grid.toRows)
private def box36653_4_gram131_run16 : Option (Grid 11) := box36653_4_gram131_run16Rows.map Grid.ofRows
private theorem box36653_4_gram131_run16_eq : (box36653_4_gram131_run8.bind (run row36653Orientation.signs 8 0x50626052654254a042a0a450a250653065205410)) = box36653_4_gram131_run16 := by decide +kernel

private def box36653_4_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram131_run16.bind (run row36653Orientation.signs 2 0x50626052))).map Grid.toRows)
private def box36653_4_gram131_run24 : Option (Grid 11) := box36653_4_gram131_run24Rows.map Grid.ofRows
private theorem box36653_4_gram131_run24_eq : (box36653_4_gram131_run16.bind (run row36653Orientation.signs 2 0x50626052)) = box36653_4_gram131_run24 := by decide +kernel

private theorem box36653_4_gram131_run : box36653_4_gram130_left.bind (run row36653Orientation.signs 26 0x50626052654254a042a0a450a25065306520541053a850a8a386428640a560a4a06364a0a680a054a052a2858210405181502150) = box36653_4_gram131_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x50626052654254a042a0a450a25065306520541053a850a8a386428640a560a4a06364a0a680a054a052a2858210405181502150 box36653_4_gram131_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x50626052654254a042a0a450a25065306520541053a850a8a386428640a560a4a06364a0 box36653_4_gram131_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x50626052654254a042a0a450a250653065205410 box36653_4_gram131_run16_eq (box36653_4_gram131_run24_eq)))

def box36653_4_gram131 : Tree 11 := .close 26 0x50626052654254a042a0a450a25065306520541053a850a8a386428640a560a4a06364a0a680a054a052a2858210405181502150
private theorem box36653_4_gram131_checked : box36653_4_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram130_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram131_run (by decide +kernel)

private def box36653_4_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram130_right.bind (run row36653Orientation.signs 8 0xa054a0835041a3605410408664a060524051))).map Grid.toRows)
private def box36653_4_gram132_run0 : Option (Grid 11) := box36653_4_gram132_run0Rows.map Grid.ofRows
private theorem box36653_4_gram132_run0_eq : (box36653_4_gram130_right.bind (run row36653Orientation.signs 8 0xa054a0835041a3605410408664a060524051)) = box36653_4_gram132_run0 := by decide +kernel

private def box36653_4_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram132_run0.bind (run row36653Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36653_4_gram132_run8 : Option (Grid 11) := box36653_4_gram132_run8Rows.map Grid.ofRows
private theorem box36653_4_gram132_run8_eq : (box36653_4_gram132_run0.bind (run row36653Orientation.signs 1 0xa054)) = box36653_4_gram132_run8 := by decide +kernel

private theorem box36653_4_gram132_run : box36653_4_gram130_right.bind (run row36653Orientation.signs 9 0xa054a0835041a3605410408664a060524051) = box36653_4_gram132_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa054a0835041a3605410408664a060524051 box36653_4_gram132_run0_eq (box36653_4_gram132_run8_eq)

def box36653_4_gram132 : Tree 11 := .close 9 0xa054a0835041a3605410408664a060524051
private theorem box36653_4_gram132_checked : box36653_4_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram130_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram132_run (by decide +kernel)

def box36653_4_gram130 : Tree 11 := .split 4 0xa052a285a0838210 0 5 (119471492268051) box36653_4_gram131 box36653_4_gram132
private theorem box36653_4_gram130_checked : box36653_4_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram128_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram130_run box36653_4_gram130_left_eq box36653_4_gram130_right_eq box36653_4_gram131_checked box36653_4_gram132_checked

def box36653_4_gram128 : Tree 11 := .split 5 0xa685605265a854a881a5 0 8 (68207780939866) box36653_4_gram129 box36653_4_gram130
private theorem box36653_4_gram128_checked : box36653_4_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram127_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram128_run box36653_4_gram128_left_eq box36653_4_gram128_right_eq box36653_4_gram129_checked box36653_4_gram130_checked

private theorem box36653_4_gram133_run : box36653_4_gram127_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram127_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram127_right

private def box36653_4_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram127_right 0 0 0 8 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram133_left : Option (Grid 11) := box36653_4_gram133_leftRows.map Grid.ofRows
private theorem box36653_4_gram133_left_eq : splitChild? row36653Orientation.signs box36653_4_gram127_right 0 0 0 8 (68207780939866) false = box36653_4_gram133_left := by decide +kernel

private def box36653_4_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram127_right 0 0 0 8 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram133_right : Option (Grid 11) := box36653_4_gram133_rightRows.map Grid.ofRows
private theorem box36653_4_gram133_right_eq : splitChild? row36653Orientation.signs box36653_4_gram127_right 0 0 0 8 (68207780939866) true = box36653_4_gram133_right := by decide +kernel

private def box36653_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram133_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_4_gram134_run0 : Option (Grid 11) := box36653_4_gram134_run0Rows.map Grid.ofRows
private theorem box36653_4_gram134_run0_eq : (box36653_4_gram133_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_4_gram134_run0 := by decide +kernel

private theorem box36653_4_gram134_run : box36653_4_gram133_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_4_gram134_run0 :=
  box36653_4_gram134_run0_eq

private def box36653_4_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram134_run0 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram134_left : Option (Grid 11) := box36653_4_gram134_leftRows.map Grid.ofRows
private theorem box36653_4_gram134_left_eq : splitChild? row36653Orientation.signs box36653_4_gram134_run0 0 0 5 8 (-119471492268052) false = box36653_4_gram134_left := by decide +kernel

private def box36653_4_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram134_run0 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram134_right : Option (Grid 11) := box36653_4_gram134_rightRows.map Grid.ofRows
private theorem box36653_4_gram134_right_eq : splitChild? row36653Orientation.signs box36653_4_gram134_run0 0 0 5 8 (-119471492268052) true = box36653_4_gram134_right := by decide +kernel

private def box36653_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram134_left.bind (run row36653Orientation.signs 3 0xa05265a8a285))).map Grid.toRows)
private def box36653_4_gram135_run0 : Option (Grid 11) := box36653_4_gram135_run0Rows.map Grid.ofRows
private theorem box36653_4_gram135_run0_eq : (box36653_4_gram134_left.bind (run row36653Orientation.signs 3 0xa05265a8a285)) = box36653_4_gram135_run0 := by decide +kernel

private theorem box36653_4_gram135_run : box36653_4_gram134_left.bind (run row36653Orientation.signs 3 0xa05265a8a285) = box36653_4_gram135_run0 :=
  box36653_4_gram135_run0_eq

private def box36653_4_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram135_run0 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram135_left : Option (Grid 11) := box36653_4_gram135_leftRows.map Grid.ofRows
private theorem box36653_4_gram135_left_eq : splitChild? row36653Orientation.signs box36653_4_gram135_run0 0 0 0 5 (119471492268051) false = box36653_4_gram135_left := by decide +kernel

private def box36653_4_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram135_run0 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram135_right : Option (Grid 11) := box36653_4_gram135_rightRows.map Grid.ofRows
private theorem box36653_4_gram135_right_eq : splitChild? row36653Orientation.signs box36653_4_gram135_run0 0 0 0 5 (119471492268051) true = box36653_4_gram135_right := by decide +kernel

private def box36653_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram135_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_4_gram136_run0 : Option (Grid 11) := box36653_4_gram136_run0Rows.map Grid.ofRows
private theorem box36653_4_gram136_run0_eq : (box36653_4_gram135_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_4_gram136_run0 := by decide +kernel

private theorem box36653_4_gram136_run : box36653_4_gram135_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_4_gram136_run0 :=
  box36653_4_gram136_run0_eq

def box36653_4_gram136 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_4_gram136_checked : box36653_4_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram135_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram136_run (by decide +kernel)

private def box36653_4_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram135_right.bind (run row36653Orientation.signs 8 0xa853a3805380a3605360531053a8a386a685a0856582605231808250))).map Grid.toRows)
private def box36653_4_gram137_run0 : Option (Grid 11) := box36653_4_gram137_run0Rows.map Grid.ofRows
private theorem box36653_4_gram137_run0_eq : (box36653_4_gram135_right.bind (run row36653Orientation.signs 8 0xa853a3805380a3605360531053a8a386a685a0856582605231808250)) = box36653_4_gram137_run0 := by decide +kernel

private def box36653_4_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram137_run0.bind (run row36653Orientation.signs 6 0xa853a3805380a36053605310))).map Grid.toRows)
private def box36653_4_gram137_run8 : Option (Grid 11) := box36653_4_gram137_run8Rows.map Grid.ofRows
private theorem box36653_4_gram137_run8_eq : (box36653_4_gram137_run0.bind (run row36653Orientation.signs 6 0xa853a3805380a36053605310)) = box36653_4_gram137_run8 := by decide +kernel

private theorem box36653_4_gram137_run : box36653_4_gram135_right.bind (run row36653Orientation.signs 14 0xa853a3805380a3605360531053a8a386a685a0856582605231808250) = box36653_4_gram137_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa853a3805380a3605360531053a8a386a685a0856582605231808250 box36653_4_gram137_run0_eq (box36653_4_gram137_run8_eq)

def box36653_4_gram137 : Tree 11 := .close 14 0xa853a3805380a3605360531053a8a386a685a0856582605231808250
private theorem box36653_4_gram137_checked : box36653_4_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram135_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram137_run (by decide +kernel)

def box36653_4_gram135 : Tree 11 := .split 3 0xa05265a8a285 0 5 (119471492268051) box36653_4_gram136 box36653_4_gram137
private theorem box36653_4_gram135_checked : box36653_4_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram134_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram135_run box36653_4_gram135_left_eq box36653_4_gram135_right_eq box36653_4_gram136_checked box36653_4_gram137_checked

private def box36653_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram134_right.bind (run row36653Orientation.signs 7 0x80a5a083a380a085a052a2858250))).map Grid.toRows)
private def box36653_4_gram138_run0 : Option (Grid 11) := box36653_4_gram138_run0Rows.map Grid.ofRows
private theorem box36653_4_gram138_run0_eq : (box36653_4_gram134_right.bind (run row36653Orientation.signs 7 0x80a5a083a380a085a052a2858250)) = box36653_4_gram138_run0 := by decide +kernel

private theorem box36653_4_gram138_run : box36653_4_gram134_right.bind (run row36653Orientation.signs 7 0x80a5a083a380a085a052a2858250) = box36653_4_gram138_run0 :=
  box36653_4_gram138_run0_eq

def box36653_4_gram138 : Tree 11 := .close 7 0x80a5a083a380a085a052a2858250
private theorem box36653_4_gram138_checked : box36653_4_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram134_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram138_run (by decide +kernel)

def box36653_4_gram134 : Tree 11 := .split 1 0xa083 5 8 (-119471492268052) box36653_4_gram135 box36653_4_gram138
private theorem box36653_4_gram134_checked : box36653_4_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram133_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram134_run box36653_4_gram134_left_eq box36653_4_gram134_right_eq box36653_4_gram135_checked box36653_4_gram138_checked

private def box36653_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram133_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_4_gram139_run0 : Option (Grid 11) := box36653_4_gram139_run0Rows.map Grid.ofRows
private theorem box36653_4_gram139_run0_eq : (box36653_4_gram133_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_4_gram139_run0 := by decide +kernel

private theorem box36653_4_gram139_run : box36653_4_gram133_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_4_gram139_run0 :=
  box36653_4_gram139_run0_eq

private def box36653_4_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram139_run0 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram139_left : Option (Grid 11) := box36653_4_gram139_leftRows.map Grid.ofRows
private theorem box36653_4_gram139_left_eq : splitChild? row36653Orientation.signs box36653_4_gram139_run0 0 0 5 8 (-119471492268052) false = box36653_4_gram139_left := by decide +kernel

private def box36653_4_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram139_run0 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram139_right : Option (Grid 11) := box36653_4_gram139_rightRows.map Grid.ofRows
private theorem box36653_4_gram139_right_eq : splitChild? row36653Orientation.signs box36653_4_gram139_run0 0 0 5 8 (-119471492268052) true = box36653_4_gram139_right := by decide +kernel

private def box36653_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram139_left.bind (run row36653Orientation.signs 4 0xa685a05265a8a285))).map Grid.toRows)
private def box36653_4_gram140_run0 : Option (Grid 11) := box36653_4_gram140_run0Rows.map Grid.ofRows
private theorem box36653_4_gram140_run0_eq : (box36653_4_gram139_left.bind (run row36653Orientation.signs 4 0xa685a05265a8a285)) = box36653_4_gram140_run0 := by decide +kernel

private theorem box36653_4_gram140_run : box36653_4_gram139_left.bind (run row36653Orientation.signs 4 0xa685a05265a8a285) = box36653_4_gram140_run0 :=
  box36653_4_gram140_run0_eq

private def box36653_4_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram140_run0 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram140_left : Option (Grid 11) := box36653_4_gram140_leftRows.map Grid.ofRows
private theorem box36653_4_gram140_left_eq : splitChild? row36653Orientation.signs box36653_4_gram140_run0 0 0 0 5 (119471492268051) false = box36653_4_gram140_left := by decide +kernel

private def box36653_4_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram140_run0 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram140_right : Option (Grid 11) := box36653_4_gram140_rightRows.map Grid.ofRows
private theorem box36653_4_gram140_right_eq : splitChild? row36653Orientation.signs box36653_4_gram140_run0 0 0 0 5 (119471492268051) true = box36653_4_gram140_right := by decide +kernel

private def box36653_4_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram140_left.bind (run row36653Orientation.signs 5 0xa85050a880a5a085a052))).map Grid.toRows)
private def box36653_4_gram141_run0 : Option (Grid 11) := box36653_4_gram141_run0Rows.map Grid.ofRows
private theorem box36653_4_gram141_run0_eq : (box36653_4_gram140_left.bind (run row36653Orientation.signs 5 0xa85050a880a5a085a052)) = box36653_4_gram141_run0 := by decide +kernel

private theorem box36653_4_gram141_run : box36653_4_gram140_left.bind (run row36653Orientation.signs 5 0xa85050a880a5a085a052) = box36653_4_gram141_run0 :=
  box36653_4_gram141_run0_eq

def box36653_4_gram141 : Tree 11 := .close 5 0xa85050a880a5a085a052
private theorem box36653_4_gram141_checked : box36653_4_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram140_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram141_run (by decide +kernel)

private def box36653_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram140_right.bind (run row36653Orientation.signs 8 0x504154804086605264a06510a6856184605264a06510a68560526510618464a06120605240518150))).map Grid.toRows)
private def box36653_4_gram142_run0 : Option (Grid 11) := box36653_4_gram142_run0Rows.map Grid.ofRows
private theorem box36653_4_gram142_run0_eq : (box36653_4_gram140_right.bind (run row36653Orientation.signs 8 0x504154804086605264a06510a6856184605264a06510a68560526510618464a06120605240518150)) = box36653_4_gram142_run0 := by decide +kernel

private def box36653_4_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram142_run0.bind (run row36653Orientation.signs 8 0x504154804086605264a06510a6856184605264a06510a685))).map Grid.toRows)
private def box36653_4_gram142_run8 : Option (Grid 11) := box36653_4_gram142_run8Rows.map Grid.ofRows
private theorem box36653_4_gram142_run8_eq : (box36653_4_gram142_run0.bind (run row36653Orientation.signs 8 0x504154804086605264a06510a6856184605264a06510a685)) = box36653_4_gram142_run8 := by decide +kernel

private def box36653_4_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram142_run8.bind (run row36653Orientation.signs 4 0x5041548040866052))).map Grid.toRows)
private def box36653_4_gram142_run16 : Option (Grid 11) := box36653_4_gram142_run16Rows.map Grid.ofRows
private theorem box36653_4_gram142_run16_eq : (box36653_4_gram142_run8.bind (run row36653Orientation.signs 4 0x5041548040866052)) = box36653_4_gram142_run16 := by decide +kernel

private theorem box36653_4_gram142_run : box36653_4_gram140_right.bind (run row36653Orientation.signs 20 0x504154804086605264a06510a6856184605264a06510a68560526510618464a06120605240518150) = box36653_4_gram142_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x504154804086605264a06510a6856184605264a06510a68560526510618464a06120605240518150 box36653_4_gram142_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x504154804086605264a06510a6856184605264a06510a685 box36653_4_gram142_run8_eq (box36653_4_gram142_run16_eq))

def box36653_4_gram142 : Tree 11 := .close 20 0x504154804086605264a06510a6856184605264a06510a68560526510618464a06120605240518150
private theorem box36653_4_gram142_checked : box36653_4_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram140_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram142_run (by decide +kernel)

def box36653_4_gram140 : Tree 11 := .split 4 0xa685a05265a8a285 0 5 (119471492268051) box36653_4_gram141 box36653_4_gram142
private theorem box36653_4_gram140_checked : box36653_4_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram139_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram140_run box36653_4_gram140_left_eq box36653_4_gram140_right_eq box36653_4_gram141_checked box36653_4_gram142_checked

private theorem box36653_4_gram143_run : box36653_4_gram139_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram139_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram139_right

private def box36653_4_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram139_right 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram143_left : Option (Grid 11) := box36653_4_gram143_leftRows.map Grid.ofRows
private theorem box36653_4_gram143_left_eq : splitChild? row36653Orientation.signs box36653_4_gram139_right 0 0 0 5 (119471492268051) false = box36653_4_gram143_left := by decide +kernel

private def box36653_4_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram139_right 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram143_right : Option (Grid 11) := box36653_4_gram143_rightRows.map Grid.ofRows
private theorem box36653_4_gram143_right_eq : splitChild? row36653Orientation.signs box36653_4_gram139_right 0 0 0 5 (119471492268051) true = box36653_4_gram143_right := by decide +kernel

private def box36653_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram143_left.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858250))).map Grid.toRows)
private def box36653_4_gram144_run0 : Option (Grid 11) := box36653_4_gram144_run0Rows.map Grid.ofRows
private theorem box36653_4_gram144_run0_eq : (box36653_4_gram143_left.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858250)) = box36653_4_gram144_run0 := by decide +kernel

private theorem box36653_4_gram144_run : box36653_4_gram143_left.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858250) = box36653_4_gram144_run0 :=
  box36653_4_gram144_run0_eq

def box36653_4_gram144 : Tree 11 := .close 5 0x80a5a085a052a2858250
private theorem box36653_4_gram144_checked : box36653_4_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram143_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram144_run (by decide +kernel)

private def box36653_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram143_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_4_gram145_run0 : Option (Grid 11) := box36653_4_gram145_run0Rows.map Grid.ofRows
private theorem box36653_4_gram145_run0_eq : (box36653_4_gram143_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_4_gram145_run0 := by decide +kernel

private def box36653_4_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram145_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_4_gram145_run8 : Option (Grid 11) := box36653_4_gram145_run8Rows.map Grid.ofRows
private theorem box36653_4_gram145_run8_eq : (box36653_4_gram145_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_4_gram145_run8 := by decide +kernel

private theorem box36653_4_gram145_run : box36653_4_gram143_right.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_4_gram145_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_4_gram145_run0_eq (box36653_4_gram145_run8_eq)

def box36653_4_gram145 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_4_gram145_checked : box36653_4_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram143_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram145_run (by decide +kernel)

def box36653_4_gram143 : Tree 11 := .split 0 0x0 0 5 (119471492268051) box36653_4_gram144 box36653_4_gram145
private theorem box36653_4_gram143_checked : box36653_4_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram139_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram143_run box36653_4_gram143_left_eq box36653_4_gram143_right_eq box36653_4_gram144_checked box36653_4_gram145_checked

def box36653_4_gram139 : Tree 11 := .split 1 0xa083 5 8 (-119471492268052) box36653_4_gram140 box36653_4_gram143
private theorem box36653_4_gram139_checked : box36653_4_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram133_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram139_run box36653_4_gram139_left_eq box36653_4_gram139_right_eq box36653_4_gram140_checked box36653_4_gram143_checked

def box36653_4_gram133 : Tree 11 := .split 0 0x0 0 8 (68207780939866) box36653_4_gram134 box36653_4_gram139
private theorem box36653_4_gram133_checked : box36653_4_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram127_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram133_run box36653_4_gram133_left_eq box36653_4_gram133_right_eq box36653_4_gram134_checked box36653_4_gram139_checked

def box36653_4_gram127 : Tree 11 := .split 0 0x0 5 8 (-145103347932144) box36653_4_gram128 box36653_4_gram133
private theorem box36653_4_gram127_checked : box36653_4_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram121_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram127_run box36653_4_gram127_left_eq box36653_4_gram127_right_eq box36653_4_gram128_checked box36653_4_gram133_checked

def box36653_4_gram121 : Tree 11 := .split 1 0x2150 0 8 (42575925275774) box36653_4_gram122 box36653_4_gram127
theorem box36653_4_gram121_checked : box36653_4_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram120_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram121_run box36653_4_gram121_left_eq box36653_4_gram121_right_eq box36653_4_gram122_checked box36653_4_gram127_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
