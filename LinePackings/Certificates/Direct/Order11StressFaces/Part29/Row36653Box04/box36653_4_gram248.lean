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
private def box36653_4_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram247_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram248_run0 : Option (Grid 11) := box36653_4_gram248_run0Rows.map Grid.ofRows
private theorem box36653_4_gram248_run0_eq : (box36653_4_gram247_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram248_run0 := by decide +kernel

private theorem box36653_4_gram248_run : box36653_4_gram247_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram248_run0 :=
  box36653_4_gram248_run0_eq

private def box36653_4_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram248_run0 0 0 0 8 (145103347932143) false).map Grid.toRows)
private def box36653_4_gram248_left : Option (Grid 11) := box36653_4_gram248_leftRows.map Grid.ofRows
private theorem box36653_4_gram248_left_eq : splitChild? row36653Orientation.signs box36653_4_gram248_run0 0 0 0 8 (145103347932143) false = box36653_4_gram248_left := by decide +kernel

private def box36653_4_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram248_run0 0 0 0 8 (145103347932143) true).map Grid.toRows)
private def box36653_4_gram248_right : Option (Grid 11) := box36653_4_gram248_rightRows.map Grid.ofRows
private theorem box36653_4_gram248_right_eq : splitChild? row36653Orientation.signs box36653_4_gram248_run0 0 0 0 8 (145103347932143) true = box36653_4_gram248_right := by decide +kernel

private def box36653_4_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram248_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_4_gram249_run0 : Option (Grid 11) := box36653_4_gram249_run0Rows.map Grid.ofRows
private theorem box36653_4_gram249_run0_eq : (box36653_4_gram248_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_4_gram249_run0 := by decide +kernel

private theorem box36653_4_gram249_run : box36653_4_gram248_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_4_gram249_run0 :=
  box36653_4_gram249_run0_eq

private def box36653_4_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram249_run0 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram249_left : Option (Grid 11) := box36653_4_gram249_leftRows.map Grid.ofRows
private theorem box36653_4_gram249_left_eq : splitChild? row36653Orientation.signs box36653_4_gram249_run0 0 0 5 8 (-145103347932144) false = box36653_4_gram249_left := by decide +kernel

private def box36653_4_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram249_run0 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram249_right : Option (Grid 11) := box36653_4_gram249_rightRows.map Grid.ofRows
private theorem box36653_4_gram249_right_eq : splitChild? row36653Orientation.signs box36653_4_gram249_run0 0 0 5 8 (-145103347932144) true = box36653_4_gram249_right := by decide +kernel

private def box36653_4_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram249_left.bind (run row36653Orientation.signs 8 0xa0523260a685a285605265a854a853a882a5))).map Grid.toRows)
private def box36653_4_gram250_run0 : Option (Grid 11) := box36653_4_gram250_run0Rows.map Grid.ofRows
private theorem box36653_4_gram250_run0_eq : (box36653_4_gram249_left.bind (run row36653Orientation.signs 8 0xa0523260a685a285605265a854a853a882a5)) = box36653_4_gram250_run0 := by decide +kernel

private def box36653_4_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram250_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_4_gram250_run8 : Option (Grid 11) := box36653_4_gram250_run8Rows.map Grid.ofRows
private theorem box36653_4_gram250_run8_eq : (box36653_4_gram250_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_4_gram250_run8 := by decide +kernel

private theorem box36653_4_gram250_run : box36653_4_gram249_left.bind (run row36653Orientation.signs 9 0xa0523260a685a285605265a854a853a882a5) = box36653_4_gram250_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa0523260a685a285605265a854a853a882a5 box36653_4_gram250_run0_eq (box36653_4_gram250_run8_eq)

private def box36653_4_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram250_run8 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram250_left : Option (Grid 11) := box36653_4_gram250_leftRows.map Grid.ofRows
private theorem box36653_4_gram250_left_eq : splitChild? row36653Orientation.signs box36653_4_gram250_run8 0 0 0 5 (119471492268051) false = box36653_4_gram250_left := by decide +kernel

private def box36653_4_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram250_run8 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram250_right : Option (Grid 11) := box36653_4_gram250_rightRows.map Grid.ofRows
private theorem box36653_4_gram250_right_eq : splitChild? row36653Orientation.signs box36653_4_gram250_run8 0 0 0 5 (119471492268051) true = box36653_4_gram250_right := by decide +kernel

private def box36653_4_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram250_left.bind (run row36653Orientation.signs 6 0x64a0a052a285821081502150))).map Grid.toRows)
private def box36653_4_gram251_run0 : Option (Grid 11) := box36653_4_gram251_run0Rows.map Grid.ofRows
private theorem box36653_4_gram251_run0_eq : (box36653_4_gram250_left.bind (run row36653Orientation.signs 6 0x64a0a052a285821081502150)) = box36653_4_gram251_run0 := by decide +kernel

private theorem box36653_4_gram251_run : box36653_4_gram250_left.bind (run row36653Orientation.signs 6 0x64a0a052a285821081502150) = box36653_4_gram251_run0 :=
  box36653_4_gram251_run0_eq

private def box36653_4_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram251_run0 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram251_left : Option (Grid 11) := box36653_4_gram251_leftRows.map Grid.ofRows
private theorem box36653_4_gram251_left_eq : splitChild? row36653Orientation.signs box36653_4_gram251_run0 0 0 0 8 (119471492268051) false = box36653_4_gram251_left := by decide +kernel

private def box36653_4_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram251_run0 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram251_right : Option (Grid 11) := box36653_4_gram251_rightRows.map Grid.ofRows
private theorem box36653_4_gram251_right_eq : splitChild? row36653Orientation.signs box36653_4_gram251_run0 0 0 0 8 (119471492268051) true = box36653_4_gram251_right := by decide +kernel

private def box36653_4_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram251_left.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a680a054a052a285a0838210))).map Grid.toRows)
private def box36653_4_gram252_run0 : Option (Grid 11) := box36653_4_gram252_run0Rows.map Grid.ofRows
private theorem box36653_4_gram252_run0_eq : (box36653_4_gram251_left.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a680a054a052a285a0838210)) = box36653_4_gram252_run0 := by decide +kernel

private def box36653_4_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram252_run0.bind (run row36653Orientation.signs 2 0xa45040a5))).map Grid.toRows)
private def box36653_4_gram252_run8 : Option (Grid 11) := box36653_4_gram252_run8Rows.map Grid.ofRows
private theorem box36653_4_gram252_run8_eq : (box36653_4_gram252_run0.bind (run row36653Orientation.signs 2 0xa45040a5)) = box36653_4_gram252_run8 := by decide +kernel

private theorem box36653_4_gram252_run : box36653_4_gram251_left.bind (run row36653Orientation.signs 10 0xa45040a5a083a360a680a054a052a285a0838210) = box36653_4_gram252_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa45040a5a083a360a680a054a052a285a0838210 box36653_4_gram252_run0_eq (box36653_4_gram252_run8_eq)

def box36653_4_gram252 : Tree 11 := .close 10 0xa45040a5a083a360a680a054a052a285a0838210
private theorem box36653_4_gram252_checked : box36653_4_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram251_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram252_run (by decide +kernel)

private def box36653_4_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram251_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a083a342438042104286a28540858210))).map Grid.toRows)
private def box36653_4_gram253_run0 : Option (Grid 11) := box36653_4_gram253_run0Rows.map Grid.ofRows
private theorem box36653_4_gram253_run0_eq : (box36653_4_gram251_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a083a342438042104286a28540858210)) = box36653_4_gram253_run0 := by decide +kernel

private def box36653_4_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram253_run0.bind (run row36653Orientation.signs 5 0xa450541040a5a083a360))).map Grid.toRows)
private def box36653_4_gram253_run8 : Option (Grid 11) := box36653_4_gram253_run8Rows.map Grid.ofRows
private theorem box36653_4_gram253_run8_eq : (box36653_4_gram253_run0.bind (run row36653Orientation.signs 5 0xa450541040a5a083a360)) = box36653_4_gram253_run8 := by decide +kernel

private theorem box36653_4_gram253_run : box36653_4_gram251_right.bind (run row36653Orientation.signs 13 0xa450541040a5a083a360a083a342438042104286a28540858210) = box36653_4_gram253_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa450541040a5a083a360a083a342438042104286a28540858210 box36653_4_gram253_run0_eq (box36653_4_gram253_run8_eq)

def box36653_4_gram253 : Tree 11 := .close 13 0xa450541040a5a083a360a083a342438042104286a28540858210
private theorem box36653_4_gram253_checked : box36653_4_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram251_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram253_run (by decide +kernel)

def box36653_4_gram251 : Tree 11 := .split 6 0x64a0a052a285821081502150 0 8 (119471492268051) box36653_4_gram252 box36653_4_gram253
private theorem box36653_4_gram251_checked : box36653_4_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram250_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram251_run box36653_4_gram251_left_eq box36653_4_gram251_right_eq box36653_4_gram252_checked box36653_4_gram253_checked

private def box36653_4_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram250_right.bind (run row36653Orientation.signs 8 0xa650a6406540643065205410408640a5a0545483a083605264a04380653053a8a354a36053a84063a0524380a360a685a28553606520821040856052405181502150))).map Grid.toRows)
private def box36653_4_gram254_run0 : Option (Grid 11) := box36653_4_gram254_run0Rows.map Grid.ofRows
private theorem box36653_4_gram254_run0_eq : (box36653_4_gram250_right.bind (run row36653Orientation.signs 8 0xa650a6406540643065205410408640a5a0545483a083605264a04380653053a8a354a36053a84063a0524380a360a685a28553606520821040856052405181502150)) = box36653_4_gram254_run0 := by decide +kernel

private def box36653_4_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram254_run0.bind (run row36653Orientation.signs 8 0xa650a6406540643065205410408640a5a0545483a083605264a04380653053a8a354a36053a84063a0524380a360a685a285))).map Grid.toRows)
private def box36653_4_gram254_run8 : Option (Grid 11) := box36653_4_gram254_run8Rows.map Grid.ofRows
private theorem box36653_4_gram254_run8_eq : (box36653_4_gram254_run0.bind (run row36653Orientation.signs 8 0xa650a6406540643065205410408640a5a0545483a083605264a04380653053a8a354a36053a84063a0524380a360a685a285)) = box36653_4_gram254_run8 := by decide +kernel

private def box36653_4_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram254_run8.bind (run row36653Orientation.signs 8 0xa650a6406540643065205410408640a5a0545483a083605264a04380653053a8a354))).map Grid.toRows)
private def box36653_4_gram254_run16 : Option (Grid 11) := box36653_4_gram254_run16Rows.map Grid.ofRows
private theorem box36653_4_gram254_run16_eq : (box36653_4_gram254_run8.bind (run row36653Orientation.signs 8 0xa650a6406540643065205410408640a5a0545483a083605264a04380653053a8a354)) = box36653_4_gram254_run16 := by decide +kernel

private def box36653_4_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram254_run16.bind (run row36653Orientation.signs 8 0xa650a6406540643065205410408640a5a054))).map Grid.toRows)
private def box36653_4_gram254_run24 : Option (Grid 11) := box36653_4_gram254_run24Rows.map Grid.ofRows
private theorem box36653_4_gram254_run24_eq : (box36653_4_gram254_run16.bind (run row36653Orientation.signs 8 0xa650a6406540643065205410408640a5a054)) = box36653_4_gram254_run24 := by decide +kernel

private def box36653_4_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram254_run24.bind (run row36653Orientation.signs 1 0xa650))).map Grid.toRows)
private def box36653_4_gram254_run32 : Option (Grid 11) := box36653_4_gram254_run32Rows.map Grid.ofRows
private theorem box36653_4_gram254_run32_eq : (box36653_4_gram254_run24.bind (run row36653Orientation.signs 1 0xa650)) = box36653_4_gram254_run32 := by decide +kernel

private theorem box36653_4_gram254_run : box36653_4_gram250_right.bind (run row36653Orientation.signs 33 0xa650a6406540643065205410408640a5a0545483a083605264a04380653053a8a354a36053a84063a0524380a360a685a28553606520821040856052405181502150) = box36653_4_gram254_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0xa650a6406540643065205410408640a5a0545483a083605264a04380653053a8a354a36053a84063a0524380a360a685a28553606520821040856052405181502150 box36653_4_gram254_run0_eq (run_from_eq row36653Orientation.signs 8 17 0xa650a6406540643065205410408640a5a0545483a083605264a04380653053a8a354a36053a84063a0524380a360a685a285 box36653_4_gram254_run8_eq (run_from_eq row36653Orientation.signs 8 9 0xa650a6406540643065205410408640a5a0545483a083605264a04380653053a8a354 box36653_4_gram254_run16_eq (run_from_eq row36653Orientation.signs 8 1 0xa650a6406540643065205410408640a5a054 box36653_4_gram254_run24_eq (box36653_4_gram254_run32_eq))))

def box36653_4_gram254 : Tree 11 := .close 33 0xa650a6406540643065205410408640a5a0545483a083605264a04380653053a8a354a36053a84063a0524380a360a685a28553606520821040856052405181502150
private theorem box36653_4_gram254_checked : box36653_4_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram250_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram254_run (by decide +kernel)

def box36653_4_gram250 : Tree 11 := .split 9 0xa0523260a685a285605265a854a853a882a5 0 5 (119471492268051) box36653_4_gram251 box36653_4_gram254
private theorem box36653_4_gram250_checked : box36653_4_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram249_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram250_run box36653_4_gram250_left_eq box36653_4_gram250_right_eq box36653_4_gram251_checked box36653_4_gram254_checked

private theorem box36653_4_gram255_run : box36653_4_gram249_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram249_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram249_right

private def box36653_4_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram249_right 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram255_left : Option (Grid 11) := box36653_4_gram255_leftRows.map Grid.ofRows
private theorem box36653_4_gram255_left_eq : splitChild? row36653Orientation.signs box36653_4_gram249_right 0 0 5 8 (-119471492268052) false = box36653_4_gram255_left := by decide +kernel

private def box36653_4_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram249_right 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram255_right : Option (Grid 11) := box36653_4_gram255_rightRows.map Grid.ofRows
private theorem box36653_4_gram255_right_eq : splitChild? row36653Orientation.signs box36653_4_gram249_right 0 0 5 8 (-119471492268052) true = box36653_4_gram255_right := by decide +kernel

private def box36653_4_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram255_left.bind (run row36653Orientation.signs 4 0xa685605265a854a8))).map Grid.toRows)
private def box36653_4_gram256_run0 : Option (Grid 11) := box36653_4_gram256_run0Rows.map Grid.ofRows
private theorem box36653_4_gram256_run0_eq : (box36653_4_gram255_left.bind (run row36653Orientation.signs 4 0xa685605265a854a8)) = box36653_4_gram256_run0 := by decide +kernel

private theorem box36653_4_gram256_run : box36653_4_gram255_left.bind (run row36653Orientation.signs 4 0xa685605265a854a8) = box36653_4_gram256_run0 :=
  box36653_4_gram256_run0_eq

private def box36653_4_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram256_run0 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram256_left : Option (Grid 11) := box36653_4_gram256_leftRows.map Grid.ofRows
private theorem box36653_4_gram256_left_eq : splitChild? row36653Orientation.signs box36653_4_gram256_run0 0 0 0 5 (119471492268051) false = box36653_4_gram256_left := by decide +kernel

private def box36653_4_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram256_run0 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram256_right : Option (Grid 11) := box36653_4_gram256_rightRows.map Grid.ofRows
private theorem box36653_4_gram256_right_eq : splitChild? row36653Orientation.signs box36653_4_gram256_run0 0 0 0 5 (119471492268051) true = box36653_4_gram256_right := by decide +kernel

private def box36653_4_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram256_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram257_run0 : Option (Grid 11) := box36653_4_gram257_run0Rows.map Grid.ofRows
private theorem box36653_4_gram257_run0_eq : (box36653_4_gram256_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram257_run0 := by decide +kernel

private theorem box36653_4_gram257_run : box36653_4_gram256_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram257_run0 :=
  box36653_4_gram257_run0_eq

private def box36653_4_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram257_run0 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram257_left : Option (Grid 11) := box36653_4_gram257_leftRows.map Grid.ofRows
private theorem box36653_4_gram257_left_eq : splitChild? row36653Orientation.signs box36653_4_gram257_run0 0 0 0 8 (119471492268051) false = box36653_4_gram257_left := by decide +kernel

private def box36653_4_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram257_run0 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram257_right : Option (Grid 11) := box36653_4_gram257_rightRows.map Grid.ofRows
private theorem box36653_4_gram257_right_eq : splitChild? row36653Orientation.signs box36653_4_gram257_run0 0 0 0 8 (119471492268051) true = box36653_4_gram257_right := by decide +kernel

private def box36653_4_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram257_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805360a28565825310821031808150))).map Grid.toRows)
private def box36653_4_gram258_run0 : Option (Grid 11) := box36653_4_gram258_run0Rows.map Grid.ofRows
private theorem box36653_4_gram258_run0_eq : (box36653_4_gram257_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805360a28565825310821031808150)) = box36653_4_gram258_run0 := by decide +kernel

private def box36653_4_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram258_run0.bind (run row36653Orientation.signs 5 0x80a5a083a350a085a052))).map Grid.toRows)
private def box36653_4_gram258_run8 : Option (Grid 11) := box36653_4_gram258_run8Rows.map Grid.ofRows
private theorem box36653_4_gram258_run8_eq : (box36653_4_gram258_run0.bind (run row36653Orientation.signs 5 0x80a5a083a350a085a052)) = box36653_4_gram258_run8 := by decide +kernel

private theorem box36653_4_gram258_run : box36653_4_gram257_left.bind (run row36653Orientation.signs 13 0x80a5a083a350a085a05253805360a28565825310821031808150) = box36653_4_gram258_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x80a5a083a350a085a05253805360a28565825310821031808150 box36653_4_gram258_run0_eq (box36653_4_gram258_run8_eq)

def box36653_4_gram258 : Tree 11 := .close 13 0x80a5a083a350a085a05253805360a28565825310821031808150
private theorem box36653_4_gram258_checked : box36653_4_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram257_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram258_run (by decide +kernel)

private def box36653_4_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram257_right.bind (run row36653Orientation.signs 8 0xa052a285536053108210408331808150))).map Grid.toRows)
private def box36653_4_gram259_run0 : Option (Grid 11) := box36653_4_gram259_run0Rows.map Grid.ofRows
private theorem box36653_4_gram259_run0_eq : (box36653_4_gram257_right.bind (run row36653Orientation.signs 8 0xa052a285536053108210408331808150)) = box36653_4_gram259_run0 := by decide +kernel

private theorem box36653_4_gram259_run : box36653_4_gram257_right.bind (run row36653Orientation.signs 8 0xa052a285536053108210408331808150) = box36653_4_gram259_run0 :=
  box36653_4_gram259_run0_eq

private def box36653_4_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram259_run0 0 0 0 5 (106655564436005) false).map Grid.toRows)
private def box36653_4_gram259_left : Option (Grid 11) := box36653_4_gram259_leftRows.map Grid.ofRows
private theorem box36653_4_gram259_left_eq : splitChild? row36653Orientation.signs box36653_4_gram259_run0 0 0 0 5 (106655564436005) false = box36653_4_gram259_left := by decide +kernel

private def box36653_4_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram259_run0 0 0 0 5 (106655564436005) true).map Grid.toRows)
private def box36653_4_gram259_right : Option (Grid 11) := box36653_4_gram259_rightRows.map Grid.ofRows
private theorem box36653_4_gram259_right_eq : splitChild? row36653Orientation.signs box36653_4_gram259_run0 0 0 0 5 (106655564436005) true = box36653_4_gram259_right := by decide +kernel

private def box36653_4_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram259_left.bind (run row36653Orientation.signs 8 0x8350853053a8a32153803180536081502150))).map Grid.toRows)
private def box36653_4_gram260_run0 : Option (Grid 11) := box36653_4_gram260_run0Rows.map Grid.ofRows
private theorem box36653_4_gram260_run0_eq : (box36653_4_gram259_left.bind (run row36653Orientation.signs 8 0x8350853053a8a32153803180536081502150)) = box36653_4_gram260_run0 := by decide +kernel

private def box36653_4_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram260_run0.bind (run row36653Orientation.signs 1 0x8350))).map Grid.toRows)
private def box36653_4_gram260_run8 : Option (Grid 11) := box36653_4_gram260_run8Rows.map Grid.ofRows
private theorem box36653_4_gram260_run8_eq : (box36653_4_gram260_run0.bind (run row36653Orientation.signs 1 0x8350)) = box36653_4_gram260_run8 := by decide +kernel

private theorem box36653_4_gram260_run : box36653_4_gram259_left.bind (run row36653Orientation.signs 9 0x8350853053a8a32153803180536081502150) = box36653_4_gram260_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x8350853053a8a32153803180536081502150 box36653_4_gram260_run0_eq (box36653_4_gram260_run8_eq)

def box36653_4_gram260 : Tree 11 := .close 9 0x8350853053a8a32153803180536081502150
private theorem box36653_4_gram260_checked : box36653_4_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram259_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram260_run (by decide +kernel)

private def box36653_4_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram259_right.bind (run row36653Orientation.signs 8 0xa054a083a351543143803150a12053a8a0834051a321318081502150))).map Grid.toRows)
private def box36653_4_gram261_run0 : Option (Grid 11) := box36653_4_gram261_run0Rows.map Grid.ofRows
private theorem box36653_4_gram261_run0_eq : (box36653_4_gram259_right.bind (run row36653Orientation.signs 8 0xa054a083a351543143803150a12053a8a0834051a321318081502150)) = box36653_4_gram261_run0 := by decide +kernel

private def box36653_4_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram261_run0.bind (run row36653Orientation.signs 6 0xa054a083a351543143803150))).map Grid.toRows)
private def box36653_4_gram261_run8 : Option (Grid 11) := box36653_4_gram261_run8Rows.map Grid.ofRows
private theorem box36653_4_gram261_run8_eq : (box36653_4_gram261_run0.bind (run row36653Orientation.signs 6 0xa054a083a351543143803150)) = box36653_4_gram261_run8 := by decide +kernel

private theorem box36653_4_gram261_run : box36653_4_gram259_right.bind (run row36653Orientation.signs 14 0xa054a083a351543143803150a12053a8a0834051a321318081502150) = box36653_4_gram261_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa054a083a351543143803150a12053a8a0834051a321318081502150 box36653_4_gram261_run0_eq (box36653_4_gram261_run8_eq)

def box36653_4_gram261 : Tree 11 := .close 14 0xa054a083a351543143803150a12053a8a0834051a321318081502150
private theorem box36653_4_gram261_checked : box36653_4_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram259_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram261_run (by decide +kernel)

def box36653_4_gram259 : Tree 11 := .split 8 0xa052a285536053108210408331808150 0 5 (106655564436005) box36653_4_gram260 box36653_4_gram261
private theorem box36653_4_gram259_checked : box36653_4_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram257_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram259_run box36653_4_gram259_left_eq box36653_4_gram259_right_eq box36653_4_gram260_checked box36653_4_gram261_checked

def box36653_4_gram257 : Tree 11 := .split 1 0x2150 0 8 (119471492268051) box36653_4_gram258 box36653_4_gram259
private theorem box36653_4_gram257_checked : box36653_4_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram256_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram257_run box36653_4_gram257_left_eq box36653_4_gram257_right_eq box36653_4_gram258_checked box36653_4_gram259_checked

private def box36653_4_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram256_right.bind (run row36653Orientation.signs 8 0x64a0a052a285326061206052425140512150))).map Grid.toRows)
private def box36653_4_gram262_run0 : Option (Grid 11) := box36653_4_gram262_run0Rows.map Grid.ofRows
private theorem box36653_4_gram262_run0_eq : (box36653_4_gram256_right.bind (run row36653Orientation.signs 8 0x64a0a052a285326061206052425140512150)) = box36653_4_gram262_run0 := by decide +kernel

private def box36653_4_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram262_run0.bind (run row36653Orientation.signs 1 0x64a0))).map Grid.toRows)
private def box36653_4_gram262_run8 : Option (Grid 11) := box36653_4_gram262_run8Rows.map Grid.ofRows
private theorem box36653_4_gram262_run8_eq : (box36653_4_gram262_run0.bind (run row36653Orientation.signs 1 0x64a0)) = box36653_4_gram262_run8 := by decide +kernel

private theorem box36653_4_gram262_run : box36653_4_gram256_right.bind (run row36653Orientation.signs 9 0x64a0a052a285326061206052425140512150) = box36653_4_gram262_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x64a0a052a285326061206052425140512150 box36653_4_gram262_run0_eq (box36653_4_gram262_run8_eq)

private def box36653_4_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram262_run8 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram262_left : Option (Grid 11) := box36653_4_gram262_leftRows.map Grid.ofRows
private theorem box36653_4_gram262_left_eq : splitChild? row36653Orientation.signs box36653_4_gram262_run8 0 0 0 8 (119471492268051) false = box36653_4_gram262_left := by decide +kernel

private def box36653_4_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram262_run8 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram262_right : Option (Grid 11) := box36653_4_gram262_rightRows.map Grid.ofRows
private theorem box36653_4_gram262_right_eq : splitChild? row36653Orientation.signs box36653_4_gram262_run8 0 0 0 8 (119471492268051) true = box36653_4_gram262_right := by decide +kernel

private def box36653_4_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram262_left.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a254314380a36053a8a08340a2a052a3424286a285a0836431825053108210a38461845480438031808150))).map Grid.toRows)
private def box36653_4_gram263_run0 : Option (Grid 11) := box36653_4_gram263_run0Rows.map Grid.ofRows
private theorem box36653_4_gram263_run0_eq : (box36653_4_gram262_left.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a254314380a36053a8a08340a2a052a3424286a285a0836431825053108210a38461845480438031808150)) = box36653_4_gram263_run0 := by decide +kernel

private def box36653_4_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram263_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a254314380a36053a8a08340a2a052a3424286a285a08364318250))).map Grid.toRows)
private def box36653_4_gram263_run8 : Option (Grid 11) := box36653_4_gram263_run8Rows.map Grid.ofRows
private theorem box36653_4_gram263_run8_eq : (box36653_4_gram263_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a254314380a36053a8a08340a2a052a3424286a285a08364318250)) = box36653_4_gram263_run8 := by decide +kernel

private def box36653_4_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram263_run8.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a254314380a36053a8a083))).map Grid.toRows)
private def box36653_4_gram263_run16 : Option (Grid 11) := box36653_4_gram263_run16Rows.map Grid.ofRows
private theorem box36653_4_gram263_run16_eq : (box36653_4_gram263_run8.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a254314380a36053a8a083)) = box36653_4_gram263_run16 := by decide +kernel

private def box36653_4_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram263_run16.bind (run row36653Orientation.signs 2 0xa4505410))).map Grid.toRows)
private def box36653_4_gram263_run24 : Option (Grid 11) := box36653_4_gram263_run24Rows.map Grid.ofRows
private theorem box36653_4_gram263_run24_eq : (box36653_4_gram263_run16.bind (run row36653Orientation.signs 2 0xa4505410)) = box36653_4_gram263_run24 := by decide +kernel

private theorem box36653_4_gram263_run : box36653_4_gram262_left.bind (run row36653Orientation.signs 26 0xa450541040a5a08340a254314380a36053a8a08340a2a052a3424286a285a0836431825053108210a38461845480438031808150) = box36653_4_gram263_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0xa450541040a5a08340a254314380a36053a8a08340a2a052a3424286a285a0836431825053108210a38461845480438031808150 box36653_4_gram263_run0_eq (run_from_eq row36653Orientation.signs 8 10 0xa450541040a5a08340a254314380a36053a8a08340a2a052a3424286a285a08364318250 box36653_4_gram263_run8_eq (run_from_eq row36653Orientation.signs 8 2 0xa450541040a5a08340a254314380a36053a8a083 box36653_4_gram263_run16_eq (box36653_4_gram263_run24_eq)))

def box36653_4_gram263 : Tree 11 := .close 26 0xa450541040a5a08340a254314380a36053a8a08340a2a052a3424286a285a0836431825053108210a38461845480438031808150
private theorem box36653_4_gram263_checked : box36653_4_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram262_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram263_run (by decide +kernel)

private def box36653_4_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram262_right.bind (run row36653Orientation.signs 8 0x40864063605265a8a643643143806520408561846052658031808150))).map Grid.toRows)
private def box36653_4_gram264_run0 : Option (Grid 11) := box36653_4_gram264_run0Rows.map Grid.ofRows
private theorem box36653_4_gram264_run0_eq : (box36653_4_gram262_right.bind (run row36653Orientation.signs 8 0x40864063605265a8a643643143806520408561846052658031808150)) = box36653_4_gram264_run0 := by decide +kernel

private def box36653_4_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram264_run0.bind (run row36653Orientation.signs 6 0x40864063605265a8a6436431))).map Grid.toRows)
private def box36653_4_gram264_run8 : Option (Grid 11) := box36653_4_gram264_run8Rows.map Grid.ofRows
private theorem box36653_4_gram264_run8_eq : (box36653_4_gram264_run0.bind (run row36653Orientation.signs 6 0x40864063605265a8a6436431)) = box36653_4_gram264_run8 := by decide +kernel

private theorem box36653_4_gram264_run : box36653_4_gram262_right.bind (run row36653Orientation.signs 14 0x40864063605265a8a643643143806520408561846052658031808150) = box36653_4_gram264_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x40864063605265a8a643643143806520408561846052658031808150 box36653_4_gram264_run0_eq (box36653_4_gram264_run8_eq)

def box36653_4_gram264 : Tree 11 := .close 14 0x40864063605265a8a643643143806520408561846052658031808150
private theorem box36653_4_gram264_checked : box36653_4_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram262_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram264_run (by decide +kernel)

def box36653_4_gram262 : Tree 11 := .split 9 0x64a0a052a285326061206052425140512150 0 8 (119471492268051) box36653_4_gram263 box36653_4_gram264
private theorem box36653_4_gram262_checked : box36653_4_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram256_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram262_run box36653_4_gram262_left_eq box36653_4_gram262_right_eq box36653_4_gram263_checked box36653_4_gram264_checked

def box36653_4_gram256 : Tree 11 := .split 4 0xa685605265a854a8 0 5 (119471492268051) box36653_4_gram257 box36653_4_gram262
private theorem box36653_4_gram256_checked : box36653_4_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram255_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram256_run box36653_4_gram256_left_eq box36653_4_gram256_right_eq box36653_4_gram257_checked box36653_4_gram262_checked

private def box36653_4_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram255_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_4_gram265_run0 : Option (Grid 11) := box36653_4_gram265_run0Rows.map Grid.ofRows
private theorem box36653_4_gram265_run0_eq : (box36653_4_gram255_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_4_gram265_run0 := by decide +kernel

private theorem box36653_4_gram265_run : box36653_4_gram255_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_4_gram265_run0 :=
  box36653_4_gram265_run0_eq

private def box36653_4_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram265_run0 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram265_left : Option (Grid 11) := box36653_4_gram265_leftRows.map Grid.ofRows
private theorem box36653_4_gram265_left_eq : splitChild? row36653Orientation.signs box36653_4_gram265_run0 0 0 0 5 (119471492268051) false = box36653_4_gram265_left := by decide +kernel

private def box36653_4_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram265_run0 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram265_right : Option (Grid 11) := box36653_4_gram265_rightRows.map Grid.ofRows
private theorem box36653_4_gram265_right_eq : splitChild? row36653Orientation.signs box36653_4_gram265_run0 0 0 0 5 (119471492268051) true = box36653_4_gram265_right := by decide +kernel

private def box36653_4_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram265_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram266_run0 : Option (Grid 11) := box36653_4_gram266_run0Rows.map Grid.ofRows
private theorem box36653_4_gram266_run0_eq : (box36653_4_gram265_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram266_run0 := by decide +kernel

private theorem box36653_4_gram266_run : box36653_4_gram265_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram266_run0 :=
  box36653_4_gram266_run0_eq

private def box36653_4_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram266_run0 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram266_left : Option (Grid 11) := box36653_4_gram266_leftRows.map Grid.ofRows
private theorem box36653_4_gram266_left_eq : splitChild? row36653Orientation.signs box36653_4_gram266_run0 0 0 0 8 (119471492268051) false = box36653_4_gram266_left := by decide +kernel

private def box36653_4_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram266_run0 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram266_right : Option (Grid 11) := box36653_4_gram266_rightRows.map Grid.ofRows
private theorem box36653_4_gram266_right_eq : splitChild? row36653Orientation.signs box36653_4_gram266_run0 0 0 0 8 (119471492268051) true = box36653_4_gram266_right := by decide +kernel

private def box36653_4_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram266_left.bind (run row36653Orientation.signs 8 0x63a5a685a385658253808250508353805310821031808150))).map Grid.toRows)
private def box36653_4_gram267_run0 : Option (Grid 11) := box36653_4_gram267_run0Rows.map Grid.ofRows
private theorem box36653_4_gram267_run0_eq : (box36653_4_gram266_left.bind (run row36653Orientation.signs 8 0x63a5a685a385658253808250508353805310821031808150)) = box36653_4_gram267_run0 := by decide +kernel

private def box36653_4_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram267_run0.bind (run row36653Orientation.signs 4 0x63a5a685a3856582))).map Grid.toRows)
private def box36653_4_gram267_run8 : Option (Grid 11) := box36653_4_gram267_run8Rows.map Grid.ofRows
private theorem box36653_4_gram267_run8_eq : (box36653_4_gram267_run0.bind (run row36653Orientation.signs 4 0x63a5a685a3856582)) = box36653_4_gram267_run8 := by decide +kernel

private theorem box36653_4_gram267_run : box36653_4_gram266_left.bind (run row36653Orientation.signs 12 0x63a5a685a385658253808250508353805310821031808150) = box36653_4_gram267_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x63a5a685a385658253808250508353805310821031808150 box36653_4_gram267_run0_eq (box36653_4_gram267_run8_eq)

def box36653_4_gram267 : Tree 11 := .close 12 0x63a5a685a385658253808250508353805310821031808150
private theorem box36653_4_gram267_checked : box36653_4_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram266_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram267_run (by decide +kernel)

private def box36653_4_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram266_right.bind (run row36653Orientation.signs 8 0xa12053a8a083a052a3424286a285648343803260531082104210a1856083408331808150))).map Grid.toRows)
private def box36653_4_gram268_run0 : Option (Grid 11) := box36653_4_gram268_run0Rows.map Grid.ofRows
private theorem box36653_4_gram268_run0_eq : (box36653_4_gram266_right.bind (run row36653Orientation.signs 8 0xa12053a8a083a052a3424286a285648343803260531082104210a1856083408331808150)) = box36653_4_gram268_run0 := by decide +kernel

private def box36653_4_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram268_run0.bind (run row36653Orientation.signs 8 0xa12053a8a083a052a3424286a285648343803260))).map Grid.toRows)
private def box36653_4_gram268_run8 : Option (Grid 11) := box36653_4_gram268_run8Rows.map Grid.ofRows
private theorem box36653_4_gram268_run8_eq : (box36653_4_gram268_run0.bind (run row36653Orientation.signs 8 0xa12053a8a083a052a3424286a285648343803260)) = box36653_4_gram268_run8 := by decide +kernel

private def box36653_4_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram268_run8.bind (run row36653Orientation.signs 2 0xa12053a8))).map Grid.toRows)
private def box36653_4_gram268_run16 : Option (Grid 11) := box36653_4_gram268_run16Rows.map Grid.ofRows
private theorem box36653_4_gram268_run16_eq : (box36653_4_gram268_run8.bind (run row36653Orientation.signs 2 0xa12053a8)) = box36653_4_gram268_run16 := by decide +kernel

private theorem box36653_4_gram268_run : box36653_4_gram266_right.bind (run row36653Orientation.signs 18 0xa12053a8a083a052a3424286a285648343803260531082104210a1856083408331808150) = box36653_4_gram268_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa12053a8a083a052a3424286a285648343803260531082104210a1856083408331808150 box36653_4_gram268_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa12053a8a083a052a3424286a285648343803260 box36653_4_gram268_run8_eq (box36653_4_gram268_run16_eq))

private def box36653_4_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram268_run16 0 0 5 8 (-106655564436006) false).map Grid.toRows)
private def box36653_4_gram268_left : Option (Grid 11) := box36653_4_gram268_leftRows.map Grid.ofRows
private theorem box36653_4_gram268_left_eq : splitChild? row36653Orientation.signs box36653_4_gram268_run16 0 0 5 8 (-106655564436006) false = box36653_4_gram268_left := by decide +kernel

private def box36653_4_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram268_run16 0 0 5 8 (-106655564436006) true).map Grid.toRows)
private def box36653_4_gram268_right : Option (Grid 11) := box36653_4_gram268_rightRows.map Grid.ofRows
private theorem box36653_4_gram268_right_eq : splitChild? row36653Orientation.signs box36653_4_gram268_run16 0 0 5 8 (-106655564436006) true = box36653_4_gram268_right := by decide +kernel

private def box36653_4_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram268_left.bind (run row36653Orientation.signs 7 0x80535380531053a8a32131808150))).map Grid.toRows)
private def box36653_4_gram269_run0 : Option (Grid 11) := box36653_4_gram269_run0Rows.map Grid.ofRows
private theorem box36653_4_gram269_run0_eq : (box36653_4_gram268_left.bind (run row36653Orientation.signs 7 0x80535380531053a8a32131808150)) = box36653_4_gram269_run0 := by decide +kernel

private theorem box36653_4_gram269_run : box36653_4_gram268_left.bind (run row36653Orientation.signs 7 0x80535380531053a8a32131808150) = box36653_4_gram269_run0 :=
  box36653_4_gram269_run0_eq

def box36653_4_gram269 : Tree 11 := .close 7 0x80535380531053a8a32131808150
private theorem box36653_4_gram269_checked : box36653_4_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram268_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram269_run (by decide +kernel)

private def box36653_4_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram268_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_4_gram270_run0 : Option (Grid 11) := box36653_4_gram270_run0Rows.map Grid.ofRows
private theorem box36653_4_gram270_run0_eq : (box36653_4_gram268_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_4_gram270_run0 := by decide +kernel

private theorem box36653_4_gram270_run : box36653_4_gram268_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_4_gram270_run0 :=
  box36653_4_gram270_run0_eq

def box36653_4_gram270 : Tree 11 := .close 2 0x80535380
private theorem box36653_4_gram270_checked : box36653_4_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram268_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram270_run (by decide +kernel)

def box36653_4_gram268 : Tree 11 := .split 18 0xa12053a8a083a052a3424286a285648343803260531082104210a1856083408331808150 5 8 (-106655564436006) box36653_4_gram269 box36653_4_gram270
private theorem box36653_4_gram268_checked : box36653_4_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram266_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram268_run box36653_4_gram268_left_eq box36653_4_gram268_right_eq box36653_4_gram269_checked box36653_4_gram270_checked

def box36653_4_gram266 : Tree 11 := .split 1 0x2150 0 8 (119471492268051) box36653_4_gram267 box36653_4_gram268
private theorem box36653_4_gram266_checked : box36653_4_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram265_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram266_run box36653_4_gram266_left_eq box36653_4_gram266_right_eq box36653_4_gram267_checked box36653_4_gram268_checked

private def box36653_4_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram265_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_4_gram271_run0 : Option (Grid 11) := box36653_4_gram271_run0Rows.map Grid.ofRows
private theorem box36653_4_gram271_run0_eq : (box36653_4_gram265_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_4_gram271_run0 := by decide +kernel

private theorem box36653_4_gram271_run : box36653_4_gram265_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_4_gram271_run0 :=
  box36653_4_gram271_run0_eq

private def box36653_4_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram271_run0 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram271_left : Option (Grid 11) := box36653_4_gram271_leftRows.map Grid.ofRows
private theorem box36653_4_gram271_left_eq : splitChild? row36653Orientation.signs box36653_4_gram271_run0 0 0 0 8 (119471492268051) false = box36653_4_gram271_left := by decide +kernel

private def box36653_4_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram271_run0 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram271_right : Option (Grid 11) := box36653_4_gram271_rightRows.map Grid.ofRows
private theorem box36653_4_gram271_right_eq : splitChild? row36653Orientation.signs box36653_4_gram271_run0 0 0 0 8 (119471492268051) true = box36653_4_gram271_right := by decide +kernel

private def box36653_4_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram271_left.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_4_gram272_run0 : Option (Grid 11) := box36653_4_gram272_run0Rows.map Grid.ofRows
private theorem box36653_4_gram272_run0_eq : (box36653_4_gram271_left.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_4_gram272_run0 := by decide +kernel

private theorem box36653_4_gram272_run : box36653_4_gram271_left.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_4_gram272_run0 :=
  box36653_4_gram272_run0_eq

private def box36653_4_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram272_run0 0 0 5 8 (-106655564436006) false).map Grid.toRows)
private def box36653_4_gram272_left : Option (Grid 11) := box36653_4_gram272_leftRows.map Grid.ofRows
private theorem box36653_4_gram272_left_eq : splitChild? row36653Orientation.signs box36653_4_gram272_run0 0 0 5 8 (-106655564436006) false = box36653_4_gram272_left := by decide +kernel

private def box36653_4_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram272_run0 0 0 5 8 (-106655564436006) true).map Grid.toRows)
private def box36653_4_gram272_right : Option (Grid 11) := box36653_4_gram272_rightRows.map Grid.ofRows
private theorem box36653_4_gram272_right_eq : splitChild? row36653Orientation.signs box36653_4_gram272_run0 0 0 5 8 (-106655564436006) true = box36653_4_gram272_right := by decide +kernel

private def box36653_4_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram272_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250))).map Grid.toRows)
private def box36653_4_gram273_run0 : Option (Grid 11) := box36653_4_gram273_run0Rows.map Grid.ofRows
private theorem box36653_4_gram273_run0_eq : (box36653_4_gram272_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250)) = box36653_4_gram273_run0 := by decide +kernel

private theorem box36653_4_gram273_run : box36653_4_gram272_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250) = box36653_4_gram273_run0 :=
  box36653_4_gram273_run0_eq

def box36653_4_gram273 : Tree 11 := .close 6 0xa083a340a085a052a2858250
private theorem box36653_4_gram273_checked : box36653_4_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram272_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram273_run (by decide +kernel)

private def box36653_4_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram272_right.bind (run row36653Orientation.signs 7 0x53a8a3855380531053a831808150))).map Grid.toRows)
private def box36653_4_gram274_run0 : Option (Grid 11) := box36653_4_gram274_run0Rows.map Grid.ofRows
private theorem box36653_4_gram274_run0_eq : (box36653_4_gram272_right.bind (run row36653Orientation.signs 7 0x53a8a3855380531053a831808150)) = box36653_4_gram274_run0 := by decide +kernel

private theorem box36653_4_gram274_run : box36653_4_gram272_right.bind (run row36653Orientation.signs 7 0x53a8a3855380531053a831808150) = box36653_4_gram274_run0 :=
  box36653_4_gram274_run0_eq

def box36653_4_gram274 : Tree 11 := .close 7 0x53a8a3855380531053a831808150
private theorem box36653_4_gram274_checked : box36653_4_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram272_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram274_run (by decide +kernel)

def box36653_4_gram272 : Tree 11 := .split 3 0xa083a3844380 5 8 (-106655564436006) box36653_4_gram273 box36653_4_gram274
private theorem box36653_4_gram272_checked : box36653_4_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram271_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram272_run box36653_4_gram272_left_eq box36653_4_gram272_right_eq box36653_4_gram273_checked box36653_4_gram274_checked

private def box36653_4_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram271_right.bind (run row36653Orientation.signs 8 0xa650a6406530652053a8408640a5a054a0836052a360653064305410a685a0834063a0526052532065a853a8a285a384a6434380821040838150))).map Grid.toRows)
private def box36653_4_gram275_run0 : Option (Grid 11) := box36653_4_gram275_run0Rows.map Grid.ofRows
private theorem box36653_4_gram275_run0_eq : (box36653_4_gram271_right.bind (run row36653Orientation.signs 8 0xa650a6406530652053a8408640a5a054a0836052a360653064305410a685a0834063a0526052532065a853a8a285a384a6434380821040838150)) = box36653_4_gram275_run0 := by decide +kernel

private def box36653_4_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram275_run0.bind (run row36653Orientation.signs 8 0xa650a6406530652053a8408640a5a054a0836052a360653064305410a685a0834063a0526052532065a8))).map Grid.toRows)
private def box36653_4_gram275_run8 : Option (Grid 11) := box36653_4_gram275_run8Rows.map Grid.ofRows
private theorem box36653_4_gram275_run8_eq : (box36653_4_gram275_run0.bind (run row36653Orientation.signs 8 0xa650a6406530652053a8408640a5a054a0836052a360653064305410a685a0834063a0526052532065a8)) = box36653_4_gram275_run8 := by decide +kernel

private def box36653_4_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram275_run8.bind (run row36653Orientation.signs 8 0xa650a6406530652053a8408640a5a054a0836052a36065306430))).map Grid.toRows)
private def box36653_4_gram275_run16 : Option (Grid 11) := box36653_4_gram275_run16Rows.map Grid.ofRows
private theorem box36653_4_gram275_run16_eq : (box36653_4_gram275_run8.bind (run row36653Orientation.signs 8 0xa650a6406530652053a8408640a5a054a0836052a36065306430)) = box36653_4_gram275_run16 := by decide +kernel

private def box36653_4_gram275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram275_run16.bind (run row36653Orientation.signs 5 0xa650a6406530652053a8))).map Grid.toRows)
private def box36653_4_gram275_run24 : Option (Grid 11) := box36653_4_gram275_run24Rows.map Grid.ofRows
private theorem box36653_4_gram275_run24_eq : (box36653_4_gram275_run16.bind (run row36653Orientation.signs 5 0xa650a6406530652053a8)) = box36653_4_gram275_run24 := by decide +kernel

private theorem box36653_4_gram275_run : box36653_4_gram271_right.bind (run row36653Orientation.signs 29 0xa650a6406530652053a8408640a5a054a0836052a360653064305410a685a0834063a0526052532065a853a8a285a384a6434380821040838150) = box36653_4_gram275_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0xa650a6406530652053a8408640a5a054a0836052a360653064305410a685a0834063a0526052532065a853a8a285a384a6434380821040838150 box36653_4_gram275_run0_eq (run_from_eq row36653Orientation.signs 8 13 0xa650a6406530652053a8408640a5a054a0836052a360653064305410a685a0834063a0526052532065a8 box36653_4_gram275_run8_eq (run_from_eq row36653Orientation.signs 8 5 0xa650a6406530652053a8408640a5a054a0836052a36065306430 box36653_4_gram275_run16_eq (box36653_4_gram275_run24_eq)))

def box36653_4_gram275 : Tree 11 := .close 29 0xa650a6406530652053a8408640a5a054a0836052a360653064305410a685a0834063a0526052532065a853a8a285a384a6434380821040838150
private theorem box36653_4_gram275_checked : box36653_4_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram271_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram275_run (by decide +kernel)

def box36653_4_gram271 : Tree 11 := .split 2 0x40512150 0 8 (119471492268051) box36653_4_gram272 box36653_4_gram275
private theorem box36653_4_gram271_checked : box36653_4_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram265_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram271_run box36653_4_gram271_left_eq box36653_4_gram271_right_eq box36653_4_gram272_checked box36653_4_gram275_checked

def box36653_4_gram265 : Tree 11 := .split 1 0x53a8 0 5 (119471492268051) box36653_4_gram266 box36653_4_gram271
private theorem box36653_4_gram265_checked : box36653_4_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram255_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram265_run box36653_4_gram265_left_eq box36653_4_gram265_right_eq box36653_4_gram266_checked box36653_4_gram271_checked

def box36653_4_gram255 : Tree 11 := .split 0 0x0 5 8 (-119471492268052) box36653_4_gram256 box36653_4_gram265
private theorem box36653_4_gram255_checked : box36653_4_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram249_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram255_run box36653_4_gram255_left_eq box36653_4_gram255_right_eq box36653_4_gram256_checked box36653_4_gram265_checked

def box36653_4_gram249 : Tree 11 := .split 1 0xa083 5 8 (-145103347932144) box36653_4_gram250 box36653_4_gram255
private theorem box36653_4_gram249_checked : box36653_4_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram248_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram249_run box36653_4_gram249_left_eq box36653_4_gram249_right_eq box36653_4_gram250_checked box36653_4_gram255_checked

private def box36653_4_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram248_right.bind (run row36653Orientation.signs 4 0x4083438040838130))).map Grid.toRows)
private def box36653_4_gram276_run0 : Option (Grid 11) := box36653_4_gram276_run0Rows.map Grid.ofRows
private theorem box36653_4_gram276_run0_eq : (box36653_4_gram248_right.bind (run row36653Orientation.signs 4 0x4083438040838130)) = box36653_4_gram276_run0 := by decide +kernel

private theorem box36653_4_gram276_run : box36653_4_gram248_right.bind (run row36653Orientation.signs 4 0x4083438040838130) = box36653_4_gram276_run0 :=
  box36653_4_gram276_run0_eq

private def box36653_4_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram276_run0 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram276_left : Option (Grid 11) := box36653_4_gram276_leftRows.map Grid.ofRows
private theorem box36653_4_gram276_left_eq : splitChild? row36653Orientation.signs box36653_4_gram276_run0 0 0 5 8 (-145103347932144) false = box36653_4_gram276_left := by decide +kernel

private def box36653_4_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram276_run0 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram276_right : Option (Grid 11) := box36653_4_gram276_rightRows.map Grid.ofRows
private theorem box36653_4_gram276_right_eq : splitChild? row36653Orientation.signs box36653_4_gram276_run0 0 0 5 8 (-145103347932144) true = box36653_4_gram276_right := by decide +kernel

private def box36653_4_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram276_left.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083a3426410821053a84286a285a384618481524380536032606430612054108210421082a581a5a6854085536260526580))).map Grid.toRows)
private def box36653_4_gram277_run0 : Option (Grid 11) := box36653_4_gram277_run0Rows.map Grid.ofRows
private theorem box36653_4_gram277_run0_eq : (box36653_4_gram276_left.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083a3426410821053a84286a285a384618481524380536032606430612054108210421082a581a5a6854085536260526580)) = box36653_4_gram277_run0 := by decide +kernel

private def box36653_4_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram277_run0.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083a3426410821053a84286a285a384618481524380536032606430612054108210))).map Grid.toRows)
private def box36653_4_gram277_run8 : Option (Grid 11) := box36653_4_gram277_run8Rows.map Grid.ofRows
private theorem box36653_4_gram277_run8_eq : (box36653_4_gram277_run0.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083a3426410821053a84286a285a384618481524380536032606430612054108210)) = box36653_4_gram277_run8 := by decide +kernel

private def box36653_4_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram277_run8.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083a3426410821053a84286a285a3846184))).map Grid.toRows)
private def box36653_4_gram277_run16 : Option (Grid 11) := box36653_4_gram277_run16Rows.map Grid.ofRows
private theorem box36653_4_gram277_run16_eq : (box36653_4_gram277_run8.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083a3426410821053a84286a285a3846184)) = box36653_4_gram277_run16 := by decide +kernel

private def box36653_4_gram277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram277_run16.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083))).map Grid.toRows)
private def box36653_4_gram277_run24 : Option (Grid 11) := box36653_4_gram277_run24Rows.map Grid.ofRows
private theorem box36653_4_gram277_run24_eq : (box36653_4_gram277_run16.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083)) = box36653_4_gram277_run24 := by decide +kernel

private def box36653_4_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram277_run24.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a06381536153605265315431))).map Grid.toRows)
private def box36653_4_gram277_run32 : Option (Grid 11) := box36653_4_gram277_run32Rows.map Grid.ofRows
private theorem box36653_4_gram277_run32_eq : (box36653_4_gram277_run24.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a06381536153605265315431)) = box36653_4_gram277_run32 := by decide +kernel

private def box36653_4_gram277_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram277_run32.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254))).map Grid.toRows)
private def box36653_4_gram277_run40 : Option (Grid 11) := box36653_4_gram277_run40Rows.map Grid.ofRows
private theorem box36653_4_gram277_run40_eq : (box36653_4_gram277_run32.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254)) = box36653_4_gram277_run40 := by decide +kernel

private def box36653_4_gram277_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram277_run40.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160))).map Grid.toRows)
private def box36653_4_gram277_run48 : Option (Grid 11) := box36653_4_gram277_run48Rows.map Grid.ofRows
private theorem box36653_4_gram277_run48_eq : (box36653_4_gram277_run40.bind (run row36653Orientation.signs 8 0x8031316081a531a553a46184a154a18381536381a3515431a1603160)) = box36653_4_gram277_run48 := by decide +kernel

private def box36653_4_gram277_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram277_run48.bind (run row36653Orientation.signs 6 0x8031316081a531a553a46184))).map Grid.toRows)
private def box36653_4_gram277_run56 : Option (Grid 11) := box36653_4_gram277_run56Rows.map Grid.ofRows
private theorem box36653_4_gram277_run56_eq : (box36653_4_gram277_run48.bind (run row36653Orientation.signs 6 0x8031316081a531a553a46184)) = box36653_4_gram277_run56 := by decide +kernel

private theorem box36653_4_gram277_run : box36653_4_gram276_left.bind (run row36653Orientation.signs 62 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083a3426410821053a84286a285a384618481524380536032606430612054108210421082a581a5a6854085536260526580) = box36653_4_gram277_run56 :=
  run_from_eq row36653Orientation.signs 8 54 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083a3426410821053a84286a285a384618481524380536032606430612054108210421082a581a5a6854085536260526580 box36653_4_gram277_run0_eq (run_from_eq row36653Orientation.signs 8 46 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083a3426410821053a84286a285a384618481524380536032606430612054108210 box36653_4_gram277_run8_eq (run_from_eq row36653Orientation.signs 8 38 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083a3426410821053a84286a285a3846184 box36653_4_gram277_run16_eq (run_from_eq row36653Orientation.signs 8 30 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083 box36653_4_gram277_run24_eq (run_from_eq row36653Orientation.signs 8 22 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a06381536153605265315431 box36653_4_gram277_run32_eq (run_from_eq row36653Orientation.signs 8 14 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254 box36653_4_gram277_run40_eq (run_from_eq row36653Orientation.signs 8 6 0x8031316081a531a553a46184a154a18381536381a3515431a1603160 box36653_4_gram277_run48_eq (box36653_4_gram277_run56_eq)))))))

def box36653_4_gram277 : Tree 11 := .close 62 0x8031316081a531a553a46184a154a18381536381a3515431a1603160532053a832a8a68543856184a354a254a154a054a063815361536052653154313160532053a832a842866184a354a083a3426410821053a84286a285a384618481524380536032606430612054108210421082a581a5a6854085536260526580
private theorem box36653_4_gram277_checked : box36653_4_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram276_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram277_run (by decide +kernel)

private theorem box36653_4_gram278_run : box36653_4_gram276_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram276_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram276_right

private def box36653_4_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram276_right 0 0 0 8 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram278_left : Option (Grid 11) := box36653_4_gram278_leftRows.map Grid.ofRows
private theorem box36653_4_gram278_left_eq : splitChild? row36653Orientation.signs box36653_4_gram276_right 0 0 0 8 (170735203596235) false = box36653_4_gram278_left := by decide +kernel

private def box36653_4_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram276_right 0 0 0 8 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram278_right : Option (Grid 11) := box36653_4_gram278_rightRows.map Grid.ofRows
private theorem box36653_4_gram278_right_eq : splitChild? row36653Orientation.signs box36653_4_gram276_right 0 0 0 8 (170735203596235) true = box36653_4_gram278_right := by decide +kernel

private def box36653_4_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram278_left.bind (run row36653Orientation.signs 8 0x605243805410531065a8a3844083a64343803180))).map Grid.toRows)
private def box36653_4_gram279_run0 : Option (Grid 11) := box36653_4_gram279_run0Rows.map Grid.ofRows
private theorem box36653_4_gram279_run0_eq : (box36653_4_gram278_left.bind (run row36653Orientation.signs 8 0x605243805410531065a8a3844083a64343803180)) = box36653_4_gram279_run0 := by decide +kernel

private def box36653_4_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram279_run0.bind (run row36653Orientation.signs 2 0x60524380))).map Grid.toRows)
private def box36653_4_gram279_run8 : Option (Grid 11) := box36653_4_gram279_run8Rows.map Grid.ofRows
private theorem box36653_4_gram279_run8_eq : (box36653_4_gram279_run0.bind (run row36653Orientation.signs 2 0x60524380)) = box36653_4_gram279_run8 := by decide +kernel

private theorem box36653_4_gram279_run : box36653_4_gram278_left.bind (run row36653Orientation.signs 10 0x605243805410531065a8a3844083a64343803180) = box36653_4_gram279_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x605243805410531065a8a3844083a64343803180 box36653_4_gram279_run0_eq (box36653_4_gram279_run8_eq)

private def box36653_4_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram279_run8 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram279_left : Option (Grid 11) := box36653_4_gram279_leftRows.map Grid.ofRows
private theorem box36653_4_gram279_left_eq : splitChild? row36653Orientation.signs box36653_4_gram279_run8 0 0 5 8 (-119471492268052) false = box36653_4_gram279_left := by decide +kernel

private def box36653_4_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram279_run8 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram279_right : Option (Grid 11) := box36653_4_gram279_rightRows.map Grid.ofRows
private theorem box36653_4_gram279_right_eq : splitChild? row36653Orientation.signs box36653_4_gram279_run8 0 0 5 8 (-119471492268052) true = box36653_4_gram279_right := by decide +kernel

private def box36653_4_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram279_left.bind (run row36653Orientation.signs 8 0x3086605350626352325132603150653053a8a354605254315360531065a853a86052658031808150))).map Grid.toRows)
private def box36653_4_gram280_run0 : Option (Grid 11) := box36653_4_gram280_run0Rows.map Grid.ofRows
private theorem box36653_4_gram280_run0_eq : (box36653_4_gram279_left.bind (run row36653Orientation.signs 8 0x3086605350626352325132603150653053a8a354605254315360531065a853a86052658031808150)) = box36653_4_gram280_run0 := by decide +kernel

private def box36653_4_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram280_run0.bind (run row36653Orientation.signs 8 0x3086605350626352325132603150653053a8a35460525431))).map Grid.toRows)
private def box36653_4_gram280_run8 : Option (Grid 11) := box36653_4_gram280_run8Rows.map Grid.ofRows
private theorem box36653_4_gram280_run8_eq : (box36653_4_gram280_run0.bind (run row36653Orientation.signs 8 0x3086605350626352325132603150653053a8a35460525431)) = box36653_4_gram280_run8 := by decide +kernel

private def box36653_4_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram280_run8.bind (run row36653Orientation.signs 4 0x3086605350626352))).map Grid.toRows)
private def box36653_4_gram280_run16 : Option (Grid 11) := box36653_4_gram280_run16Rows.map Grid.ofRows
private theorem box36653_4_gram280_run16_eq : (box36653_4_gram280_run8.bind (run row36653Orientation.signs 4 0x3086605350626352)) = box36653_4_gram280_run16 := by decide +kernel

private theorem box36653_4_gram280_run : box36653_4_gram279_left.bind (run row36653Orientation.signs 20 0x3086605350626352325132603150653053a8a354605254315360531065a853a86052658031808150) = box36653_4_gram280_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x3086605350626352325132603150653053a8a354605254315360531065a853a86052658031808150 box36653_4_gram280_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x3086605350626352325132603150653053a8a35460525431 box36653_4_gram280_run8_eq (box36653_4_gram280_run16_eq))

def box36653_4_gram280 : Tree 11 := .close 20 0x3086605350626352325132603150653053a8a354605254315360531065a853a86052658031808150
private theorem box36653_4_gram280_checked : box36653_4_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram279_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram280_run (by decide +kernel)

private def box36653_4_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram279_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_4_gram281_run0 : Option (Grid 11) := box36653_4_gram281_run0Rows.map Grid.ofRows
private theorem box36653_4_gram281_run0_eq : (box36653_4_gram279_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_4_gram281_run0 := by decide +kernel

private theorem box36653_4_gram281_run : box36653_4_gram279_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_4_gram281_run0 :=
  box36653_4_gram281_run0_eq

private def box36653_4_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram281_run0 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram281_left : Option (Grid 11) := box36653_4_gram281_leftRows.map Grid.ofRows
private theorem box36653_4_gram281_left_eq : splitChild? row36653Orientation.signs box36653_4_gram281_run0 0 0 0 5 (119471492268051) false = box36653_4_gram281_left := by decide +kernel

private def box36653_4_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram281_run0 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram281_right : Option (Grid 11) := box36653_4_gram281_rightRows.map Grid.ofRows
private theorem box36653_4_gram281_right_eq : splitChild? row36653Orientation.signs box36653_4_gram281_run0 0 0 0 5 (119471492268051) true = box36653_4_gram281_right := by decide +kernel

private def box36653_4_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram281_left.bind (run row36653Orientation.signs 8 0x6530652053a8a354605254315360315065305310))).map Grid.toRows)
private def box36653_4_gram282_run0 : Option (Grid 11) := box36653_4_gram282_run0Rows.map Grid.ofRows
private theorem box36653_4_gram282_run0_eq : (box36653_4_gram281_left.bind (run row36653Orientation.signs 8 0x6530652053a8a354605254315360315065305310)) = box36653_4_gram282_run0 := by decide +kernel

private def box36653_4_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram282_run0.bind (run row36653Orientation.signs 2 0x65306520))).map Grid.toRows)
private def box36653_4_gram282_run8 : Option (Grid 11) := box36653_4_gram282_run8Rows.map Grid.ofRows
private theorem box36653_4_gram282_run8_eq : (box36653_4_gram282_run0.bind (run row36653Orientation.signs 2 0x65306520)) = box36653_4_gram282_run8 := by decide +kernel

private theorem box36653_4_gram282_run : box36653_4_gram281_left.bind (run row36653Orientation.signs 10 0x6530652053a8a354605254315360315065305310) = box36653_4_gram282_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6530652053a8a354605254315360315065305310 box36653_4_gram282_run0_eq (box36653_4_gram282_run8_eq)

def box36653_4_gram282 : Tree 11 := .close 10 0x6530652053a8a354605254315360315065305310
private theorem box36653_4_gram282_checked : box36653_4_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram281_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram282_run (by decide +kernel)

private def box36653_4_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram281_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a35454313180536081502150))).map Grid.toRows)
private def box36653_4_gram283_run0 : Option (Grid 11) := box36653_4_gram283_run0Rows.map Grid.ofRows
private theorem box36653_4_gram283_run0_eq : (box36653_4_gram281_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a35454313180536081502150)) = box36653_4_gram283_run0 := by decide +kernel

private def box36653_4_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram283_run0.bind (run row36653Orientation.signs 2 0x53213250))).map Grid.toRows)
private def box36653_4_gram283_run8 : Option (Grid 11) := box36653_4_gram283_run8Rows.map Grid.ofRows
private theorem box36653_4_gram283_run8_eq : (box36653_4_gram283_run0.bind (run row36653Orientation.signs 2 0x53213250)) = box36653_4_gram283_run8 := by decide +kernel

private theorem box36653_4_gram283_run : box36653_4_gram281_right.bind (run row36653Orientation.signs 10 0x53213250315053a8a35454313180536081502150) = box36653_4_gram283_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53213250315053a8a35454313180536081502150 box36653_4_gram283_run0_eq (box36653_4_gram283_run8_eq)

def box36653_4_gram283 : Tree 11 := .close 10 0x53213250315053a8a35454313180536081502150
private theorem box36653_4_gram283_checked : box36653_4_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram281_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram283_run (by decide +kernel)

def box36653_4_gram281 : Tree 11 := .split 1 0x53a8 0 5 (119471492268051) box36653_4_gram282 box36653_4_gram283
private theorem box36653_4_gram281_checked : box36653_4_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram279_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram281_run box36653_4_gram281_left_eq box36653_4_gram281_right_eq box36653_4_gram282_checked box36653_4_gram283_checked

def box36653_4_gram279 : Tree 11 := .split 10 0x605243805410531065a8a3844083a64343803180 5 8 (-119471492268052) box36653_4_gram280 box36653_4_gram281
private theorem box36653_4_gram279_checked : box36653_4_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram278_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram279_run box36653_4_gram279_left_eq box36653_4_gram279_right_eq box36653_4_gram280_checked box36653_4_gram281_checked

private def box36653_4_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram278_right.bind (run row36653Orientation.signs 8 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8a354a342543143803180536032606120541053108210421053a84286a285a38440838152605265804380318081308210))).map Grid.toRows)
private def box36653_4_gram284_run0 : Option (Grid 11) := box36653_4_gram284_run0Rows.map Grid.ofRows
private theorem box36653_4_gram284_run0_eq : (box36653_4_gram278_right.bind (run row36653Orientation.signs 8 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8a354a342543143803180536032606120541053108210421053a84286a285a38440838152605265804380318081308210)) = box36653_4_gram284_run0 := by decide +kernel

private def box36653_4_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram284_run0.bind (run row36653Orientation.signs 8 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8a354a342543143803180536032606120541053108210421053a84286a285a384))).map Grid.toRows)
private def box36653_4_gram284_run8 : Option (Grid 11) := box36653_4_gram284_run8Rows.map Grid.ofRows
private theorem box36653_4_gram284_run8_eq : (box36653_4_gram284_run0.bind (run row36653Orientation.signs 8 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8a354a342543143803180536032606120541053108210421053a84286a285a384)) = box36653_4_gram284_run8 := by decide +kernel

private def box36653_4_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram284_run8.bind (run row36653Orientation.signs 8 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8a354a342543143803180536032606120))).map Grid.toRows)
private def box36653_4_gram284_run16 : Option (Grid 11) := box36653_4_gram284_run16Rows.map Grid.ofRows
private theorem box36653_4_gram284_run16_eq : (box36653_4_gram284_run8.bind (run row36653Orientation.signs 8 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8a354a342543143803180536032606120)) = box36653_4_gram284_run16 := by decide +kernel

private def box36653_4_gram284_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram284_run16.bind (run row36653Orientation.signs 8 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8))).map Grid.toRows)
private def box36653_4_gram284_run24 : Option (Grid 11) := box36653_4_gram284_run24Rows.map Grid.ofRows
private theorem box36653_4_gram284_run24_eq : (box36653_4_gram284_run16.bind (run row36653Orientation.signs 8 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8)) = box36653_4_gram284_run24 := by decide +kernel

private def box36653_4_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram284_run24.bind (run row36653Orientation.signs 8 0x50626052503265313160325053a832a8a285))).map Grid.toRows)
private def box36653_4_gram284_run32 : Option (Grid 11) := box36653_4_gram284_run32Rows.map Grid.ofRows
private theorem box36653_4_gram284_run32_eq : (box36653_4_gram284_run24.bind (run row36653Orientation.signs 8 0x50626052503265313160325053a832a8a285)) = box36653_4_gram284_run32 := by decide +kernel

private def box36653_4_gram284_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram284_run32.bind (run row36653Orientation.signs 1 0x5062))).map Grid.toRows)
private def box36653_4_gram284_run40 : Option (Grid 11) := box36653_4_gram284_run40Rows.map Grid.ofRows
private theorem box36653_4_gram284_run40_eq : (box36653_4_gram284_run32.bind (run row36653Orientation.signs 1 0x5062)) = box36653_4_gram284_run40 := by decide +kernel

private theorem box36653_4_gram284_run : box36653_4_gram278_right.bind (run row36653Orientation.signs 41 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8a354a342543143803180536032606120541053108210421053a84286a285a38440838152605265804380318081308210) = box36653_4_gram284_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8a354a342543143803180536032606120541053108210421053a84286a285a38440838152605265804380318081308210 box36653_4_gram284_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8a354a342543143803180536032606120541053108210421053a84286a285a384 box36653_4_gram284_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8a354a342543143803180536032606120 box36653_4_gram284_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8 box36653_4_gram284_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x50626052503265313160325053a832a8a285 box36653_4_gram284_run32_eq (box36653_4_gram284_run40_eq)))))

def box36653_4_gram284 : Tree 11 := .close 41 0x50626052503265313160325053a832a8a2856184a354645381533150532053a832a8a354a342543143803180536032606120541053108210421053a84286a285a38440838152605265804380318081308210
private theorem box36653_4_gram284_checked : box36653_4_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram278_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram284_run (by decide +kernel)

def box36653_4_gram278 : Tree 11 := .split 0 0x0 0 8 (170735203596235) box36653_4_gram279 box36653_4_gram284
private theorem box36653_4_gram278_checked : box36653_4_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram276_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram278_run box36653_4_gram278_left_eq box36653_4_gram278_right_eq box36653_4_gram279_checked box36653_4_gram284_checked

def box36653_4_gram276 : Tree 11 := .split 4 0x4083438040838130 5 8 (-145103347932144) box36653_4_gram277 box36653_4_gram278
private theorem box36653_4_gram276_checked : box36653_4_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram248_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram276_run box36653_4_gram276_left_eq box36653_4_gram276_right_eq box36653_4_gram277_checked box36653_4_gram278_checked

def box36653_4_gram248 : Tree 11 := .split 1 0x2150 0 8 (145103347932143) box36653_4_gram249 box36653_4_gram276
theorem box36653_4_gram248_checked : box36653_4_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram247_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram248_run box36653_4_gram248_left_eq box36653_4_gram248_right_eq box36653_4_gram249_checked box36653_4_gram276_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
