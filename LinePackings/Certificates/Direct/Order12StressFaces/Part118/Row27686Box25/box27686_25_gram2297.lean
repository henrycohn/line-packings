module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram2297_run : box27686_25_gram2296_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2296_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2296_left

private def box27686_25_gram2297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2296_left 0 0 1 7 (-53177052590846) false).map Grid.toRows)
private def box27686_25_gram2297_left : Option (Grid 12) := box27686_25_gram2297_leftRows.map Grid.ofRows
private theorem box27686_25_gram2297_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2296_left 0 0 1 7 (-53177052590846) false = box27686_25_gram2297_left := by decide +kernel

private def box27686_25_gram2297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2296_left 0 0 1 7 (-53177052590846) true).map Grid.toRows)
private def box27686_25_gram2297_right : Option (Grid 12) := box27686_25_gram2297_rightRows.map Grid.ofRows
private theorem box27686_25_gram2297_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2296_left 0 0 1 7 (-53177052590846) true = box27686_25_gram2297_right := by decide +kernel

private def box27686_25_gram2298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2297_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_25_gram2298_run0 : Option (Grid 12) := box27686_25_gram2298_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2298_run0_eq : (box27686_25_gram2297_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_25_gram2298_run0 := by decide +kernel

private theorem box27686_25_gram2298_run : box27686_25_gram2297_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_25_gram2298_run0 :=
  box27686_25_gram2298_run0_eq

def box27686_25_gram2298 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_25_gram2298_checked : box27686_25_gram2298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2297_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2298_run (by decide +kernel)

private def box27686_25_gram2299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2297_right.bind (run row27686Orientation.signs 6 0x7183a2878273914387a14371))).map Grid.toRows)
private def box27686_25_gram2299_run0 : Option (Grid 12) := box27686_25_gram2299_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2299_run0_eq : (box27686_25_gram2297_right.bind (run row27686Orientation.signs 6 0x7183a2878273914387a14371)) = box27686_25_gram2299_run0 := by decide +kernel

private theorem box27686_25_gram2299_run : box27686_25_gram2297_right.bind (run row27686Orientation.signs 6 0x7183a2878273914387a14371) = box27686_25_gram2299_run0 :=
  box27686_25_gram2299_run0_eq

private def box27686_25_gram2299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2299_run0 0 0 3 7 (137750747341271) false).map Grid.toRows)
private def box27686_25_gram2299_left : Option (Grid 12) := box27686_25_gram2299_leftRows.map Grid.ofRows
private theorem box27686_25_gram2299_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2299_run0 0 0 3 7 (137750747341271) false = box27686_25_gram2299_left := by decide +kernel

private def box27686_25_gram2299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2299_run0 0 0 3 7 (137750747341271) true).map Grid.toRows)
private def box27686_25_gram2299_right : Option (Grid 12) := box27686_25_gram2299_rightRows.map Grid.ofRows
private theorem box27686_25_gram2299_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2299_run0 0 0 3 7 (137750747341271) true = box27686_25_gram2299_right := by decide +kernel

private def box27686_25_gram2300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2299_left.bind (run row27686Orientation.signs 12 0xb183b398b78398319183817387a19830b083817380737031))).map Grid.toRows)
private def box27686_25_gram2300_run0 : Option (Grid 12) := box27686_25_gram2300_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2300_run0_eq : (box27686_25_gram2299_left.bind (run row27686Orientation.signs 12 0xb183b398b78398319183817387a19830b083817380737031)) = box27686_25_gram2300_run0 := by decide +kernel

private theorem box27686_25_gram2300_run : box27686_25_gram2299_left.bind (run row27686Orientation.signs 12 0xb183b398b78398319183817387a19830b083817380737031) = box27686_25_gram2300_run0 :=
  box27686_25_gram2300_run0_eq

private def box27686_25_gram2300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2300_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram2300_left : Option (Grid 12) := box27686_25_gram2300_leftRows.map Grid.ofRows
private theorem box27686_25_gram2300_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2300_run0 0 0 1 10 (49816930048273) false = box27686_25_gram2300_left := by decide +kernel

private def box27686_25_gram2300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2300_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram2300_right : Option (Grid 12) := box27686_25_gram2300_rightRows.map Grid.ofRows
private theorem box27686_25_gram2300_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2300_run0 0 0 1 10 (49816930048273) true = box27686_25_gram2300_right := by decide +kernel

private def box27686_25_gram2301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2300_left.bind (run row27686Orientation.signs 23 0xb072b2a1ba81b7817081a27170312130b198b098b197b781738197419831973187318031b19391837183817387a1))).map Grid.toRows)
private def box27686_25_gram2301_run0 : Option (Grid 12) := box27686_25_gram2301_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2301_run0_eq : (box27686_25_gram2300_left.bind (run row27686Orientation.signs 23 0xb072b2a1ba81b7817081a27170312130b198b098b197b781738197419831973187318031b19391837183817387a1)) = box27686_25_gram2301_run0 := by decide +kernel

private theorem box27686_25_gram2301_run : box27686_25_gram2300_left.bind (run row27686Orientation.signs 23 0xb072b2a1ba81b7817081a27170312130b198b098b197b781738197419831973187318031b19391837183817387a1) = box27686_25_gram2301_run0 :=
  box27686_25_gram2301_run0_eq

def box27686_25_gram2301 : Tree 12 := .close 23 0xb072b2a1ba81b7817081a27170312130b198b098b197b781738197419831973187318031b19391837183817387a1
private theorem box27686_25_gram2301_checked : box27686_25_gram2301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2300_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2301_run (by decide +kernel)

private def box27686_25_gram2302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2300_right.bind (run row27686Orientation.signs 12 0xb197b183b781b398983197318731918371837083817387a1))).map Grid.toRows)
private def box27686_25_gram2302_run0 : Option (Grid 12) := box27686_25_gram2302_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2302_run0_eq : (box27686_25_gram2300_right.bind (run row27686Orientation.signs 12 0xb197b183b781b398983197318731918371837083817387a1)) = box27686_25_gram2302_run0 := by decide +kernel

private theorem box27686_25_gram2302_run : box27686_25_gram2300_right.bind (run row27686Orientation.signs 12 0xb197b183b781b398983197318731918371837083817387a1) = box27686_25_gram2302_run0 :=
  box27686_25_gram2302_run0_eq

private def box27686_25_gram2302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2302_run0 0 0 3 7 (125944113576710) false).map Grid.toRows)
private def box27686_25_gram2302_left : Option (Grid 12) := box27686_25_gram2302_leftRows.map Grid.ofRows
private theorem box27686_25_gram2302_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2302_run0 0 0 3 7 (125944113576710) false = box27686_25_gram2302_left := by decide +kernel

private def box27686_25_gram2302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2302_run0 0 0 3 7 (125944113576710) true).map Grid.toRows)
private def box27686_25_gram2302_right : Option (Grid 12) := box27686_25_gram2302_rightRows.map Grid.ofRows
private theorem box27686_25_gram2302_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2302_run0 0 0 3 7 (125944113576710) true = box27686_25_gram2302_right := by decide +kernel

private def box27686_25_gram2303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2302_left.bind (run row27686Orientation.signs 21 0xb297b1979783b183703192a0a980b398b781a081a271983192312130b197978391838173a07380733270))).map Grid.toRows)
private def box27686_25_gram2303_run0 : Option (Grid 12) := box27686_25_gram2303_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2303_run0_eq : (box27686_25_gram2302_left.bind (run row27686Orientation.signs 21 0xb297b1979783b183703192a0a980b398b781a081a271983192312130b197978391838173a07380733270)) = box27686_25_gram2303_run0 := by decide +kernel

private theorem box27686_25_gram2303_run : box27686_25_gram2302_left.bind (run row27686Orientation.signs 21 0xb297b1979783b183703192a0a980b398b781a081a271983192312130b197978391838173a07380733270) = box27686_25_gram2303_run0 :=
  box27686_25_gram2303_run0_eq

private def box27686_25_gram2303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2303_run0 0 0 1 10 (61157902896870) false).map Grid.toRows)
private def box27686_25_gram2303_left : Option (Grid 12) := box27686_25_gram2303_leftRows.map Grid.ofRows
private theorem box27686_25_gram2303_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2303_run0 0 0 1 10 (61157902896870) false = box27686_25_gram2303_left := by decide +kernel

private def box27686_25_gram2303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2303_run0 0 0 1 10 (61157902896870) true).map Grid.toRows)
private def box27686_25_gram2303_right : Option (Grid 12) := box27686_25_gram2303_rightRows.map Grid.ofRows
private theorem box27686_25_gram2303_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2303_run0 0 0 1 10 (61157902896870) true = box27686_25_gram2303_right := by decide +kernel

private def box27686_25_gram2304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2303_left.bind (run row27686Orientation.signs 15 0x90b8b072b781b2817081827198318731b197918371838173807387a1b781))).map Grid.toRows)
private def box27686_25_gram2304_run0 : Option (Grid 12) := box27686_25_gram2304_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2304_run0_eq : (box27686_25_gram2303_left.bind (run row27686Orientation.signs 15 0x90b8b072b781b2817081827198318731b197918371838173807387a1b781)) = box27686_25_gram2304_run0 := by decide +kernel

private theorem box27686_25_gram2304_run : box27686_25_gram2303_left.bind (run row27686Orientation.signs 15 0x90b8b072b781b2817081827198318731b197918371838173807387a1b781) = box27686_25_gram2304_run0 :=
  box27686_25_gram2304_run0_eq

def box27686_25_gram2304 : Tree 12 := .close 15 0x90b8b072b781b2817081827198318731b197918371838173807387a1b781
private theorem box27686_25_gram2304_checked : box27686_25_gram2304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2303_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2304_run (by decide +kernel)

private def box27686_25_gram2305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2303_right.bind (run row27686Orientation.signs 32 0x90b8b072b2a1b781b180b1a9b0a9b1a2ba80a980b072ba81b781b281a081ba7121a0b198b098b197978391838173807387a182a1b781a081a971a271983187319031703121a0b1979183718370838173807387a1b781a081))).map Grid.toRows)
private def box27686_25_gram2305_run0 : Option (Grid 12) := box27686_25_gram2305_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2305_run0_eq : (box27686_25_gram2303_right.bind (run row27686Orientation.signs 32 0x90b8b072b2a1b781b180b1a9b0a9b1a2ba80a980b072ba81b781b281a081ba7121a0b198b098b197978391838173807387a182a1b781a081a971a271983187319031703121a0b1979183718370838173807387a1b781a081)) = box27686_25_gram2305_run0 := by decide +kernel

private def box27686_25_gram2305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2305_run0.bind (run row27686Orientation.signs 12 0x90b8b072b2a1b781b180b1a9b0a9b1a2ba80a980b072ba81))).map Grid.toRows)
private def box27686_25_gram2305_run32 : Option (Grid 12) := box27686_25_gram2305_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2305_run32_eq : (box27686_25_gram2305_run0.bind (run row27686Orientation.signs 12 0x90b8b072b2a1b781b180b1a9b0a9b1a2ba80a980b072ba81)) = box27686_25_gram2305_run32 := by decide +kernel

private theorem box27686_25_gram2305_run : box27686_25_gram2303_right.bind (run row27686Orientation.signs 44 0x90b8b072b2a1b781b180b1a9b0a9b1a2ba80a980b072ba81b781b281a081ba7121a0b198b098b197978391838173807387a182a1b781a081a971a271983187319031703121a0b1979183718370838173807387a1b781a081) = box27686_25_gram2305_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x90b8b072b2a1b781b180b1a9b0a9b1a2ba80a980b072ba81b781b281a081ba7121a0b198b098b197978391838173807387a182a1b781a081a971a271983187319031703121a0b1979183718370838173807387a1b781a081 box27686_25_gram2305_run0_eq (box27686_25_gram2305_run32_eq)

def box27686_25_gram2305 : Tree 12 := .close 44 0x90b8b072b2a1b781b180b1a9b0a9b1a2ba80a980b072ba81b781b281a081ba7121a0b198b098b197978391838173807387a182a1b781a081a971a271983187319031703121a0b1979183718370838173807387a1b781a081
private theorem box27686_25_gram2305_checked : box27686_25_gram2305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2303_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2305_run (by decide +kernel)

def box27686_25_gram2303 : Tree 12 := .split 21 0xb297b1979783b183703192a0a980b398b781a081a271983192312130b197978391838173a07380733270 1 10 (61157902896870) box27686_25_gram2304 box27686_25_gram2305
private theorem box27686_25_gram2303_checked : box27686_25_gram2303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2302_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2303_run box27686_25_gram2303_left_eq box27686_25_gram2303_right_eq box27686_25_gram2304_checked box27686_25_gram2305_checked

private def box27686_25_gram2306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2302_right.bind (run row27686Orientation.signs 21 0x97b2b781b28192719741973192312180827082a7b197978391837183708381738073b781327187317031))).map Grid.toRows)
private def box27686_25_gram2306_run0 : Option (Grid 12) := box27686_25_gram2306_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2306_run0_eq : (box27686_25_gram2302_right.bind (run row27686Orientation.signs 21 0x97b2b781b28192719741973192312180827082a7b197978391837183708381738073b781327187317031)) = box27686_25_gram2306_run0 := by decide +kernel

private theorem box27686_25_gram2306_run : box27686_25_gram2302_right.bind (run row27686Orientation.signs 21 0x97b2b781b28192719741973192312180827082a7b197978391837183708381738073b781327187317031) = box27686_25_gram2306_run0 :=
  box27686_25_gram2306_run0_eq

def box27686_25_gram2306 : Tree 12 := .close 21 0x97b2b781b28192719741973192312180827082a7b197978391837183708381738073b781327187317031
private theorem box27686_25_gram2306_checked : box27686_25_gram2306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2302_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2306_run (by decide +kernel)

def box27686_25_gram2302 : Tree 12 := .split 12 0xb197b183b781b398983197318731918371837083817387a1 3 7 (125944113576710) box27686_25_gram2303 box27686_25_gram2306
private theorem box27686_25_gram2302_checked : box27686_25_gram2302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2300_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2302_run box27686_25_gram2302_left_eq box27686_25_gram2302_right_eq box27686_25_gram2303_checked box27686_25_gram2306_checked

def box27686_25_gram2300 : Tree 12 := .split 12 0xb183b398b78398319183817387a19830b083817380737031 1 10 (49816930048273) box27686_25_gram2301 box27686_25_gram2302
private theorem box27686_25_gram2300_checked : box27686_25_gram2300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2299_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2300_run box27686_25_gram2300_left_eq box27686_25_gram2300_right_eq box27686_25_gram2301_checked box27686_25_gram2302_checked

private def box27686_25_gram2307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2299_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_25_gram2307_run0 : Option (Grid 12) := box27686_25_gram2307_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2307_run0_eq : (box27686_25_gram2299_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_25_gram2307_run0 := by decide +kernel

private theorem box27686_25_gram2307_run : box27686_25_gram2299_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_25_gram2307_run0 :=
  box27686_25_gram2307_run0_eq

def box27686_25_gram2307 : Tree 12 := .close 1 0x8731
private theorem box27686_25_gram2307_checked : box27686_25_gram2307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2299_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2307_run (by decide +kernel)

def box27686_25_gram2299 : Tree 12 := .split 6 0x7183a2878273914387a14371 3 7 (137750747341271) box27686_25_gram2300 box27686_25_gram2307
private theorem box27686_25_gram2299_checked : box27686_25_gram2299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2297_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2299_run box27686_25_gram2299_left_eq box27686_25_gram2299_right_eq box27686_25_gram2300_checked box27686_25_gram2307_checked

def box27686_25_gram2297 : Tree 12 := .split 0 0x0 1 7 (-53177052590846) box27686_25_gram2298 box27686_25_gram2299
theorem box27686_25_gram2297_checked : box27686_25_gram2297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2296_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2297_run box27686_25_gram2297_left_eq box27686_25_gram2297_right_eq box27686_25_gram2298_checked box27686_25_gram2299_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
