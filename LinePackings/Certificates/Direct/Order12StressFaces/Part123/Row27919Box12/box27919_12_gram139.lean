module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

/-! # Gram checks for row 27919 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram123_right.bind (run row27919Orientation.signs 19 0x4281213032104350213032109783827350212130321098759783857381732173975353713271))).map Grid.toRows)
private def box27919_12_gram139_run0 : Option (Grid 12) := box27919_12_gram139_run0Rows.map Grid.ofRows
private theorem box27919_12_gram139_run0_eq : (box27919_12_gram123_right.bind (run row27919Orientation.signs 19 0x4281213032104350213032109783827350212130321098759783857381732173975353713271)) = box27919_12_gram139_run0 := by decide +kernel

private theorem box27919_12_gram139_run : box27919_12_gram123_right.bind (run row27919Orientation.signs 19 0x4281213032104350213032109783827350212130321098759783857381732173975353713271) = box27919_12_gram139_run0 :=
  box27919_12_gram139_run0_eq

private def box27919_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram139_run0 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27919_12_gram139_left : Option (Grid 12) := box27919_12_gram139_leftRows.map Grid.ofRows
private theorem box27919_12_gram139_left_eq : splitChild? row27919Orientation.signs box27919_12_gram139_run0 0 0 1 7 (-81929460027095) false = box27919_12_gram139_left := by decide +kernel

private def box27919_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram139_run0 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27919_12_gram139_right : Option (Grid 12) := box27919_12_gram139_rightRows.map Grid.ofRows
private theorem box27919_12_gram139_right_eq : splitChild? row27919Orientation.signs box27919_12_gram139_run0 0 0 1 7 (-81929460027095) true = box27919_12_gram139_right := by decide +kernel

private def box27919_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram139_left.bind (run row27919Orientation.signs 8 0x21303210213032102130547182713271))).map Grid.toRows)
private def box27919_12_gram140_run0 : Option (Grid 12) := box27919_12_gram140_run0Rows.map Grid.ofRows
private theorem box27919_12_gram140_run0_eq : (box27919_12_gram139_left.bind (run row27919Orientation.signs 8 0x21303210213032102130547182713271)) = box27919_12_gram140_run0 := by decide +kernel

private theorem box27919_12_gram140_run : box27919_12_gram139_left.bind (run row27919Orientation.signs 8 0x21303210213032102130547182713271) = box27919_12_gram140_run0 :=
  box27919_12_gram140_run0_eq

private def box27919_12_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram140_run0 0 0 3 7 (88753184350791) false).map Grid.toRows)
private def box27919_12_gram140_left : Option (Grid 12) := box27919_12_gram140_leftRows.map Grid.ofRows
private theorem box27919_12_gram140_left_eq : splitChild? row27919Orientation.signs box27919_12_gram140_run0 0 0 3 7 (88753184350791) false = box27919_12_gram140_left := by decide +kernel

private def box27919_12_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram140_run0 0 0 3 7 (88753184350791) true).map Grid.toRows)
private def box27919_12_gram140_right : Option (Grid 12) := box27919_12_gram140_rightRows.map Grid.ofRows
private theorem box27919_12_gram140_right_eq : splitChild? row27919Orientation.signs box27919_12_gram140_run0 0 0 3 7 (88753184350791) true = box27919_12_gram140_right := by decide +kernel

private def box27919_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram140_left.bind (run row27919Orientation.signs 5 0x95739173978397535371))).map Grid.toRows)
private def box27919_12_gram141_run0 : Option (Grid 12) := box27919_12_gram141_run0Rows.map Grid.ofRows
private theorem box27919_12_gram141_run0_eq : (box27919_12_gram140_left.bind (run row27919Orientation.signs 5 0x95739173978397535371)) = box27919_12_gram141_run0 := by decide +kernel

private theorem box27919_12_gram141_run : box27919_12_gram140_left.bind (run row27919Orientation.signs 5 0x95739173978397535371) = box27919_12_gram141_run0 :=
  box27919_12_gram141_run0_eq

private def box27919_12_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram141_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27919_12_gram141_left : Option (Grid 12) := box27919_12_gram141_leftRows.map Grid.ofRows
private theorem box27919_12_gram141_left_eq : splitChild? row27919Orientation.signs box27919_12_gram141_run0 0 0 1 7 (-87463589881359) false = box27919_12_gram141_left := by decide +kernel

private def box27919_12_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram141_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27919_12_gram141_right : Option (Grid 12) := box27919_12_gram141_rightRows.map Grid.ofRows
private theorem box27919_12_gram141_right_eq : splitChild? row27919Orientation.signs box27919_12_gram141_run0 0 0 1 7 (-87463589881359) true = box27919_12_gram141_right := by decide +kernel

private def box27919_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram141_left.bind (run row27919Orientation.signs 32 0x21a8a2b6ba84a174a893a793a352a842b281a590a395b475b1758273a543a062a3526052b7813210a8b9a395a295b175a394a574a742a791a291847142719431502121305287b785a1949873857392739173817390735073975394539253547153714371827132717031))).map Grid.toRows)
private def box27919_12_gram142_run0 : Option (Grid 12) := box27919_12_gram142_run0Rows.map Grid.ofRows
private theorem box27919_12_gram142_run0_eq : (box27919_12_gram141_left.bind (run row27919Orientation.signs 32 0x21a8a2b6ba84a174a893a793a352a842b281a590a395b475b1758273a543a062a3526052b7813210a8b9a395a295b175a394a574a742a791a291847142719431502121305287b785a1949873857392739173817390735073975394539253547153714371827132717031)) = box27919_12_gram142_run0 := by decide +kernel

private def box27919_12_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram142_run0.bind (run row27919Orientation.signs 21 0x21a8a2b6ba84a174a893a793a352a842b281a590a395b475b1758273a543a062a3526052b7813210a8b9))).map Grid.toRows)
private def box27919_12_gram142_run32 : Option (Grid 12) := box27919_12_gram142_run32Rows.map Grid.ofRows
private theorem box27919_12_gram142_run32_eq : (box27919_12_gram142_run0.bind (run row27919Orientation.signs 21 0x21a8a2b6ba84a174a893a793a352a842b281a590a395b475b1758273a543a062a3526052b7813210a8b9)) = box27919_12_gram142_run32 := by decide +kernel

private theorem box27919_12_gram142_run : box27919_12_gram141_left.bind (run row27919Orientation.signs 53 0x21a8a2b6ba84a174a893a793a352a842b281a590a395b475b1758273a543a062a3526052b7813210a8b9a395a295b175a394a574a742a791a291847142719431502121305287b785a1949873857392739173817390735073975394539253547153714371827132717031) = box27919_12_gram142_run32 :=
  run_from_eq row27919Orientation.signs 32 21 0x21a8a2b6ba84a174a893a793a352a842b281a590a395b475b1758273a543a062a3526052b7813210a8b9a395a295b175a394a574a742a791a291847142719431502121305287b785a1949873857392739173817390735073975394539253547153714371827132717031 box27919_12_gram142_run0_eq (box27919_12_gram142_run32_eq)

def box27919_12_gram142 : Tree 12 := .close 53 0x21a8a2b6ba84a174a893a793a352a842b281a590a395b475b1758273a543a062a3526052b7813210a8b9a395a295b175a394a574a742a791a291847142719431502121305287b785a1949873857392739173817390735073975394539253547153714371827132717031
private theorem box27919_12_gram142_checked : box27919_12_gram142.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram141_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram142_run (by decide +kernel)

private def box27919_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram141_right.bind (run row27919Orientation.signs 32 0xa983a873a372a271a721a7902130329792a5a395a084a574a174a893a793a543a062a352608161a8a395a295a184a574a543a352a891a79161b85287a395a295a1846184a574a174a842a742a791a291857184718271a8414031a8b9a194987392739173817390738073975394539253947154715371437142717031))).map Grid.toRows)
private def box27919_12_gram143_run0 : Option (Grid 12) := box27919_12_gram143_run0Rows.map Grid.ofRows
private theorem box27919_12_gram143_run0_eq : (box27919_12_gram141_right.bind (run row27919Orientation.signs 32 0xa983a873a372a271a721a7902130329792a5a395a084a574a174a893a793a543a062a352608161a8a395a295a184a574a543a352a891a79161b85287a395a295a1846184a574a174a842a742a791a291857184718271a8414031a8b9a194987392739173817390738073975394539253947154715371437142717031)) = box27919_12_gram143_run0 := by decide +kernel

private def box27919_12_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram143_run0.bind (run row27919Orientation.signs 30 0xa983a873a372a271a721a7902130329792a5a395a084a574a174a893a793a543a062a352608161a8a395a295a184a574a543a352a891a79161b85287))).map Grid.toRows)
private def box27919_12_gram143_run32 : Option (Grid 12) := box27919_12_gram143_run32Rows.map Grid.ofRows
private theorem box27919_12_gram143_run32_eq : (box27919_12_gram143_run0.bind (run row27919Orientation.signs 30 0xa983a873a372a271a721a7902130329792a5a395a084a574a174a893a793a543a062a352608161a8a395a295a184a574a543a352a891a79161b85287)) = box27919_12_gram143_run32 := by decide +kernel

private theorem box27919_12_gram143_run : box27919_12_gram141_right.bind (run row27919Orientation.signs 62 0xa983a873a372a271a721a7902130329792a5a395a084a574a174a893a793a543a062a352608161a8a395a295a184a574a543a352a891a79161b85287a395a295a1846184a574a174a842a742a791a291857184718271a8414031a8b9a194987392739173817390738073975394539253947154715371437142717031) = box27919_12_gram143_run32 :=
  run_from_eq row27919Orientation.signs 32 30 0xa983a873a372a271a721a7902130329792a5a395a084a574a174a893a793a543a062a352608161a8a395a295a184a574a543a352a891a79161b85287a395a295a1846184a574a174a842a742a791a291857184718271a8414031a8b9a194987392739173817390738073975394539253947154715371437142717031 box27919_12_gram143_run0_eq (box27919_12_gram143_run32_eq)

def box27919_12_gram143 : Tree 12 := .close 62 0xa983a873a372a271a721a7902130329792a5a395a084a574a174a893a793a543a062a352608161a8a395a295a184a574a543a352a891a79161b85287a395a295a1846184a574a174a842a742a791a291857184718271a8414031a8b9a194987392739173817390738073975394539253947154715371437142717031
private theorem box27919_12_gram143_checked : box27919_12_gram143.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram141_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram143_run (by decide +kernel)

def box27919_12_gram141 : Tree 12 := .split 5 0x95739173978397535371 1 7 (-87463589881359) box27919_12_gram142 box27919_12_gram143
private theorem box27919_12_gram141_checked : box27919_12_gram141.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram140_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram141_run box27919_12_gram141_left_eq box27919_12_gram141_right_eq box27919_12_gram142_checked box27919_12_gram143_checked

private def box27919_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram140_right.bind (run row27919Orientation.signs 32 0xa354a563a362635265b8638785b6a395a574a2748673657365b27632b261a7906180a74063206387b175a094a064b75364826082a062a7427632a291648160816371632092738273617390736182615260527032632032108273658260525271427121303210b397a1948273b753213032109475957391734031213097838573817380735073975392535371437132717031))).map Grid.toRows)
private def box27919_12_gram144_run0 : Option (Grid 12) := box27919_12_gram144_run0Rows.map Grid.ofRows
private theorem box27919_12_gram144_run0_eq : (box27919_12_gram140_right.bind (run row27919Orientation.signs 32 0xa354a563a362635265b8638785b6a395a574a2748673657365b27632b261a7906180a74063206387b175a094a064b75364826082a062a7427632a291648160816371632092738273617390736182615260527032632032108273658260525271427121303210b397a1948273b753213032109475957391734031213097838573817380735073975392535371437132717031)) = box27919_12_gram144_run0 := by decide +kernel

private def box27919_12_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram144_run0.bind (run row27919Orientation.signs 32 0xa354a563a362635265b8638785b6a395a574a2748673657365b27632b261a7906180a74063206387b175a094a064b75364826082a062a7427632a29164816081637163209273827361739073618261526052))).map Grid.toRows)
private def box27919_12_gram144_run32 : Option (Grid 12) := box27919_12_gram144_run32Rows.map Grid.ofRows
private theorem box27919_12_gram144_run32_eq : (box27919_12_gram144_run0.bind (run row27919Orientation.signs 32 0xa354a563a362635265b8638785b6a395a574a2748673657365b27632b261a7906180a74063206387b175a094a064b75364826082a062a7427632a29164816081637163209273827361739073618261526052)) = box27919_12_gram144_run32 := by decide +kernel

private def box27919_12_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram144_run32.bind (run row27919Orientation.signs 9 0xa354a563a362635265b8638785b6a395a574))).map Grid.toRows)
private def box27919_12_gram144_run64 : Option (Grid 12) := box27919_12_gram144_run64Rows.map Grid.ofRows
private theorem box27919_12_gram144_run64_eq : (box27919_12_gram144_run32.bind (run row27919Orientation.signs 9 0xa354a563a362635265b8638785b6a395a574)) = box27919_12_gram144_run64 := by decide +kernel

private theorem box27919_12_gram144_run : box27919_12_gram140_right.bind (run row27919Orientation.signs 73 0xa354a563a362635265b8638785b6a395a574a2748673657365b27632b261a7906180a74063206387b175a094a064b75364826082a062a7427632a291648160816371632092738273617390736182615260527032632032108273658260525271427121303210b397a1948273b753213032109475957391734031213097838573817380735073975392535371437132717031) = box27919_12_gram144_run64 :=
  run_from_eq row27919Orientation.signs 32 41 0xa354a563a362635265b8638785b6a395a574a2748673657365b27632b261a7906180a74063206387b175a094a064b75364826082a062a7427632a291648160816371632092738273617390736182615260527032632032108273658260525271427121303210b397a1948273b753213032109475957391734031213097838573817380735073975392535371437132717031 box27919_12_gram144_run0_eq (run_from_eq row27919Orientation.signs 32 9 0xa354a563a362635265b8638785b6a395a574a2748673657365b27632b261a7906180a74063206387b175a094a064b75364826082a062a7427632a29164816081637163209273827361739073618261526052 box27919_12_gram144_run32_eq (box27919_12_gram144_run64_eq))

def box27919_12_gram144 : Tree 12 := .close 73 0xa354a563a362635265b8638785b6a395a574a2748673657365b27632b261a7906180a74063206387b175a094a064b75364826082a062a7427632a291648160816371632092738273617390736182615260527032632032108273658260525271427121303210b397a1948273b753213032109475957391734031213097838573817380735073975392535371437132717031
private theorem box27919_12_gram144_checked : box27919_12_gram144.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram140_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram144_run (by decide +kernel)

def box27919_12_gram140 : Tree 12 := .split 8 0x21303210213032102130547182713271 3 7 (88753184350791) box27919_12_gram141 box27919_12_gram144
private theorem box27919_12_gram140_checked : box27919_12_gram140.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram139_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram140_run box27919_12_gram140_left_eq box27919_12_gram140_right_eq box27919_12_gram141_checked box27919_12_gram144_checked

private def box27919_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram139_right.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_12_gram145_run0 : Option (Grid 12) := box27919_12_gram145_run0Rows.map Grid.ofRows
private theorem box27919_12_gram145_run0_eq : (box27919_12_gram139_right.bind (run row27919Orientation.signs 1 0x5471)) = box27919_12_gram145_run0 := by decide +kernel

private theorem box27919_12_gram145_run : box27919_12_gram139_right.bind (run row27919Orientation.signs 1 0x5471) = box27919_12_gram145_run0 :=
  box27919_12_gram145_run0_eq

private def box27919_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram145_run0 0 0 3 7 (88753184350791) false).map Grid.toRows)
private def box27919_12_gram145_left : Option (Grid 12) := box27919_12_gram145_leftRows.map Grid.ofRows
private theorem box27919_12_gram145_left_eq : splitChild? row27919Orientation.signs box27919_12_gram145_run0 0 0 3 7 (88753184350791) false = box27919_12_gram145_left := by decide +kernel

private def box27919_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram145_run0 0 0 3 7 (88753184350791) true).map Grid.toRows)
private def box27919_12_gram145_right : Option (Grid 12) := box27919_12_gram145_rightRows.map Grid.ofRows
private theorem box27919_12_gram145_right_eq : splitChild? row27919Orientation.signs box27919_12_gram145_run0 0 0 3 7 (88753184350791) true = box27919_12_gram145_right := by decide +kernel

private def box27919_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram145_left.bind (run row27919Orientation.signs 11 0x21809573827391733270978381738073975353717031))).map Grid.toRows)
private def box27919_12_gram146_run0 : Option (Grid 12) := box27919_12_gram146_run0Rows.map Grid.ofRows
private theorem box27919_12_gram146_run0_eq : (box27919_12_gram145_left.bind (run row27919Orientation.signs 11 0x21809573827391733270978381738073975353717031)) = box27919_12_gram146_run0 := by decide +kernel

private theorem box27919_12_gram146_run : box27919_12_gram145_left.bind (run row27919Orientation.signs 11 0x21809573827391733270978381738073975353717031) = box27919_12_gram146_run0 :=
  box27919_12_gram146_run0_eq

private def box27919_12_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram146_run0 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27919_12_gram146_left : Option (Grid 12) := box27919_12_gram146_leftRows.map Grid.ofRows
private theorem box27919_12_gram146_left_eq : splitChild? row27919Orientation.signs box27919_12_gram146_run0 0 0 1 7 (-76395330172831) false = box27919_12_gram146_left := by decide +kernel

private def box27919_12_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram146_run0 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27919_12_gram146_right : Option (Grid 12) := box27919_12_gram146_rightRows.map Grid.ofRows
private theorem box27919_12_gram146_right_eq : splitChild? row27919Orientation.signs box27919_12_gram146_run0 0 0 1 7 (-76395330172831) true = box27919_12_gram146_right := by decide +kernel

private def box27919_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram146_left.bind (run row27919Orientation.signs 32 0x40a990a49073a0927092a062a281a8902130972060a8329792a5a095a174a893a793a593a193a543a072a352a842a742a791a291827142712180528792a5a395a295a184a574a1749273a842a742a891a791a291857194718471827142714031218092703270a194987382735273917381739073807397539453925394715471537143718271327150717031))).map Grid.toRows)
private def box27919_12_gram147_run0 : Option (Grid 12) := box27919_12_gram147_run0Rows.map Grid.ofRows
private theorem box27919_12_gram147_run0_eq : (box27919_12_gram146_left.bind (run row27919Orientation.signs 32 0x40a990a49073a0927092a062a281a8902130972060a8329792a5a095a174a893a793a593a193a543a072a352a842a742a791a291827142712180528792a5a395a295a184a574a1749273a842a742a891a791a291857194718471827142714031218092703270a194987382735273917381739073807397539453925394715471537143718271327150717031)) = box27919_12_gram147_run0 := by decide +kernel

private def box27919_12_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram147_run0.bind (run row27919Orientation.signs 32 0x40a990a49073a0927092a062a281a8902130972060a8329792a5a095a174a893a793a593a193a543a072a352a842a742a791a291827142712180528792a5a395a295a184a574a1749273a842))).map Grid.toRows)
private def box27919_12_gram147_run32 : Option (Grid 12) := box27919_12_gram147_run32Rows.map Grid.ofRows
private theorem box27919_12_gram147_run32_eq : (box27919_12_gram147_run0.bind (run row27919Orientation.signs 32 0x40a990a49073a0927092a062a281a8902130972060a8329792a5a095a174a893a793a593a193a543a072a352a842a742a791a291827142712180528792a5a395a295a184a574a1749273a842)) = box27919_12_gram147_run32 := by decide +kernel

private def box27919_12_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram147_run32.bind (run row27919Orientation.signs 6 0x40a990a49073a0927092a062))).map Grid.toRows)
private def box27919_12_gram147_run64 : Option (Grid 12) := box27919_12_gram147_run64Rows.map Grid.ofRows
private theorem box27919_12_gram147_run64_eq : (box27919_12_gram147_run32.bind (run row27919Orientation.signs 6 0x40a990a49073a0927092a062)) = box27919_12_gram147_run64 := by decide +kernel

private theorem box27919_12_gram147_run : box27919_12_gram146_left.bind (run row27919Orientation.signs 70 0x40a990a49073a0927092a062a281a8902130972060a8329792a5a095a174a893a793a593a193a543a072a352a842a742a791a291827142712180528792a5a395a295a184a574a1749273a842a742a891a791a291857194718471827142714031218092703270a194987382735273917381739073807397539453925394715471537143718271327150717031) = box27919_12_gram147_run64 :=
  run_from_eq row27919Orientation.signs 32 38 0x40a990a49073a0927092a062a281a8902130972060a8329792a5a095a174a893a793a593a193a543a072a352a842a742a791a291827142712180528792a5a395a295a184a574a1749273a842a742a891a791a291857194718471827142714031218092703270a194987382735273917381739073807397539453925394715471537143718271327150717031 box27919_12_gram147_run0_eq (run_from_eq row27919Orientation.signs 32 6 0x40a990a49073a0927092a062a281a8902130972060a8329792a5a095a174a893a793a593a193a543a072a352a842a742a791a291827142712180528792a5a395a295a184a574a1749273a842 box27919_12_gram147_run32_eq (box27919_12_gram147_run64_eq))

def box27919_12_gram147 : Tree 12 := .close 70 0x40a990a49073a0927092a062a281a8902130972060a8329792a5a095a174a893a793a593a193a543a072a352a842a742a791a291827142712180528792a5a395a295a184a574a1749273a842a742a891a791a291857194718471827142714031218092703270a194987382735273917381739073807397539453925394715471537143718271327150717031
private theorem box27919_12_gram147_checked : box27919_12_gram147.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram146_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram147_run (by decide +kernel)

private def box27919_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram146_right.bind (run row27919Orientation.signs 32 0x42a992a5a574a27494a3a793a753a543a35242712180a395a295a574927382735273a742a791a29194714271218092703270a194917390738073975394539253947154715371437182717031))).map Grid.toRows)
private def box27919_12_gram148_run0 : Option (Grid 12) := box27919_12_gram148_run0Rows.map Grid.ofRows
private theorem box27919_12_gram148_run0_eq : (box27919_12_gram146_right.bind (run row27919Orientation.signs 32 0x42a992a5a574a27494a3a793a753a543a35242712180a395a295a574927382735273a742a791a29194714271218092703270a194917390738073975394539253947154715371437182717031)) = box27919_12_gram148_run0 := by decide +kernel

private def box27919_12_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram148_run0.bind (run row27919Orientation.signs 6 0x42a992a5a574a27494a3a793))).map Grid.toRows)
private def box27919_12_gram148_run32 : Option (Grid 12) := box27919_12_gram148_run32Rows.map Grid.ofRows
private theorem box27919_12_gram148_run32_eq : (box27919_12_gram148_run0.bind (run row27919Orientation.signs 6 0x42a992a5a574a27494a3a793)) = box27919_12_gram148_run32 := by decide +kernel

private theorem box27919_12_gram148_run : box27919_12_gram146_right.bind (run row27919Orientation.signs 38 0x42a992a5a574a27494a3a793a753a543a35242712180a395a295a574927382735273a742a791a29194714271218092703270a194917390738073975394539253947154715371437182717031) = box27919_12_gram148_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0x42a992a5a574a27494a3a793a753a543a35242712180a395a295a574927382735273a742a791a29194714271218092703270a194917390738073975394539253947154715371437182717031 box27919_12_gram148_run0_eq (box27919_12_gram148_run32_eq)

def box27919_12_gram148 : Tree 12 := .close 38 0x42a992a5a574a27494a3a793a753a543a35242712180a395a295a574927382735273a742a791a29194714271218092703270a194917390738073975394539253947154715371437182717031
private theorem box27919_12_gram148_checked : box27919_12_gram148.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram146_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram148_run (by decide +kernel)

def box27919_12_gram146 : Tree 12 := .split 11 0x21809573827391733270978381738073975353717031 1 7 (-76395330172831) box27919_12_gram147 box27919_12_gram148
private theorem box27919_12_gram146_checked : box27919_12_gram146.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram145_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram146_run box27919_12_gram146_left_eq box27919_12_gram146_right_eq box27919_12_gram147_checked box27919_12_gram148_checked

private def box27919_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram145_right.bind (run row27919Orientation.signs 32 0x9240942042a9429792a5a295a5749273427194a0a790a590a7403210a043a0626081218061a8a395a295a574a174a543a852a352a891a79192a5a395a295a574a174a843a543a352a791a395a295a574a274a17492738273a791321061b89475a394a1946184957391738471427140314280218050975287947597839873957385738273817390738073975392535371437132717031))).map Grid.toRows)
private def box27919_12_gram149_run0 : Option (Grid 12) := box27919_12_gram149_run0Rows.map Grid.ofRows
private theorem box27919_12_gram149_run0_eq : (box27919_12_gram145_right.bind (run row27919Orientation.signs 32 0x9240942042a9429792a5a295a5749273427194a0a790a590a7403210a043a0626081218061a8a395a295a574a174a543a852a352a891a79192a5a395a295a574a174a843a543a352a791a395a295a574a274a17492738273a791321061b89475a394a1946184957391738471427140314280218050975287947597839873957385738273817390738073975392535371437132717031)) = box27919_12_gram149_run0 := by decide +kernel

private def box27919_12_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram149_run0.bind (run row27919Orientation.signs 32 0x9240942042a9429792a5a295a5749273427194a0a790a590a7403210a043a0626081218061a8a395a295a574a174a543a852a352a891a79192a5a395a295a574a174a843a543a352a791a395a295a574a274a1749273))).map Grid.toRows)
private def box27919_12_gram149_run32 : Option (Grid 12) := box27919_12_gram149_run32Rows.map Grid.ofRows
private theorem box27919_12_gram149_run32_eq : (box27919_12_gram149_run0.bind (run row27919Orientation.signs 32 0x9240942042a9429792a5a295a5749273427194a0a790a590a7403210a043a0626081218061a8a395a295a574a174a543a852a352a891a79192a5a395a295a574a174a843a543a352a791a395a295a574a274a1749273)) = box27919_12_gram149_run32 := by decide +kernel

private def box27919_12_gram149_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram149_run32.bind (run row27919Orientation.signs 11 0x9240942042a9429792a5a295a5749273427194a0a790))).map Grid.toRows)
private def box27919_12_gram149_run64 : Option (Grid 12) := box27919_12_gram149_run64Rows.map Grid.ofRows
private theorem box27919_12_gram149_run64_eq : (box27919_12_gram149_run32.bind (run row27919Orientation.signs 11 0x9240942042a9429792a5a295a5749273427194a0a790)) = box27919_12_gram149_run64 := by decide +kernel

private theorem box27919_12_gram149_run : box27919_12_gram145_right.bind (run row27919Orientation.signs 75 0x9240942042a9429792a5a295a5749273427194a0a790a590a7403210a043a0626081218061a8a395a295a574a174a543a852a352a891a79192a5a395a295a574a174a843a543a352a791a395a295a574a274a17492738273a791321061b89475a394a1946184957391738471427140314280218050975287947597839873957385738273817390738073975392535371437132717031) = box27919_12_gram149_run64 :=
  run_from_eq row27919Orientation.signs 32 43 0x9240942042a9429792a5a295a5749273427194a0a790a590a7403210a043a0626081218061a8a395a295a574a174a543a852a352a891a79192a5a395a295a574a174a843a543a352a791a395a295a574a274a17492738273a791321061b89475a394a1946184957391738471427140314280218050975287947597839873957385738273817390738073975392535371437132717031 box27919_12_gram149_run0_eq (run_from_eq row27919Orientation.signs 32 11 0x9240942042a9429792a5a295a5749273427194a0a790a590a7403210a043a0626081218061a8a395a295a574a174a543a852a352a891a79192a5a395a295a574a174a843a543a352a791a395a295a574a274a1749273 box27919_12_gram149_run32_eq (box27919_12_gram149_run64_eq))

def box27919_12_gram149 : Tree 12 := .close 75 0x9240942042a9429792a5a295a5749273427194a0a790a590a7403210a043a0626081218061a8a395a295a574a174a543a852a352a891a79192a5a395a295a574a174a843a543a352a791a395a295a574a274a17492738273a791321061b89475a394a1946184957391738471427140314280218050975287947597839873957385738273817390738073975392535371437132717031
private theorem box27919_12_gram149_checked : box27919_12_gram149.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram145_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram149_run (by decide +kernel)

def box27919_12_gram145 : Tree 12 := .split 1 0x5471 3 7 (88753184350791) box27919_12_gram146 box27919_12_gram149
private theorem box27919_12_gram145_checked : box27919_12_gram145.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram139_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram145_run box27919_12_gram145_left_eq box27919_12_gram145_right_eq box27919_12_gram146_checked box27919_12_gram149_checked

def box27919_12_gram139 : Tree 12 := .split 19 0x4281213032104350213032109783827350212130321098759783857381732173975353713271 1 7 (-81929460027095) box27919_12_gram140 box27919_12_gram145
theorem box27919_12_gram139_checked : box27919_12_gram139.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram123_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram139_run box27919_12_gram139_left_eq box27919_12_gram139_right_eq box27919_12_gram140_checked box27919_12_gram145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
