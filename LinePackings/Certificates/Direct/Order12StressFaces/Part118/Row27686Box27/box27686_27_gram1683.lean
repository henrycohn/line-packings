module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1673_right.bind (run row27686Orientation.signs 2 0x75a17031))).map Grid.toRows)
private def box27686_27_gram1683_run0 : Option (Grid 12) := box27686_27_gram1683_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1683_run0_eq : (box27686_27_gram1673_right.bind (run row27686Orientation.signs 2 0x75a17031)) = box27686_27_gram1683_run0 := by decide +kernel

private theorem box27686_27_gram1683_run : box27686_27_gram1673_right.bind (run row27686Orientation.signs 2 0x75a17031) = box27686_27_gram1683_run0 :=
  box27686_27_gram1683_run0_eq

private def box27686_27_gram1683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1683_run0 0 0 3 7 (108856998027149) false).map Grid.toRows)
private def box27686_27_gram1683_left : Option (Grid 12) := box27686_27_gram1683_leftRows.map Grid.ofRows
private theorem box27686_27_gram1683_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1683_run0 0 0 3 7 (108856998027149) false = box27686_27_gram1683_left := by decide +kernel

private def box27686_27_gram1683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1683_run0 0 0 3 7 (108856998027149) true).map Grid.toRows)
private def box27686_27_gram1683_right : Option (Grid 12) := box27686_27_gram1683_rightRows.map Grid.ofRows
private theorem box27686_27_gram1683_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1683_run0 0 0 3 7 (108856998027149) true = box27686_27_gram1683_right := by decide +kernel

private def box27686_27_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1683_left.bind (run row27686Orientation.signs 10 0x7653637232702173507376536372607270313270))).map Grid.toRows)
private def box27686_27_gram1684_run0 : Option (Grid 12) := box27686_27_gram1684_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1684_run0_eq : (box27686_27_gram1683_left.bind (run row27686Orientation.signs 10 0x7653637232702173507376536372607270313270)) = box27686_27_gram1684_run0 := by decide +kernel

private theorem box27686_27_gram1684_run : box27686_27_gram1683_left.bind (run row27686Orientation.signs 10 0x7653637232702173507376536372607270313270) = box27686_27_gram1684_run0 :=
  box27686_27_gram1684_run0_eq

private def box27686_27_gram1684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1684_run0 0 0 1 10 (90355988240424) false).map Grid.toRows)
private def box27686_27_gram1684_left : Option (Grid 12) := box27686_27_gram1684_leftRows.map Grid.ofRows
private theorem box27686_27_gram1684_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1684_run0 0 0 1 10 (90355988240424) false = box27686_27_gram1684_left := by decide +kernel

private def box27686_27_gram1684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1684_run0 0 0 1 10 (90355988240424) true).map Grid.toRows)
private def box27686_27_gram1684_right : Option (Grid 12) := box27686_27_gram1684_rightRows.map Grid.ofRows
private theorem box27686_27_gram1684_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1684_run0 0 0 1 10 (90355988240424) true = box27686_27_gram1684_right := by decide +kernel

private def box27686_27_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1684_left.bind (run row27686Orientation.signs 19 0x6175817376534051503184905371405184a084909830a0738073637287a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1685_run0 : Option (Grid 12) := box27686_27_gram1685_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1685_run0_eq : (box27686_27_gram1684_left.bind (run row27686Orientation.signs 19 0x6175817376534051503184905371405184a084909830a0738073637287a175a154a1a471a371)) = box27686_27_gram1685_run0 := by decide +kernel

private theorem box27686_27_gram1685_run : box27686_27_gram1684_left.bind (run row27686Orientation.signs 19 0x6175817376534051503184905371405184a084909830a0738073637287a175a154a1a471a371) = box27686_27_gram1685_run0 :=
  box27686_27_gram1685_run0_eq

private def box27686_27_gram1685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1685_run0 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram1685_left : Option (Grid 12) := box27686_27_gram1685_leftRows.map Grid.ofRows
private theorem box27686_27_gram1685_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1685_run0 0 0 1 7 (-33823315091178) false = box27686_27_gram1685_left := by decide +kernel

private def box27686_27_gram1685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1685_run0 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram1685_right : Option (Grid 12) := box27686_27_gram1685_rightRows.map Grid.ofRows
private theorem box27686_27_gram1685_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1685_run0 0 0 1 7 (-33823315091178) true = box27686_27_gram1685_right := by decide +kernel

private def box27686_27_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1685_left.bind (run row27686Orientation.signs 32 0x64909680648084609840864086b996b8967586756084849397838673807397536453984390436352763287a185a152a15471637153714371405195418541503184a032a021a06370327043a76175608452738173a07380737653645391436472a072607287a175a184a154a142a1a4715471a371637153714371a27170316370))).map Grid.toRows)
private def box27686_27_gram1686_run0 : Option (Grid 12) := box27686_27_gram1686_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1686_run0_eq : (box27686_27_gram1685_left.bind (run row27686Orientation.signs 32 0x64909680648084609840864086b996b8967586756084849397838673807397536453984390436352763287a185a152a15471637153714371405195418541503184a032a021a06370327043a76175608452738173a07380737653645391436472a072607287a175a184a154a142a1a4715471a371637153714371a27170316370)) = box27686_27_gram1686_run0 := by decide +kernel

private def box27686_27_gram1686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1686_run0.bind (run row27686Orientation.signs 32 0x64909680648084609840864086b996b8967586756084849397838673807397536453984390436352763287a185a152a154716371537143714051954185415031))).map Grid.toRows)
private def box27686_27_gram1686_run32 : Option (Grid 12) := box27686_27_gram1686_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1686_run32_eq : (box27686_27_gram1686_run0.bind (run row27686Orientation.signs 32 0x64909680648084609840864086b996b8967586756084849397838673807397536453984390436352763287a185a152a154716371537143714051954185415031)) = box27686_27_gram1686_run32 := by decide +kernel

private theorem box27686_27_gram1686_run : box27686_27_gram1685_left.bind (run row27686Orientation.signs 64 0x64909680648084609840864086b996b8967586756084849397838673807397536453984390436352763287a185a152a15471637153714371405195418541503184a032a021a06370327043a76175608452738173a07380737653645391436472a072607287a175a184a154a142a1a4715471a371637153714371a27170316370) = box27686_27_gram1686_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x64909680648084609840864086b996b8967586756084849397838673807397536453984390436352763287a185a152a15471637153714371405195418541503184a032a021a06370327043a76175608452738173a07380737653645391436472a072607287a175a184a154a142a1a4715471a371637153714371a27170316370 box27686_27_gram1686_run0_eq (box27686_27_gram1686_run32_eq)

def box27686_27_gram1686 : Tree 12 := .close 64 0x64909680648084609840864086b996b8967586756084849397838673807397536453984390436352763287a185a152a15471637153714371405195418541503184a032a021a06370327043a76175608452738173a07380737653645391436472a072607287a175a184a154a142a1a4715471a371637153714371a27170316370
private theorem box27686_27_gram1686_checked : box27686_27_gram1686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1685_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1686_run (by decide +kernel)

private def box27686_27_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1685_right.bind (run row27686Orientation.signs 32 0x98b6967586719571762121a0983096b8867561759783867385738173807391439043763287a163715371a271637032706175607587a38173a07350737653607275a1a3715371437170316370))).map Grid.toRows)
private def box27686_27_gram1687_run0 : Option (Grid 12) := box27686_27_gram1687_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1687_run0_eq : (box27686_27_gram1685_right.bind (run row27686Orientation.signs 32 0x98b6967586719571762121a0983096b8867561759783867385738173807391439043763287a163715371a271637032706175607587a38173a07350737653607275a1a3715371437170316370)) = box27686_27_gram1687_run0 := by decide +kernel

private def box27686_27_gram1687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1687_run0.bind (run row27686Orientation.signs 6 0x98b6967586719571762121a0))).map Grid.toRows)
private def box27686_27_gram1687_run32 : Option (Grid 12) := box27686_27_gram1687_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1687_run32_eq : (box27686_27_gram1687_run0.bind (run row27686Orientation.signs 6 0x98b6967586719571762121a0)) = box27686_27_gram1687_run32 := by decide +kernel

private theorem box27686_27_gram1687_run : box27686_27_gram1685_right.bind (run row27686Orientation.signs 38 0x98b6967586719571762121a0983096b8867561759783867385738173807391439043763287a163715371a271637032706175607587a38173a07350737653607275a1a3715371437170316370) = box27686_27_gram1687_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b6967586719571762121a0983096b8867561759783867385738173807391439043763287a163715371a271637032706175607587a38173a07350737653607275a1a3715371437170316370 box27686_27_gram1687_run0_eq (box27686_27_gram1687_run32_eq)

def box27686_27_gram1687 : Tree 12 := .close 38 0x98b6967586719571762121a0983096b8867561759783867385738173807391439043763287a163715371a271637032706175607587a38173a07350737653607275a1a3715371437170316370
private theorem box27686_27_gram1687_checked : box27686_27_gram1687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1685_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1687_run (by decide +kernel)

def box27686_27_gram1685 : Tree 12 := .split 19 0x6175817376534051503184905371405184a084909830a0738073637287a175a154a1a471a371 1 7 (-33823315091178) box27686_27_gram1686 box27686_27_gram1687
private theorem box27686_27_gram1685_checked : box27686_27_gram1685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1684_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1685_run box27686_27_gram1685_left_eq box27686_27_gram1685_right_eq box27686_27_gram1686_checked box27686_27_gram1687_checked

private def box27686_27_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1684_right.bind (run row27686Orientation.signs 5 0x4051637275a154a1a471))).map Grid.toRows)
private def box27686_27_gram1688_run0 : Option (Grid 12) := box27686_27_gram1688_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1688_run0_eq : (box27686_27_gram1684_right.bind (run row27686Orientation.signs 5 0x4051637275a154a1a471)) = box27686_27_gram1688_run0 := by decide +kernel

private theorem box27686_27_gram1688_run : box27686_27_gram1684_right.bind (run row27686Orientation.signs 5 0x4051637275a154a1a471) = box27686_27_gram1688_run0 :=
  box27686_27_gram1688_run0_eq

private def box27686_27_gram1688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1688_run0 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram1688_left : Option (Grid 12) := box27686_27_gram1688_leftRows.map Grid.ofRows
private theorem box27686_27_gram1688_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1688_run0 0 0 1 7 (-33823315091178) false = box27686_27_gram1688_left := by decide +kernel

private def box27686_27_gram1688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1688_run0 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram1688_right : Option (Grid 12) := box27686_27_gram1688_rightRows.map Grid.ofRows
private theorem box27686_27_gram1688_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1688_run0 0 0 1 7 (-33823315091178) true = box27686_27_gram1688_right := by decide +kernel

private def box27686_27_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1688_left.bind (run row27686Orientation.signs 32 0x826186b996b896758675617597838673857382738173975398437632637153714371954184a032a021a063703270983043a76175607587a3a0738073507376539143a072607287a175a1a4715471a37153714371a2717031))).map Grid.toRows)
private def box27686_27_gram1689_run0 : Option (Grid 12) := box27686_27_gram1689_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1689_run0_eq : (box27686_27_gram1688_left.bind (run row27686Orientation.signs 32 0x826186b996b896758675617597838673857382738173975398437632637153714371954184a032a021a063703270983043a76175607587a3a0738073507376539143a072607287a175a1a4715471a37153714371a2717031)) = box27686_27_gram1689_run0 := by decide +kernel

private def box27686_27_gram1689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1689_run0.bind (run row27686Orientation.signs 12 0x826186b996b8967586756175978386738573827381739753))).map Grid.toRows)
private def box27686_27_gram1689_run32 : Option (Grid 12) := box27686_27_gram1689_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1689_run32_eq : (box27686_27_gram1689_run0.bind (run row27686Orientation.signs 12 0x826186b996b8967586756175978386738573827381739753)) = box27686_27_gram1689_run32 := by decide +kernel

private theorem box27686_27_gram1689_run : box27686_27_gram1688_left.bind (run row27686Orientation.signs 44 0x826186b996b896758675617597838673857382738173975398437632637153714371954184a032a021a063703270983043a76175607587a3a0738073507376539143a072607287a175a1a4715471a37153714371a2717031) = box27686_27_gram1689_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b896758675617597838673857382738173975398437632637153714371954184a032a021a063703270983043a76175607587a3a0738073507376539143a072607287a175a1a4715471a37153714371a2717031 box27686_27_gram1689_run0_eq (box27686_27_gram1689_run32_eq)

def box27686_27_gram1689 : Tree 12 := .close 44 0x826186b996b896758675617597838673857382738173975398437632637153714371954184a032a021a063703270983043a76175607587a3a0738073507376539143a072607287a175a1a4715471a37153714371a2717031
private theorem box27686_27_gram1689_checked : box27686_27_gram1689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1688_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1689_run (by decide +kernel)

private def box27686_27_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1688_right.bind (run row27686Orientation.signs 32 0x98b6967586719571762121a0983096b8867561759783867385738173807391439043763263715371a27121a06370327098306175607587a3a073807350737653a072607287a175a1a37153714371a2717031))).map Grid.toRows)
private def box27686_27_gram1690_run0 : Option (Grid 12) := box27686_27_gram1690_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1690_run0_eq : (box27686_27_gram1688_right.bind (run row27686Orientation.signs 32 0x98b6967586719571762121a0983096b8867561759783867385738173807391439043763263715371a27121a06370327098306175607587a3a073807350737653a072607287a175a1a37153714371a2717031)) = box27686_27_gram1690_run0 := by decide +kernel

private def box27686_27_gram1690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1690_run0.bind (run row27686Orientation.signs 9 0x98b6967586719571762121a0983096b88675))).map Grid.toRows)
private def box27686_27_gram1690_run32 : Option (Grid 12) := box27686_27_gram1690_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1690_run32_eq : (box27686_27_gram1690_run0.bind (run row27686Orientation.signs 9 0x98b6967586719571762121a0983096b88675)) = box27686_27_gram1690_run32 := by decide +kernel

private theorem box27686_27_gram1690_run : box27686_27_gram1688_right.bind (run row27686Orientation.signs 41 0x98b6967586719571762121a0983096b8867561759783867385738173807391439043763263715371a27121a06370327098306175607587a3a073807350737653a072607287a175a1a37153714371a2717031) = box27686_27_gram1690_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b6967586719571762121a0983096b8867561759783867385738173807391439043763263715371a27121a06370327098306175607587a3a073807350737653a072607287a175a1a37153714371a2717031 box27686_27_gram1690_run0_eq (box27686_27_gram1690_run32_eq)

def box27686_27_gram1690 : Tree 12 := .close 41 0x98b6967586719571762121a0983096b8867561759783867385738173807391439043763263715371a27121a06370327098306175607587a3a073807350737653a072607287a175a1a37153714371a2717031
private theorem box27686_27_gram1690_checked : box27686_27_gram1690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1688_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1690_run (by decide +kernel)

def box27686_27_gram1688 : Tree 12 := .split 5 0x4051637275a154a1a471 1 7 (-33823315091178) box27686_27_gram1689 box27686_27_gram1690
private theorem box27686_27_gram1688_checked : box27686_27_gram1688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1684_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1688_run box27686_27_gram1688_left_eq box27686_27_gram1688_right_eq box27686_27_gram1689_checked box27686_27_gram1690_checked

def box27686_27_gram1684 : Tree 12 := .split 10 0x7653637232702173507376536372607270313270 1 10 (90355988240424) box27686_27_gram1685 box27686_27_gram1688
private theorem box27686_27_gram1684_checked : box27686_27_gram1684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1683_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1684_run box27686_27_gram1684_left_eq box27686_27_gram1684_right_eq box27686_27_gram1685_checked box27686_27_gram1688_checked

private def box27686_27_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1683_right.bind (run row27686Orientation.signs 6 0x32702173a072607270313270))).map Grid.toRows)
private def box27686_27_gram1691_run0 : Option (Grid 12) := box27686_27_gram1691_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1691_run0_eq : (box27686_27_gram1683_right.bind (run row27686Orientation.signs 6 0x32702173a072607270313270)) = box27686_27_gram1691_run0 := by decide +kernel

private theorem box27686_27_gram1691_run : box27686_27_gram1683_right.bind (run row27686Orientation.signs 6 0x32702173a072607270313270) = box27686_27_gram1691_run0 :=
  box27686_27_gram1691_run0_eq

private def box27686_27_gram1691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1691_run0 0 0 1 10 (90355988240424) false).map Grid.toRows)
private def box27686_27_gram1691_left : Option (Grid 12) := box27686_27_gram1691_leftRows.map Grid.ofRows
private theorem box27686_27_gram1691_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1691_run0 0 0 1 10 (90355988240424) false = box27686_27_gram1691_left := by decide +kernel

private def box27686_27_gram1691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1691_run0 0 0 1 10 (90355988240424) true).map Grid.toRows)
private def box27686_27_gram1691_right : Option (Grid 12) := box27686_27_gram1691_rightRows.map Grid.ofRows
private theorem box27686_27_gram1691_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1691_run0 0 0 1 10 (90355988240424) true = box27686_27_gram1691_right := by decide +kernel

private def box27686_27_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1691_left.bind (run row27686Orientation.signs 32 0x617576536370765363707653637076536370765364536370602121a043906175817376539043615287a152a16371a271527121a0439063725371a271403184a021a084909830b0a843a78173a07380737653637287a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_27_gram1692_run0 : Option (Grid 12) := box27686_27_gram1692_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1692_run0_eq : (box27686_27_gram1691_left.bind (run row27686Orientation.signs 32 0x617576536370765363707653637076536370765364536370602121a043906175817376539043615287a152a16371a271527121a0439063725371a271403184a021a084909830b0a843a78173a07380737653637287a175a154a1a471a371a271)) = box27686_27_gram1692_run0 := by decide +kernel

private def box27686_27_gram1692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1692_run0.bind (run row27686Orientation.signs 16 0x617576536370765363707653637076536370765364536370602121a043906175))).map Grid.toRows)
private def box27686_27_gram1692_run32 : Option (Grid 12) := box27686_27_gram1692_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1692_run32_eq : (box27686_27_gram1692_run0.bind (run row27686Orientation.signs 16 0x617576536370765363707653637076536370765364536370602121a043906175)) = box27686_27_gram1692_run32 := by decide +kernel

private theorem box27686_27_gram1692_run : box27686_27_gram1691_left.bind (run row27686Orientation.signs 48 0x617576536370765363707653637076536370765364536370602121a043906175817376539043615287a152a16371a271527121a0439063725371a271403184a021a084909830b0a843a78173a07380737653637287a175a154a1a471a371a271) = box27686_27_gram1692_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x617576536370765363707653637076536370765364536370602121a043906175817376539043615287a152a16371a271527121a0439063725371a271403184a021a084909830b0a843a78173a07380737653637287a175a154a1a471a371a271 box27686_27_gram1692_run0_eq (box27686_27_gram1692_run32_eq)

private def box27686_27_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1692_run32 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram1692_left : Option (Grid 12) := box27686_27_gram1692_leftRows.map Grid.ofRows
private theorem box27686_27_gram1692_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1692_run32 0 0 1 7 (-33823315091178) false = box27686_27_gram1692_left := by decide +kernel

private def box27686_27_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1692_run32 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram1692_right : Option (Grid 12) := box27686_27_gram1692_rightRows.map Grid.ofRows
private theorem box27686_27_gram1692_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1692_run32 0 0 1 7 (-33823315091178) true = box27686_27_gram1692_right := by decide +kernel

private def box27686_27_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1692_left.bind (run row27686Orientation.signs 32 0x861086b996b861b8b197b176967586756175608497838673975364539843b79287a185a1b78164719541854197314031762184a092a0b1a021a084906370a940b740b09843a7b19761a56175a983b78397838173a0738073a65376539843914390436472a0726072635287a175a184a154a142a1a4715471a37153714371a2715271327197317031))).map Grid.toRows)
private def box27686_27_gram1693_run0 : Option (Grid 12) := box27686_27_gram1693_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1693_run0_eq : (box27686_27_gram1692_left.bind (run row27686Orientation.signs 32 0x861086b996b861b8b197b176967586756175608497838673975364539843b79287a185a1b78164719541854197314031762184a092a0b1a021a084906370a940b740b09843a7b19761a56175a983b78397838173a0738073a65376539843914390436472a0726072635287a175a184a154a142a1a4715471a37153714371a2715271327197317031)) = box27686_27_gram1693_run0 := by decide +kernel

private def box27686_27_gram1693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1693_run0.bind (run row27686Orientation.signs 32 0x861086b996b861b8b197b176967586756175608497838673975364539843b79287a185a1b78164719541854197314031762184a092a0b1a021a084906370a940b740b09843a7b197))).map Grid.toRows)
private def box27686_27_gram1693_run32 : Option (Grid 12) := box27686_27_gram1693_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1693_run32_eq : (box27686_27_gram1693_run0.bind (run row27686Orientation.signs 32 0x861086b996b861b8b197b176967586756175608497838673975364539843b79287a185a1b78164719541854197314031762184a092a0b1a021a084906370a940b740b09843a7b197)) = box27686_27_gram1693_run32 := by decide +kernel

private def box27686_27_gram1693_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1693_run32.bind (run row27686Orientation.signs 4 0x861086b996b861b8))).map Grid.toRows)
private def box27686_27_gram1693_run64 : Option (Grid 12) := box27686_27_gram1693_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1693_run64_eq : (box27686_27_gram1693_run32.bind (run row27686Orientation.signs 4 0x861086b996b861b8)) = box27686_27_gram1693_run64 := by decide +kernel

private theorem box27686_27_gram1693_run : box27686_27_gram1692_left.bind (run row27686Orientation.signs 68 0x861086b996b861b8b197b176967586756175608497838673975364539843b79287a185a1b78164719541854197314031762184a092a0b1a021a084906370a940b740b09843a7b19761a56175a983b78397838173a0738073a65376539843914390436472a0726072635287a175a184a154a142a1a4715471a37153714371a2715271327197317031) = box27686_27_gram1693_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x861086b996b861b8b197b176967586756175608497838673975364539843b79287a185a1b78164719541854197314031762184a092a0b1a021a084906370a940b740b09843a7b19761a56175a983b78397838173a0738073a65376539843914390436472a0726072635287a175a184a154a142a1a4715471a37153714371a2715271327197317031 box27686_27_gram1693_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x861086b996b861b8b197b176967586756175608497838673975364539843b79287a185a1b78164719541854197314031762184a092a0b1a021a084906370a940b740b09843a7b197 box27686_27_gram1693_run32_eq (box27686_27_gram1693_run64_eq))

def box27686_27_gram1693 : Tree 12 := .close 68 0x861086b996b861b8b197b176967586756175608497838673975364539843b79287a185a1b78164719541854197314031762184a092a0b1a021a084906370a940b740b09843a7b19761a56175a983b78397838173a0738073a65376539843914390436472a0726072635287a175a184a154a142a1a4715471a37153714371a2715271327197317031
private theorem box27686_27_gram1693_checked : box27686_27_gram1693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1692_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1693_run (by decide +kernel)

private def box27686_27_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1692_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b8967561758673817380736352763287a152a195716371537152719741973121a063703270983032a761758173a073807376539143904360436472a072607287a175a142a1a471a371637153714371a27170316370))).map Grid.toRows)
private def box27686_27_gram1694_run0 : Option (Grid 12) := box27686_27_gram1694_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1694_run0_eq : (box27686_27_gram1692_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b8967561758673817380736352763287a152a195716371537152719741973121a063703270983032a761758173a073807376539143904360436472a072607287a175a142a1a471a371637153714371a27170316370)) = box27686_27_gram1694_run0 := by decide +kernel

private def box27686_27_gram1694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1694_run0.bind (run row27686Orientation.signs 15 0x70627681608186b996b8967561758673817380736352763287a152a19571))).map Grid.toRows)
private def box27686_27_gram1694_run32 : Option (Grid 12) := box27686_27_gram1694_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1694_run32_eq : (box27686_27_gram1694_run0.bind (run row27686Orientation.signs 15 0x70627681608186b996b8967561758673817380736352763287a152a19571)) = box27686_27_gram1694_run32 := by decide +kernel

private theorem box27686_27_gram1694_run : box27686_27_gram1692_right.bind (run row27686Orientation.signs 47 0x70627681608186b996b8967561758673817380736352763287a152a195716371537152719741973121a063703270983032a761758173a073807376539143904360436472a072607287a175a142a1a471a371637153714371a27170316370) = box27686_27_gram1694_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x70627681608186b996b8967561758673817380736352763287a152a195716371537152719741973121a063703270983032a761758173a073807376539143904360436472a072607287a175a142a1a471a371637153714371a27170316370 box27686_27_gram1694_run0_eq (box27686_27_gram1694_run32_eq)

def box27686_27_gram1694 : Tree 12 := .close 47 0x70627681608186b996b8967561758673817380736352763287a152a195716371537152719741973121a063703270983032a761758173a073807376539143904360436472a072607287a175a142a1a471a371637153714371a27170316370
private theorem box27686_27_gram1694_checked : box27686_27_gram1694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1692_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1694_run (by decide +kernel)

def box27686_27_gram1692 : Tree 12 := .split 48 0x617576536370765363707653637076536370765364536370602121a043906175817376539043615287a152a16371a271527121a0439063725371a271403184a021a084909830b0a843a78173a07380737653637287a175a154a1a471a371a271 1 7 (-33823315091178) box27686_27_gram1693 box27686_27_gram1694
private theorem box27686_27_gram1692_checked : box27686_27_gram1692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1691_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1692_run box27686_27_gram1692_left_eq box27686_27_gram1692_right_eq box27686_27_gram1693_checked box27686_27_gram1694_checked

private def box27686_27_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1691_right.bind (run row27686Orientation.signs 19 0x637252a121a08173765363727653637287a15371a27121a032a7a0737653637275a1a371a271))).map Grid.toRows)
private def box27686_27_gram1695_run0 : Option (Grid 12) := box27686_27_gram1695_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1695_run0_eq : (box27686_27_gram1691_right.bind (run row27686Orientation.signs 19 0x637252a121a08173765363727653637287a15371a27121a032a7a0737653637275a1a371a271)) = box27686_27_gram1695_run0 := by decide +kernel

private theorem box27686_27_gram1695_run : box27686_27_gram1691_right.bind (run row27686Orientation.signs 19 0x637252a121a08173765363727653637287a15371a27121a032a7a0737653637275a1a371a271) = box27686_27_gram1695_run0 :=
  box27686_27_gram1695_run0_eq

private def box27686_27_gram1695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1695_run0 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram1695_left : Option (Grid 12) := box27686_27_gram1695_leftRows.map Grid.ofRows
private theorem box27686_27_gram1695_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1695_run0 0 0 1 7 (-33823315091178) false = box27686_27_gram1695_left := by decide +kernel

private def box27686_27_gram1695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1695_run0 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram1695_right : Option (Grid 12) := box27686_27_gram1695_rightRows.map Grid.ofRows
private theorem box27686_27_gram1695_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1695_run0 0 0 1 7 (-33823315091178) true = box27686_27_gram1695_right := by decide +kernel

private def box27686_27_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1695_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978386739753984387a185a195418541762198a084a021a0a94043a761a561758173a0738073a6539143a072635275a1a4715471a371637153714371a271527132717031))).map Grid.toRows)
private def box27686_27_gram1696_run0 : Option (Grid 12) := box27686_27_gram1696_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1696_run0_eq : (box27686_27_gram1695_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978386739753984387a185a195418541762198a084a021a0a94043a761a561758173a0738073a6539143a072635275a1a4715471a371637153714371a271527132717031)) = box27686_27_gram1696_run0 := by decide +kernel

private def box27686_27_gram1696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1696_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69675867597838673))).map Grid.toRows)
private def box27686_27_gram1696_run32 : Option (Grid 12) := box27686_27_gram1696_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1696_run32_eq : (box27686_27_gram1696_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69675867597838673)) = box27686_27_gram1696_run32 := by decide +kernel

private theorem box27686_27_gram1696_run : box27686_27_gram1695_left.bind (run row27686Orientation.signs 39 0x86b996b898b696758675978386739753984387a185a195418541762198a084a021a0a94043a761a561758173a0738073a6539143a072635275a1a4715471a371637153714371a271527132717031) = box27686_27_gram1696_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b696758675978386739753984387a185a195418541762198a084a021a0a94043a761a561758173a0738073a6539143a072635275a1a4715471a371637153714371a271527132717031 box27686_27_gram1696_run0_eq (box27686_27_gram1696_run32_eq)

def box27686_27_gram1696 : Tree 12 := .close 39 0x86b996b898b696758675978386739753984387a185a195418541762198a084a021a0a94043a761a561758173a0738073a6539143a072635275a1a4715471a371637153714371a271527132717031
private theorem box27686_27_gram1696_checked : box27686_27_gram1696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1695_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1696_run (by decide +kernel)

private def box27686_27_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1695_right.bind (run row27686Orientation.signs 32 0x856252a18671826182a021a086b996b821a7967586756175978386738573527380737632957163715371a2719741973121a063703270983032a7617587a3a0738073765391439043a072607287a175a1a371537143717031))).map Grid.toRows)
private def box27686_27_gram1697_run0 : Option (Grid 12) := box27686_27_gram1697_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1697_run0_eq : (box27686_27_gram1695_right.bind (run row27686Orientation.signs 32 0x856252a18671826182a021a086b996b821a7967586756175978386738573527380737632957163715371a2719741973121a063703270983032a7617587a3a0738073765391439043a072607287a175a1a371537143717031)) = box27686_27_gram1697_run0 := by decide +kernel

private def box27686_27_gram1697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1697_run0.bind (run row27686Orientation.signs 12 0x856252a18671826182a021a086b996b821a7967586756175))).map Grid.toRows)
private def box27686_27_gram1697_run32 : Option (Grid 12) := box27686_27_gram1697_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1697_run32_eq : (box27686_27_gram1697_run0.bind (run row27686Orientation.signs 12 0x856252a18671826182a021a086b996b821a7967586756175)) = box27686_27_gram1697_run32 := by decide +kernel

private theorem box27686_27_gram1697_run : box27686_27_gram1695_right.bind (run row27686Orientation.signs 44 0x856252a18671826182a021a086b996b821a7967586756175978386738573527380737632957163715371a2719741973121a063703270983032a7617587a3a0738073765391439043a072607287a175a1a371537143717031) = box27686_27_gram1697_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x856252a18671826182a021a086b996b821a7967586756175978386738573527380737632957163715371a2719741973121a063703270983032a7617587a3a0738073765391439043a072607287a175a1a371537143717031 box27686_27_gram1697_run0_eq (box27686_27_gram1697_run32_eq)

def box27686_27_gram1697 : Tree 12 := .close 44 0x856252a18671826182a021a086b996b821a7967586756175978386738573527380737632957163715371a2719741973121a063703270983032a7617587a3a0738073765391439043a072607287a175a1a371537143717031
private theorem box27686_27_gram1697_checked : box27686_27_gram1697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1695_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1697_run (by decide +kernel)

def box27686_27_gram1695 : Tree 12 := .split 19 0x637252a121a08173765363727653637287a15371a27121a032a7a0737653637275a1a371a271 1 7 (-33823315091178) box27686_27_gram1696 box27686_27_gram1697
private theorem box27686_27_gram1695_checked : box27686_27_gram1695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1691_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1695_run box27686_27_gram1695_left_eq box27686_27_gram1695_right_eq box27686_27_gram1696_checked box27686_27_gram1697_checked

def box27686_27_gram1691 : Tree 12 := .split 6 0x32702173a072607270313270 1 10 (90355988240424) box27686_27_gram1692 box27686_27_gram1695
private theorem box27686_27_gram1691_checked : box27686_27_gram1691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1683_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1691_run box27686_27_gram1691_left_eq box27686_27_gram1691_right_eq box27686_27_gram1692_checked box27686_27_gram1695_checked

def box27686_27_gram1683 : Tree 12 := .split 2 0x75a17031 3 7 (108856998027149) box27686_27_gram1684 box27686_27_gram1691
theorem box27686_27_gram1683_checked : box27686_27_gram1683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1673_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1683_run box27686_27_gram1683_left_eq box27686_27_gram1683_right_eq box27686_27_gram1684_checked box27686_27_gram1691_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
