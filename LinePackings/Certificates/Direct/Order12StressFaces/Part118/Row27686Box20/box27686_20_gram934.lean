module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram933_left.bind (run row27686Orientation.signs 7 0x978398309230807387a132707031))).map Grid.toRows)
private def box27686_20_gram934_run0 : Option (Grid 12) := box27686_20_gram934_run0Rows.map Grid.ofRows
private theorem box27686_20_gram934_run0_eq : (box27686_20_gram933_left.bind (run row27686Orientation.signs 7 0x978398309230807387a132707031)) = box27686_20_gram934_run0 := by decide +kernel

private theorem box27686_20_gram934_run : box27686_20_gram933_left.bind (run row27686Orientation.signs 7 0x978398309230807387a132707031) = box27686_20_gram934_run0 :=
  box27686_20_gram934_run0_eq

private def box27686_20_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram934_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram934_left : Option (Grid 12) := box27686_20_gram934_leftRows.map Grid.ofRows
private theorem box27686_20_gram934_left_eq : splitChild? row27686Orientation.signs box27686_20_gram934_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram934_left := by decide +kernel

private def box27686_20_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram934_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram934_right : Option (Grid 12) := box27686_20_gram934_rightRows.map Grid.ofRows
private theorem box27686_20_gram934_right_eq : splitChild? row27686Orientation.signs box27686_20_gram934_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram934_right := by decide +kernel

private def box27686_20_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram934_left.bind (run row27686Orientation.signs 32 0x87a18741849081938173807387a14081987184719741874190318490917481939783918381738073984387a184a14081437184a0849043a7917491738173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_20_gram935_run0 : Option (Grid 12) := box27686_20_gram935_run0Rows.map Grid.ofRows
private theorem box27686_20_gram935_run0_eq : (box27686_20_gram934_left.bind (run row27686Orientation.signs 32 0x87a18741849081938173807387a14081987184719741874190318490917481939783918381738073984387a184a14081437184a0849043a7917491738173a073807387a1a471a3717031)) = box27686_20_gram935_run0 := by decide +kernel

private def box27686_20_gram935_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram935_run0.bind (run row27686Orientation.signs 5 0x87a18741849081938173))).map Grid.toRows)
private def box27686_20_gram935_run32 : Option (Grid 12) := box27686_20_gram935_run32Rows.map Grid.ofRows
private theorem box27686_20_gram935_run32_eq : (box27686_20_gram935_run0.bind (run row27686Orientation.signs 5 0x87a18741849081938173)) = box27686_20_gram935_run32 := by decide +kernel

private theorem box27686_20_gram935_run : box27686_20_gram934_left.bind (run row27686Orientation.signs 37 0x87a18741849081938173807387a14081987184719741874190318490917481939783918381738073984387a184a14081437184a0849043a7917491738173a073807387a1a471a3717031) = box27686_20_gram935_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x87a18741849081938173807387a14081987184719741874190318490917481939783918381738073984387a184a14081437184a0849043a7917491738173a073807387a1a471a3717031 box27686_20_gram935_run0_eq (box27686_20_gram935_run32_eq)

def box27686_20_gram935 : Tree 12 := .close 37 0x87a18741849081938173807387a14081987184719741874190318490917481939783918381738073984387a184a14081437184a0849043a7917491738173a073807387a1a471a3717031
private theorem box27686_20_gram935_checked : box27686_20_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram934_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram935_run (by decide +kernel)

private def box27686_20_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram934_right.bind (run row27686Orientation.signs 9 0x21737653914363723270607275a143717031))).map Grid.toRows)
private def box27686_20_gram936_run0 : Option (Grid 12) := box27686_20_gram936_run0Rows.map Grid.ofRows
private theorem box27686_20_gram936_run0_eq : (box27686_20_gram934_right.bind (run row27686Orientation.signs 9 0x21737653914363723270607275a143717031)) = box27686_20_gram936_run0 := by decide +kernel

private theorem box27686_20_gram936_run : box27686_20_gram934_right.bind (run row27686Orientation.signs 9 0x21737653914363723270607275a143717031) = box27686_20_gram936_run0 :=
  box27686_20_gram936_run0_eq

private def box27686_20_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram936_run0 0 0 1 10 (58767201607448) false).map Grid.toRows)
private def box27686_20_gram936_left : Option (Grid 12) := box27686_20_gram936_leftRows.map Grid.ofRows
private theorem box27686_20_gram936_left_eq : splitChild? row27686Orientation.signs box27686_20_gram936_run0 0 0 1 10 (58767201607448) false = box27686_20_gram936_left := by decide +kernel

private def box27686_20_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram936_run0 0 0 1 10 (58767201607448) true).map Grid.toRows)
private def box27686_20_gram936_right : Option (Grid 12) := box27686_20_gram936_rightRows.map Grid.ofRows
private theorem box27686_20_gram936_right_eq : splitChild? row27686Orientation.signs box27686_20_gram936_run0 0 0 1 10 (58767201607448) true = box27686_20_gram936_right := by decide +kernel

private def box27686_20_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram936_left.bind (run row27686Orientation.signs 32 0x765363707653849063709840765387a184a1b781a081408184906370b193b783b183918381738073765387a184a15471537164519830b3a8617584738173a0738073637287a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_20_gram937_run0 : Option (Grid 12) := box27686_20_gram937_run0Rows.map Grid.ofRows
private theorem box27686_20_gram937_run0_eq : (box27686_20_gram936_left.bind (run row27686Orientation.signs 32 0x765363707653849063709840765387a184a1b781a081408184906370b193b783b183918381738073765387a184a15471537164519830b3a8617584738173a0738073637287a175a154a1a471a371a271)) = box27686_20_gram937_run0 := by decide +kernel

private def box27686_20_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram937_run0.bind (run row27686Orientation.signs 8 0x765363707653849063709840765387a1))).map Grid.toRows)
private def box27686_20_gram937_run32 : Option (Grid 12) := box27686_20_gram937_run32Rows.map Grid.ofRows
private theorem box27686_20_gram937_run32_eq : (box27686_20_gram937_run0.bind (run row27686Orientation.signs 8 0x765363707653849063709840765387a1)) = box27686_20_gram937_run32 := by decide +kernel

private theorem box27686_20_gram937_run : box27686_20_gram936_left.bind (run row27686Orientation.signs 40 0x765363707653849063709840765387a184a1b781a081408184906370b193b783b183918381738073765387a184a15471537164519830b3a8617584738173a0738073637287a175a154a1a471a371a271) = box27686_20_gram937_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x765363707653849063709840765387a184a1b781a081408184906370b193b783b183918381738073765387a184a15471537164519830b3a8617584738173a0738073637287a175a154a1a471a371a271 box27686_20_gram937_run0_eq (box27686_20_gram937_run32_eq)

private def box27686_20_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram937_run32 0 0 3 7 (94807086472966) false).map Grid.toRows)
private def box27686_20_gram937_left : Option (Grid 12) := box27686_20_gram937_leftRows.map Grid.ofRows
private theorem box27686_20_gram937_left_eq : splitChild? row27686Orientation.signs box27686_20_gram937_run32 0 0 3 7 (94807086472966) false = box27686_20_gram937_left := by decide +kernel

private def box27686_20_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram937_run32 0 0 3 7 (94807086472966) true).map Grid.toRows)
private def box27686_20_gram937_right : Option (Grid 12) := box27686_20_gram937_rightRows.map Grid.ofRows
private theorem box27686_20_gram937_right_eq : splitChild? row27686Orientation.signs box27686_20_gram937_run32 0 0 3 7 (94807086472966) true = box27686_20_gram937_right := by decide +kernel

private def box27686_20_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram937_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b285867385738273b253763287a16387b58652868673827381737632637063876087763287a163a8a685a65385a1637032708640b3a864a58573527381738073a6536072a37153717031))).map Grid.toRows)
private def box27686_20_gram938_run0 : Option (Grid 12) := box27686_20_gram938_run0Rows.map Grid.ofRows
private theorem box27686_20_gram938_run0_eq : (box27686_20_gram937_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b285867385738273b253763287a16387b58652868673827381737632637063876087763287a163a8a685a65385a1637032708640b3a864a58573527381738073a6536072a37153717031)) = box27686_20_gram938_run0 := by decide +kernel

private def box27686_20_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram938_run0.bind (run row27686Orientation.signs 9 0x31203287218782b6b285867385738273b253))).map Grid.toRows)
private def box27686_20_gram938_run32 : Option (Grid 12) := box27686_20_gram938_run32Rows.map Grid.ofRows
private theorem box27686_20_gram938_run32_eq : (box27686_20_gram938_run0.bind (run row27686Orientation.signs 9 0x31203287218782b6b285867385738273b253)) = box27686_20_gram938_run32 := by decide +kernel

private theorem box27686_20_gram938_run : box27686_20_gram937_left.bind (run row27686Orientation.signs 41 0x31203287218782b6b285867385738273b253763287a16387b58652868673827381737632637063876087763287a163a8a685a65385a1637032708640b3a864a58573527381738073a6536072a37153717031) = box27686_20_gram938_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x31203287218782b6b285867385738273b253763287a16387b58652868673827381737632637063876087763287a163a8a685a65385a1637032708640b3a864a58573527381738073a6536072a37153717031 box27686_20_gram938_run0_eq (box27686_20_gram938_run32_eq)

def box27686_20_gram938 : Tree 12 := .close 41 0x31203287218782b6b285867385738273b253763287a16387b58652868673827381737632637063876087763287a163a8a685a65385a1637032708640b3a864a58573527381738073a6536072a37153717031
private theorem box27686_20_gram938_checked : box27686_20_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram937_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram938_run (by decide +kernel)

private def box27686_20_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram937_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b2858673b253763263a8b39882b6b5865286a685867385738273a653763287a185a1637063a8b2976087a6859783857381738073a6539253763287a185a1b7819541983192a0637032708640b19764a5a974a98397839183857352738173a0738073a65376536072a3716371537170316370))).map Grid.toRows)
private def box27686_20_gram939_run0 : Option (Grid 12) := box27686_20_gram939_run0Rows.map Grid.ofRows
private theorem box27686_20_gram939_run0_eq : (box27686_20_gram937_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b2858673b253763263a8b39882b6b5865286a685867385738273a653763287a185a1637063a8b2976087a6859783857381738073a6539253763287a185a1b7819541983192a0637032708640b19764a5a974a98397839183857352738173a0738073a65376536072a3716371537170316370)) = box27686_20_gram939_run0 := by decide +kernel

private def box27686_20_gram939_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram939_run0.bind (run row27686Orientation.signs 29 0x31203287218782b6b2858673b253763263a8b39882b6b5865286a685867385738273a653763287a185a1637063a8b2976087a685978385738173))).map Grid.toRows)
private def box27686_20_gram939_run32 : Option (Grid 12) := box27686_20_gram939_run32Rows.map Grid.ofRows
private theorem box27686_20_gram939_run32_eq : (box27686_20_gram939_run0.bind (run row27686Orientation.signs 29 0x31203287218782b6b2858673b253763263a8b39882b6b5865286a685867385738273a653763287a185a1637063a8b2976087a685978385738173)) = box27686_20_gram939_run32 := by decide +kernel

private theorem box27686_20_gram939_run : box27686_20_gram937_right.bind (run row27686Orientation.signs 61 0x31203287218782b6b2858673b253763263a8b39882b6b5865286a685867385738273a653763287a185a1637063a8b2976087a6859783857381738073a6539253763287a185a1b7819541983192a0637032708640b19764a5a974a98397839183857352738173a0738073a65376536072a3716371537170316370) = box27686_20_gram939_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x31203287218782b6b2858673b253763263a8b39882b6b5865286a685867385738273a653763287a185a1637063a8b2976087a6859783857381738073a6539253763287a185a1b7819541983192a0637032708640b19764a5a974a98397839183857352738173a0738073a65376536072a3716371537170316370 box27686_20_gram939_run0_eq (box27686_20_gram939_run32_eq)

def box27686_20_gram939 : Tree 12 := .close 61 0x31203287218782b6b2858673b253763263a8b39882b6b5865286a685867385738273a653763287a185a1637063a8b2976087a6859783857381738073a6539253763287a185a1b7819541983192a0637032708640b19764a5a974a98397839183857352738173a0738073a65376536072a3716371537170316370
private theorem box27686_20_gram939_checked : box27686_20_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram937_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram939_run (by decide +kernel)

def box27686_20_gram937 : Tree 12 := .split 40 0x765363707653849063709840765387a184a1b781a081408184906370b193b783b183918381738073765387a184a15471537164519830b3a8617584738173a0738073637287a175a154a1a471a371a271 3 7 (94807086472966) box27686_20_gram938 box27686_20_gram939
private theorem box27686_20_gram937_checked : box27686_20_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram936_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram937_run box27686_20_gram937_left_eq box27686_20_gram937_right_eq box27686_20_gram938_checked box27686_20_gram939_checked

private def box27686_20_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram936_right.bind (run row27686Orientation.signs 7 0x84a7637287a16175817375a1a471))).map Grid.toRows)
private def box27686_20_gram940_run0 : Option (Grid 12) := box27686_20_gram940_run0Rows.map Grid.ofRows
private theorem box27686_20_gram940_run0_eq : (box27686_20_gram936_right.bind (run row27686Orientation.signs 7 0x84a7637287a16175817375a1a471)) = box27686_20_gram940_run0 := by decide +kernel

private theorem box27686_20_gram940_run : box27686_20_gram936_right.bind (run row27686Orientation.signs 7 0x84a7637287a16175817375a1a471) = box27686_20_gram940_run0 :=
  box27686_20_gram940_run0_eq

private def box27686_20_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram940_run0 0 0 3 7 (94807086472966) false).map Grid.toRows)
private def box27686_20_gram940_left : Option (Grid 12) := box27686_20_gram940_leftRows.map Grid.ofRows
private theorem box27686_20_gram940_left_eq : splitChild? row27686Orientation.signs box27686_20_gram940_run0 0 0 3 7 (94807086472966) false = box27686_20_gram940_left := by decide +kernel

private def box27686_20_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram940_run0 0 0 3 7 (94807086472966) true).map Grid.toRows)
private def box27686_20_gram940_right : Option (Grid 12) := box27686_20_gram940_rightRows.map Grid.ofRows
private theorem box27686_20_gram940_right_eq : splitChild? row27686Orientation.signs box27686_20_gram940_run0 0 0 3 7 (94807086472966) true = box27686_20_gram940_right := by decide +kernel

private def box27686_20_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram940_left.bind (run row27686Orientation.signs 25 0x84908173807387a184a140818173807387a1817321737653635287a184a16370327085735273817376536072537170313270))).map Grid.toRows)
private def box27686_20_gram941_run0 : Option (Grid 12) := box27686_20_gram941_run0Rows.map Grid.ofRows
private theorem box27686_20_gram941_run0_eq : (box27686_20_gram940_left.bind (run row27686Orientation.signs 25 0x84908173807387a184a140818173807387a1817321737653635287a184a16370327085735273817376536072537170313270)) = box27686_20_gram941_run0 := by decide +kernel

private theorem box27686_20_gram941_run : box27686_20_gram940_left.bind (run row27686Orientation.signs 25 0x84908173807387a184a140818173807387a1817321737653635287a184a16370327085735273817376536072537170313270) = box27686_20_gram941_run0 :=
  box27686_20_gram941_run0_eq

private def box27686_20_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram941_run0 0 0 1 7 (-30132632654784) false).map Grid.toRows)
private def box27686_20_gram941_left : Option (Grid 12) := box27686_20_gram941_leftRows.map Grid.ofRows
private theorem box27686_20_gram941_left_eq : splitChild? row27686Orientation.signs box27686_20_gram941_run0 0 0 1 7 (-30132632654784) false = box27686_20_gram941_left := by decide +kernel

private def box27686_20_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram941_run0 0 0 1 7 (-30132632654784) true).map Grid.toRows)
private def box27686_20_gram941_right : Option (Grid 12) := box27686_20_gram941_rightRows.map Grid.ofRows
private theorem box27686_20_gram941_right_eq : splitChild? row27686Orientation.signs box27686_20_gram941_run0 0 0 1 7 (-30132632654784) true = box27686_20_gram941_right := by decide +kernel

private def box27686_20_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram941_left.bind (run row27686Orientation.signs 32 0x86b996b896a5a653984384715371437195416370864043a764a5a68560849174a98397839183857381738073a6536453647260726352763287a185a175a184a142a14081a4715471a371637153714371a271703184909840))).map Grid.toRows)
private def box27686_20_gram942_run0 : Option (Grid 12) := box27686_20_gram942_run0Rows.map Grid.ofRows
private theorem box27686_20_gram942_run0_eq : (box27686_20_gram941_left.bind (run row27686Orientation.signs 32 0x86b996b896a5a653984384715371437195416370864043a764a5a68560849174a98397839183857381738073a6536453647260726352763287a185a175a184a142a14081a4715471a371637153714371a271703184909840)) = box27686_20_gram942_run0 := by decide +kernel

private def box27686_20_gram942_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram942_run0.bind (run row27686Orientation.signs 12 0x86b996b896a5a653984384715371437195416370864043a7))).map Grid.toRows)
private def box27686_20_gram942_run32 : Option (Grid 12) := box27686_20_gram942_run32Rows.map Grid.ofRows
private theorem box27686_20_gram942_run32_eq : (box27686_20_gram942_run0.bind (run row27686Orientation.signs 12 0x86b996b896a5a653984384715371437195416370864043a7)) = box27686_20_gram942_run32 := by decide +kernel

private theorem box27686_20_gram942_run : box27686_20_gram941_left.bind (run row27686Orientation.signs 44 0x86b996b896a5a653984384715371437195416370864043a764a5a68560849174a98397839183857381738073a6536453647260726352763287a185a175a184a142a14081a4715471a371637153714371a271703184909840) = box27686_20_gram942_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b896a5a653984384715371437195416370864043a764a5a68560849174a98397839183857381738073a6536453647260726352763287a185a175a184a142a14081a4715471a371637153714371a271703184909840 box27686_20_gram942_run0_eq (box27686_20_gram942_run32_eq)

def box27686_20_gram942 : Tree 12 := .close 44 0x86b996b896a5a653984384715371437195416370864043a764a5a68560849174a98397839183857381738073a6536453647260726352763287a185a175a184a142a14081a4715471a371637153714371a271703184909840
private theorem box27686_20_gram942_checked : box27686_20_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram941_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram942_run (by decide +kernel)

private def box27686_20_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram941_right.bind (run row27686Orientation.signs 32 0x98b6867396536352763287a195416370984096b863a860875286a6858265918385738273527381738073a6536352763287a185a184a1547163715371849032709840864064a5617581738073a653607287a175a184a1a4715471a37140717031))).map Grid.toRows)
private def box27686_20_gram943_run0 : Option (Grid 12) := box27686_20_gram943_run0Rows.map Grid.ofRows
private theorem box27686_20_gram943_run0_eq : (box27686_20_gram941_right.bind (run row27686Orientation.signs 32 0x98b6867396536352763287a195416370984096b863a860875286a6858265918385738273527381738073a6536352763287a185a184a1547163715371849032709840864064a5617581738073a653607287a175a184a1a4715471a37140717031)) = box27686_20_gram943_run0 := by decide +kernel

private def box27686_20_gram943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram943_run0.bind (run row27686Orientation.signs 16 0x98b6867396536352763287a195416370984096b863a860875286a68582659183))).map Grid.toRows)
private def box27686_20_gram943_run32 : Option (Grid 12) := box27686_20_gram943_run32Rows.map Grid.ofRows
private theorem box27686_20_gram943_run32_eq : (box27686_20_gram943_run0.bind (run row27686Orientation.signs 16 0x98b6867396536352763287a195416370984096b863a860875286a68582659183)) = box27686_20_gram943_run32 := by decide +kernel

private theorem box27686_20_gram943_run : box27686_20_gram941_right.bind (run row27686Orientation.signs 48 0x98b6867396536352763287a195416370984096b863a860875286a6858265918385738273527381738073a6536352763287a185a184a1547163715371849032709840864064a5617581738073a653607287a175a184a1a4715471a37140717031) = box27686_20_gram943_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b6867396536352763287a195416370984096b863a860875286a6858265918385738273527381738073a6536352763287a185a184a1547163715371849032709840864064a5617581738073a653607287a175a184a1a4715471a37140717031 box27686_20_gram943_run0_eq (box27686_20_gram943_run32_eq)

def box27686_20_gram943 : Tree 12 := .close 48 0x98b6867396536352763287a195416370984096b863a860875286a6858265918385738273527381738073a6536352763287a185a184a1547163715371849032709840864064a5617581738073a653607287a175a184a1a4715471a37140717031
private theorem box27686_20_gram943_checked : box27686_20_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram941_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram943_run (by decide +kernel)

def box27686_20_gram941 : Tree 12 := .split 25 0x84908173807387a184a140818173807387a1817321737653635287a184a16370327085735273817376536072537170313270 1 7 (-30132632654784) box27686_20_gram942 box27686_20_gram943
private theorem box27686_20_gram941_checked : box27686_20_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram940_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram941_run box27686_20_gram941_left_eq box27686_20_gram941_right_eq box27686_20_gram942_checked box27686_20_gram943_checked

private def box27686_20_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram940_right.bind (run row27686Orientation.signs 25 0x978376534081983184906370918381732173765387a184a1403163703270983043a784738173807376536072a37153717031))).map Grid.toRows)
private def box27686_20_gram944_run0 : Option (Grid 12) := box27686_20_gram944_run0Rows.map Grid.ofRows
private theorem box27686_20_gram944_run0_eq : (box27686_20_gram940_right.bind (run row27686Orientation.signs 25 0x978376534081983184906370918381732173765387a184a1403163703270983043a784738173807376536072a37153717031)) = box27686_20_gram944_run0 := by decide +kernel

private theorem box27686_20_gram944_run : box27686_20_gram940_right.bind (run row27686Orientation.signs 25 0x978376534081983184906370918381732173765387a184a1403163703270983043a784738173807376536072a37153717031) = box27686_20_gram944_run0 :=
  box27686_20_gram944_run0_eq

private def box27686_20_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram944_run0 0 0 1 7 (-30132632654784) false).map Grid.toRows)
private def box27686_20_gram944_left : Option (Grid 12) := box27686_20_gram944_leftRows.map Grid.ofRows
private theorem box27686_20_gram944_left_eq : splitChild? row27686Orientation.signs box27686_20_gram944_run0 0 0 1 7 (-30132632654784) false = box27686_20_gram944_left := by decide +kernel

private def box27686_20_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram944_run0 0 0 1 7 (-30132632654784) true).map Grid.toRows)
private def box27686_20_gram944_right : Option (Grid 12) := box27686_20_gram944_rightRows.map Grid.ofRows
private theorem box27686_20_gram944_right_eq : splitChild? row27686Orientation.signs box27686_20_gram944_run0 0 0 1 7 (-30132632654784) true = box27686_20_gram944_right := by decide +kernel

private def box27686_20_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram944_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a58673a6539843763287a184716371437195416370327096b843a7617560849174a9839183867381738073645364726072763287a175a184a142a1a4715471a371637153714371a27170316370))).map Grid.toRows)
private def box27686_20_gram945_run0 : Option (Grid 12) := box27686_20_gram945_run0Rows.map Grid.ofRows
private theorem box27686_20_gram945_run0_eq : (box27686_20_gram944_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a58673a6539843763287a184716371437195416370327096b843a7617560849174a9839183867381738073645364726072763287a175a184a142a1a4715471a371637153714371a27170316370)) = box27686_20_gram945_run0 := by decide +kernel

private def box27686_20_gram945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram945_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696a58673a6539843763287a18471))).map Grid.toRows)
private def box27686_20_gram945_run32 : Option (Grid 12) := box27686_20_gram945_run32Rows.map Grid.ofRows
private theorem box27686_20_gram945_run32_eq : (box27686_20_gram945_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696a58673a6539843763287a18471)) = box27686_20_gram945_run32 := by decide +kernel

private theorem box27686_20_gram945_run : box27686_20_gram944_left.bind (run row27686Orientation.signs 43 0x63b996b8b39898b696a58673a6539843763287a184716371437195416370327096b843a7617560849174a9839183867381738073645364726072763287a175a184a142a1a4715471a371637153714371a27170316370) = box27686_20_gram945_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b696a58673a6539843763287a184716371437195416370327096b843a7617560849174a9839183867381738073645364726072763287a175a184a142a1a4715471a371637153714371a27170316370 box27686_20_gram945_run0_eq (box27686_20_gram945_run32_eq)

def box27686_20_gram945 : Tree 12 := .close 43 0x63b996b8b39898b696a58673a6539843763287a184716371437195416370327096b843a7617560849174a9839183867381738073645364726072763287a175a184a142a1a4715471a371637153714371a27170316370
private theorem box27686_20_gram945_checked : box27686_20_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram944_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram945_run (by decide +kernel)

private def box27686_20_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram944_right.bind (run row27686Orientation.signs 32 0x4098908798b69675978386736352763284a19541637096b863a860875286a68591838573827352738173a653763287a185a185715471537163703270864064a581738073a6536453607287a175a184a1a4715471a37163715371437140717031))).map Grid.toRows)
private def box27686_20_gram946_run0 : Option (Grid 12) := box27686_20_gram946_run0Rows.map Grid.ofRows
private theorem box27686_20_gram946_run0_eq : (box27686_20_gram944_right.bind (run row27686Orientation.signs 32 0x4098908798b69675978386736352763284a19541637096b863a860875286a68591838573827352738173a653763287a185a185715471537163703270864064a581738073a6536453607287a175a184a1a4715471a37163715371437140717031)) = box27686_20_gram946_run0 := by decide +kernel

private def box27686_20_gram946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram946_run0.bind (run row27686Orientation.signs 16 0x4098908798b69675978386736352763284a19541637096b863a860875286a685))).map Grid.toRows)
private def box27686_20_gram946_run32 : Option (Grid 12) := box27686_20_gram946_run32Rows.map Grid.ofRows
private theorem box27686_20_gram946_run32_eq : (box27686_20_gram946_run0.bind (run row27686Orientation.signs 16 0x4098908798b69675978386736352763284a19541637096b863a860875286a685)) = box27686_20_gram946_run32 := by decide +kernel

private theorem box27686_20_gram946_run : box27686_20_gram944_right.bind (run row27686Orientation.signs 48 0x4098908798b69675978386736352763284a19541637096b863a860875286a68591838573827352738173a653763287a185a185715471537163703270864064a581738073a6536453607287a175a184a1a4715471a37163715371437140717031) = box27686_20_gram946_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x4098908798b69675978386736352763284a19541637096b863a860875286a68591838573827352738173a653763287a185a185715471537163703270864064a581738073a6536453607287a175a184a1a4715471a37163715371437140717031 box27686_20_gram946_run0_eq (box27686_20_gram946_run32_eq)

def box27686_20_gram946 : Tree 12 := .close 48 0x4098908798b69675978386736352763284a19541637096b863a860875286a68591838573827352738173a653763287a185a185715471537163703270864064a581738073a6536453607287a175a184a1a4715471a37163715371437140717031
private theorem box27686_20_gram946_checked : box27686_20_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram944_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram946_run (by decide +kernel)

def box27686_20_gram944 : Tree 12 := .split 25 0x978376534081983184906370918381732173765387a184a1403163703270983043a784738173807376536072a37153717031 1 7 (-30132632654784) box27686_20_gram945 box27686_20_gram946
private theorem box27686_20_gram944_checked : box27686_20_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram940_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram944_run box27686_20_gram944_left_eq box27686_20_gram944_right_eq box27686_20_gram945_checked box27686_20_gram946_checked

def box27686_20_gram940 : Tree 12 := .split 7 0x84a7637287a16175817375a1a471 3 7 (94807086472966) box27686_20_gram941 box27686_20_gram944
private theorem box27686_20_gram940_checked : box27686_20_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram936_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram940_run box27686_20_gram940_left_eq box27686_20_gram940_right_eq box27686_20_gram941_checked box27686_20_gram944_checked

def box27686_20_gram936 : Tree 12 := .split 9 0x21737653914363723270607275a143717031 1 10 (58767201607448) box27686_20_gram937 box27686_20_gram940
private theorem box27686_20_gram936_checked : box27686_20_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram934_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram936_run box27686_20_gram936_left_eq box27686_20_gram936_right_eq box27686_20_gram937_checked box27686_20_gram940_checked

def box27686_20_gram934 : Tree 12 := .split 7 0x978398309230807387a132707031 1 7 (-35859546445317) box27686_20_gram935 box27686_20_gram936
theorem box27686_20_gram934_checked : box27686_20_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram933_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram934_run box27686_20_gram934_left_eq box27686_20_gram934_right_eq box27686_20_gram935_checked box27686_20_gram936_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
