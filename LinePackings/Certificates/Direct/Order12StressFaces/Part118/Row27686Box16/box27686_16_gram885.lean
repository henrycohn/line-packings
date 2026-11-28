module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram875_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_16_gram885_run0 : Option (Grid 12) := box27686_16_gram885_run0Rows.map Grid.ofRows
private theorem box27686_16_gram885_run0_eq : (box27686_16_gram875_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_16_gram885_run0 := by decide +kernel

private theorem box27686_16_gram885_run : box27686_16_gram875_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_16_gram885_run0 :=
  box27686_16_gram885_run0_eq

private def box27686_16_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram885_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram885_left : Option (Grid 12) := box27686_16_gram885_leftRows.map Grid.ofRows
private theorem box27686_16_gram885_left_eq : splitChild? row27686Orientation.signs box27686_16_gram885_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram885_left := by decide +kernel

private def box27686_16_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram885_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram885_right : Option (Grid 12) := box27686_16_gram885_rightRows.map Grid.ofRows
private theorem box27686_16_gram885_right_eq : splitChild? row27686Orientation.signs box27686_16_gram885_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram885_right := by decide +kernel

private def box27686_16_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram885_left.bind (run row27686Orientation.signs 32 0xb490b48090b8b0988073b07287a1b781b281708140818471827187319031984082a7b297b197917481939783918381732173807387a1b7814081847197418731903192a0b198b197a9749174819397839183817387a1b781a08197318731a980b180b0989174b1938193b7839783874184909840917497839183b0838173807387a14081847187318193b398917497839843914387a184a14371a27184a084903270983084a743a7a27381732173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_16_gram886_run0 : Option (Grid 12) := box27686_16_gram886_run0Rows.map Grid.ofRows
private theorem box27686_16_gram886_run0_eq : (box27686_16_gram885_left.bind (run row27686Orientation.signs 32 0xb490b48090b8b0988073b07287a1b781b281708140818471827187319031984082a7b297b197917481939783918381732173807387a1b7814081847197418731903192a0b198b197a9749174819397839183817387a1b781a08197318731a980b180b0989174b1938193b7839783874184909840917497839183b0838173807387a14081847187318193b398917497839843914387a184a14371a27184a084903270983084a743a7a27381732173a073807387a1a471a3717031)) = box27686_16_gram886_run0 := by decide +kernel

private def box27686_16_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram886_run0.bind (run row27686Orientation.signs 32 0xb490b48090b8b0988073b07287a1b781b281708140818471827187319031984082a7b297b197917481939783918381732173807387a1b7814081847197418731903192a0b198b197a9749174819397839183817387a1b781a08197318731a980b180b0989174b1938193b7839783874184909840917497839183))).map Grid.toRows)
private def box27686_16_gram886_run32 : Option (Grid 12) := box27686_16_gram886_run32Rows.map Grid.ofRows
private theorem box27686_16_gram886_run32_eq : (box27686_16_gram886_run0.bind (run row27686Orientation.signs 32 0xb490b48090b8b0988073b07287a1b781b281708140818471827187319031984082a7b297b197917481939783918381732173807387a1b7814081847197418731903192a0b198b197a9749174819397839183817387a1b781a08197318731a980b180b0989174b1938193b7839783874184909840917497839183)) = box27686_16_gram886_run32 := by decide +kernel

private def box27686_16_gram886_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram886_run32.bind (run row27686Orientation.signs 29 0xb490b48090b8b0988073b07287a1b781b281708140818471827187319031984082a7b297b197917481939783918381732173807387a1b7814081))).map Grid.toRows)
private def box27686_16_gram886_run64 : Option (Grid 12) := box27686_16_gram886_run64Rows.map Grid.ofRows
private theorem box27686_16_gram886_run64_eq : (box27686_16_gram886_run32.bind (run row27686Orientation.signs 29 0xb490b48090b8b0988073b07287a1b781b281708140818471827187319031984082a7b297b197917481939783918381732173807387a1b7814081)) = box27686_16_gram886_run64 := by decide +kernel

private theorem box27686_16_gram886_run : box27686_16_gram885_left.bind (run row27686Orientation.signs 93 0xb490b48090b8b0988073b07287a1b781b281708140818471827187319031984082a7b297b197917481939783918381732173807387a1b7814081847197418731903192a0b198b197a9749174819397839183817387a1b781a08197318731a980b180b0989174b1938193b7839783874184909840917497839183b0838173807387a14081847187318193b398917497839843914387a184a14371a27184a084903270983084a743a7a27381732173a073807387a1a471a3717031) = box27686_16_gram886_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0xb490b48090b8b0988073b07287a1b781b281708140818471827187319031984082a7b297b197917481939783918381732173807387a1b7814081847197418731903192a0b198b197a9749174819397839183817387a1b781a08197318731a980b180b0989174b1938193b7839783874184909840917497839183b0838173807387a14081847187318193b398917497839843914387a184a14371a27184a084903270983084a743a7a27381732173a073807387a1a471a3717031 box27686_16_gram886_run0_eq (run_from_eq row27686Orientation.signs 32 29 0xb490b48090b8b0988073b07287a1b781b281708140818471827187319031984082a7b297b197917481939783918381732173807387a1b7814081847197418731903192a0b198b197a9749174819397839183817387a1b781a08197318731a980b180b0989174b1938193b7839783874184909840917497839183 box27686_16_gram886_run32_eq (box27686_16_gram886_run64_eq))

def box27686_16_gram886 : Tree 12 := .close 93 0xb490b48090b8b0988073b07287a1b781b281708140818471827187319031984082a7b297b197917481939783918381732173807387a1b7814081847197418731903192a0b198b197a9749174819397839183817387a1b781a08197318731a980b180b0989174b1938193b7839783874184909840917497839183b0838173807387a14081847187318193b398917497839843914387a184a14371a27184a084903270983084a743a7a27381732173a073807387a1a471a3717031
private theorem box27686_16_gram886_checked : box27686_16_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram885_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram886_run (by decide +kernel)

private def box27686_16_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram885_right.bind (run row27686Orientation.signs 6 0x632032709143607243717031))).map Grid.toRows)
private def box27686_16_gram887_run0 : Option (Grid 12) := box27686_16_gram887_run0Rows.map Grid.ofRows
private theorem box27686_16_gram887_run0_eq : (box27686_16_gram885_right.bind (run row27686Orientation.signs 6 0x632032709143607243717031)) = box27686_16_gram887_run0 := by decide +kernel

private theorem box27686_16_gram887_run : box27686_16_gram885_right.bind (run row27686Orientation.signs 6 0x632032709143607243717031) = box27686_16_gram887_run0 :=
  box27686_16_gram887_run0_eq

private def box27686_16_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram887_run0 0 0 1 10 (79948863757263) false).map Grid.toRows)
private def box27686_16_gram887_left : Option (Grid 12) := box27686_16_gram887_leftRows.map Grid.ofRows
private theorem box27686_16_gram887_left_eq : splitChild? row27686Orientation.signs box27686_16_gram887_run0 0 0 1 10 (79948863757263) false = box27686_16_gram887_left := by decide +kernel

private def box27686_16_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram887_run0 0 0 1 10 (79948863757263) true).map Grid.toRows)
private def box27686_16_gram887_right : Option (Grid 12) := box27686_16_gram887_rightRows.map Grid.ofRows
private theorem box27686_16_gram887_right_eq : splitChild? row27686Orientation.signs box27686_16_gram887_run0 0 0 1 10 (79948863757263) true = box27686_16_gram887_right := by decide +kernel

private def box27686_16_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram887_left.bind (run row27686Orientation.signs 7 0x547198308073765387a175a1a471))).map Grid.toRows)
private def box27686_16_gram888_run0 : Option (Grid 12) := box27686_16_gram888_run0Rows.map Grid.ofRows
private theorem box27686_16_gram888_run0_eq : (box27686_16_gram887_left.bind (run row27686Orientation.signs 7 0x547198308073765387a175a1a471)) = box27686_16_gram888_run0 := by decide +kernel

private theorem box27686_16_gram888_run : box27686_16_gram887_left.bind (run row27686Orientation.signs 7 0x547198308073765387a175a1a471) = box27686_16_gram888_run0 :=
  box27686_16_gram888_run0_eq

private def box27686_16_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram888_run0 0 0 3 7 (105459651558444) false).map Grid.toRows)
private def box27686_16_gram888_left : Option (Grid 12) := box27686_16_gram888_leftRows.map Grid.ofRows
private theorem box27686_16_gram888_left_eq : splitChild? row27686Orientation.signs box27686_16_gram888_run0 0 0 3 7 (105459651558444) false = box27686_16_gram888_left := by decide +kernel

private def box27686_16_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram888_run0 0 0 3 7 (105459651558444) true).map Grid.toRows)
private def box27686_16_gram888_right : Option (Grid 12) := box27686_16_gram888_rightRows.map Grid.ofRows
private theorem box27686_16_gram888_right_eq : splitChild? row27686Orientation.signs box27686_16_gram888_run0 0 0 3 7 (105459651558444) true = box27686_16_gram888_right := by decide +kernel

private def box27686_16_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram888_left.bind (run row27686Orientation.signs 26 0x8490637081737653637097835273217376534051503184a084906370327098306320a0738073507376536072a371537170313270))).map Grid.toRows)
private def box27686_16_gram889_run0 : Option (Grid 12) := box27686_16_gram889_run0Rows.map Grid.ofRows
private theorem box27686_16_gram889_run0_eq : (box27686_16_gram888_left.bind (run row27686Orientation.signs 26 0x8490637081737653637097835273217376534051503184a084906370327098306320a0738073507376536072a371537170313270)) = box27686_16_gram889_run0 := by decide +kernel

private theorem box27686_16_gram889_run : box27686_16_gram888_left.bind (run row27686Orientation.signs 26 0x8490637081737653637097835273217376534051503184a084906370327098306320a0738073507376536072a371537170313270) = box27686_16_gram889_run0 :=
  box27686_16_gram889_run0_eq

private def box27686_16_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram889_run0 0 0 1 7 (-28002817334010) false).map Grid.toRows)
private def box27686_16_gram889_left : Option (Grid 12) := box27686_16_gram889_leftRows.map Grid.ofRows
private theorem box27686_16_gram889_left_eq : splitChild? row27686Orientation.signs box27686_16_gram889_run0 0 0 1 7 (-28002817334010) false = box27686_16_gram889_left := by decide +kernel

private def box27686_16_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram889_run0 0 0 1 7 (-28002817334010) true).map Grid.toRows)
private def box27686_16_gram889_right : Option (Grid 12) := box27686_16_gram889_rightRows.map Grid.ofRows
private theorem box27686_16_gram889_right_eq : splitChild? row27686Orientation.signs box27686_16_gram889_run0 0 0 1 7 (-28002817334010) true = box27686_16_gram889_right := by decide +kernel

private def box27686_16_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram889_left.bind (run row27686Orientation.signs 32 0x86b996b896758675978397539843763287a184a1857163715371437195418541637032708640762043a7617560849174918381738073645364726072635287a175a184a142a1a4715471637153714371a2717031))).map Grid.toRows)
private def box27686_16_gram890_run0 : Option (Grid 12) := box27686_16_gram890_run0Rows.map Grid.ofRows
private theorem box27686_16_gram890_run0_eq : (box27686_16_gram889_left.bind (run row27686Orientation.signs 32 0x86b996b896758675978397539843763287a184a1857163715371437195418541637032708640762043a7617560849174918381738073645364726072635287a175a184a142a1a4715471637153714371a2717031)) = box27686_16_gram890_run0 := by decide +kernel

private def box27686_16_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram890_run0.bind (run row27686Orientation.signs 10 0x86b996b896758675978397539843763287a184a1))).map Grid.toRows)
private def box27686_16_gram890_run32 : Option (Grid 12) := box27686_16_gram890_run32Rows.map Grid.ofRows
private theorem box27686_16_gram890_run32_eq : (box27686_16_gram890_run0.bind (run row27686Orientation.signs 10 0x86b996b896758675978397539843763287a184a1)) = box27686_16_gram890_run32 := by decide +kernel

private theorem box27686_16_gram890_run : box27686_16_gram889_left.bind (run row27686Orientation.signs 42 0x86b996b896758675978397539843763287a184a1857163715371437195418541637032708640762043a7617560849174918381738073645364726072635287a175a184a142a1a4715471637153714371a2717031) = box27686_16_gram890_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b896758675978397539843763287a184a1857163715371437195418541637032708640762043a7617560849174918381738073645364726072635287a175a184a142a1a4715471637153714371a2717031 box27686_16_gram890_run0_eq (box27686_16_gram890_run32_eq)

def box27686_16_gram890 : Tree 12 := .close 42 0x86b996b896758675978397539843763287a184a1857163715371437195418541637032708640762043a7617560849174918381738073645364726072635287a175a184a142a1a4715471637153714371a2717031
private theorem box27686_16_gram890_checked : box27686_16_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram889_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram890_run (by decide +kernel)

private def box27686_16_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram889_right.bind (run row27686Orientation.signs 32 0x98b69675978386719541762196b861752173762121a032708640983064a561a581732173a0738073a653765364536072635287a175a184a1a4715471a371637153714371a27140717031))).map Grid.toRows)
private def box27686_16_gram891_run0 : Option (Grid 12) := box27686_16_gram891_run0Rows.map Grid.ofRows
private theorem box27686_16_gram891_run0_eq : (box27686_16_gram889_right.bind (run row27686Orientation.signs 32 0x98b69675978386719541762196b861752173762121a032708640983064a561a581732173a0738073a653765364536072635287a175a184a1a4715471a371637153714371a27140717031)) = box27686_16_gram891_run0 := by decide +kernel

private def box27686_16_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram891_run0.bind (run row27686Orientation.signs 5 0x98b69675978386719541))).map Grid.toRows)
private def box27686_16_gram891_run32 : Option (Grid 12) := box27686_16_gram891_run32Rows.map Grid.ofRows
private theorem box27686_16_gram891_run32_eq : (box27686_16_gram891_run0.bind (run row27686Orientation.signs 5 0x98b69675978386719541)) = box27686_16_gram891_run32 := by decide +kernel

private theorem box27686_16_gram891_run : box27686_16_gram889_right.bind (run row27686Orientation.signs 37 0x98b69675978386719541762196b861752173762121a032708640983064a561a581732173a0738073a653765364536072635287a175a184a1a4715471a371637153714371a27140717031) = box27686_16_gram891_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b69675978386719541762196b861752173762121a032708640983064a561a581732173a0738073a653765364536072635287a175a184a1a4715471a371637153714371a27140717031 box27686_16_gram891_run0_eq (box27686_16_gram891_run32_eq)

def box27686_16_gram891 : Tree 12 := .close 37 0x98b69675978386719541762196b861752173762121a032708640983064a561a581732173a0738073a653765364536072635287a175a184a1a4715471a371637153714371a27140717031
private theorem box27686_16_gram891_checked : box27686_16_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram889_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram891_run (by decide +kernel)

def box27686_16_gram889 : Tree 12 := .split 26 0x8490637081737653637097835273217376534051503184a084906370327098306320a0738073507376536072a371537170313270 1 7 (-28002817334010) box27686_16_gram890 box27686_16_gram891
private theorem box27686_16_gram889_checked : box27686_16_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram888_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram889_run box27686_16_gram889_left_eq box27686_16_gram889_right_eq box27686_16_gram890_checked box27686_16_gram891_checked

private def box27686_16_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram888_right.bind (run row27686Orientation.signs 32 0x637096b87692967292a0864096b8a081a971a2719831903184908640978391838173217380736453647287a184a140519831503132709830a983847342738173a0738073507391436072a3716371537143717031))).map Grid.toRows)
private def box27686_16_gram892_run0 : Option (Grid 12) := box27686_16_gram892_run0Rows.map Grid.ofRows
private theorem box27686_16_gram892_run0_eq : (box27686_16_gram888_right.bind (run row27686Orientation.signs 32 0x637096b87692967292a0864096b8a081a971a2719831903184908640978391838173217380736453647287a184a140519831503132709830a983847342738173a0738073507391436072a3716371537143717031)) = box27686_16_gram892_run0 := by decide +kernel

private def box27686_16_gram892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram892_run0.bind (run row27686Orientation.signs 10 0x637096b87692967292a0864096b8a081a971a271))).map Grid.toRows)
private def box27686_16_gram892_run32 : Option (Grid 12) := box27686_16_gram892_run32Rows.map Grid.ofRows
private theorem box27686_16_gram892_run32_eq : (box27686_16_gram892_run0.bind (run row27686Orientation.signs 10 0x637096b87692967292a0864096b8a081a971a271)) = box27686_16_gram892_run32 := by decide +kernel

private theorem box27686_16_gram892_run : box27686_16_gram888_right.bind (run row27686Orientation.signs 42 0x637096b87692967292a0864096b8a081a971a2719831903184908640978391838173217380736453647287a184a140519831503132709830a983847342738173a0738073507391436072a3716371537143717031) = box27686_16_gram892_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x637096b87692967292a0864096b8a081a971a2719831903184908640978391838173217380736453647287a184a140519831503132709830a983847342738173a0738073507391436072a3716371537143717031 box27686_16_gram892_run0_eq (box27686_16_gram892_run32_eq)

private def box27686_16_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram892_run32 0 0 1 7 (-28002817334010) false).map Grid.toRows)
private def box27686_16_gram892_left : Option (Grid 12) := box27686_16_gram892_leftRows.map Grid.ofRows
private theorem box27686_16_gram892_left_eq : splitChild? row27686Orientation.signs box27686_16_gram892_run32 0 0 1 7 (-28002817334010) false = box27686_16_gram892_left := by decide +kernel

private def box27686_16_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram892_run32 0 0 1 7 (-28002817334010) true).map Grid.toRows)
private def box27686_16_gram892_right : Option (Grid 12) := box27686_16_gram892_rightRows.map Grid.ofRows
private theorem box27686_16_gram892_right_eq : splitChild? row27686Orientation.signs box27686_16_gram892_run32 0 0 1 7 (-28002817334010) true = box27686_16_gram892_right := by decide +kernel

private def box27686_16_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram892_left.bind (run row27686Orientation.signs 32 0x98b69675978386739843763287a1847163714371954163703270762043a7617560849174978391838173807364536472607287a175a184a142a1a47154716371537143717031))).map Grid.toRows)
private def box27686_16_gram893_run0 : Option (Grid 12) := box27686_16_gram893_run0Rows.map Grid.ofRows
private theorem box27686_16_gram893_run0_eq : (box27686_16_gram892_left.bind (run row27686Orientation.signs 32 0x98b69675978386739843763287a1847163714371954163703270762043a7617560849174978391838173807364536472607287a175a184a142a1a47154716371537143717031)) = box27686_16_gram893_run0 := by decide +kernel

private def box27686_16_gram893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram893_run0.bind (run row27686Orientation.signs 3 0x98b696759783))).map Grid.toRows)
private def box27686_16_gram893_run32 : Option (Grid 12) := box27686_16_gram893_run32Rows.map Grid.ofRows
private theorem box27686_16_gram893_run32_eq : (box27686_16_gram893_run0.bind (run row27686Orientation.signs 3 0x98b696759783)) = box27686_16_gram893_run32 := by decide +kernel

private theorem box27686_16_gram893_run : box27686_16_gram892_left.bind (run row27686Orientation.signs 35 0x98b69675978386739843763287a1847163714371954163703270762043a7617560849174978391838173807364536472607287a175a184a142a1a47154716371537143717031) = box27686_16_gram893_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b69675978386739843763287a1847163714371954163703270762043a7617560849174978391838173807364536472607287a175a184a142a1a47154716371537143717031 box27686_16_gram893_run0_eq (box27686_16_gram893_run32_eq)

def box27686_16_gram893 : Tree 12 := .close 35 0x98b69675978386739843763287a1847163714371954163703270762043a7617560849174978391838173807364536472607287a175a184a142a1a47154716371537143717031
private theorem box27686_16_gram893_checked : box27686_16_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram892_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram893_run (by decide +kernel)

private def box27686_16_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram892_right.bind (run row27686Orientation.signs 32 0x64909680648086b996b86084645396726072547163715371405198319731503192a06370864064a5a6856175a98385738173a0738073a6536453914376929672a072607287a175a184a1a9718571a4715471a371637153714371a271407197317031))).map Grid.toRows)
private def box27686_16_gram894_run0 : Option (Grid 12) := box27686_16_gram894_run0Rows.map Grid.ofRows
private theorem box27686_16_gram894_run0_eq : (box27686_16_gram892_right.bind (run row27686Orientation.signs 32 0x64909680648086b996b86084645396726072547163715371405198319731503192a06370864064a5a6856175a98385738173a0738073a6536453914376929672a072607287a175a184a1a9718571a4715471a371637153714371a271407197317031)) = box27686_16_gram894_run0 := by decide +kernel

private def box27686_16_gram894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram894_run0.bind (run row27686Orientation.signs 17 0x64909680648086b996b86084645396726072547163715371405198319731503192a0))).map Grid.toRows)
private def box27686_16_gram894_run32 : Option (Grid 12) := box27686_16_gram894_run32Rows.map Grid.ofRows
private theorem box27686_16_gram894_run32_eq : (box27686_16_gram894_run0.bind (run row27686Orientation.signs 17 0x64909680648086b996b86084645396726072547163715371405198319731503192a0)) = box27686_16_gram894_run32 := by decide +kernel

private theorem box27686_16_gram894_run : box27686_16_gram892_right.bind (run row27686Orientation.signs 49 0x64909680648086b996b86084645396726072547163715371405198319731503192a06370864064a5a6856175a98385738173a0738073a6536453914376929672a072607287a175a184a1a9718571a4715471a371637153714371a271407197317031) = box27686_16_gram894_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x64909680648086b996b86084645396726072547163715371405198319731503192a06370864064a5a6856175a98385738173a0738073a6536453914376929672a072607287a175a184a1a9718571a4715471a371637153714371a271407197317031 box27686_16_gram894_run0_eq (box27686_16_gram894_run32_eq)

def box27686_16_gram894 : Tree 12 := .close 49 0x64909680648086b996b86084645396726072547163715371405198319731503192a06370864064a5a6856175a98385738173a0738073a6536453914376929672a072607287a175a184a1a9718571a4715471a371637153714371a271407197317031
private theorem box27686_16_gram894_checked : box27686_16_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram892_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram894_run (by decide +kernel)

def box27686_16_gram892 : Tree 12 := .split 42 0x637096b87692967292a0864096b8a081a971a2719831903184908640978391838173217380736453647287a184a140519831503132709830a983847342738173a0738073507391436072a3716371537143717031 1 7 (-28002817334010) box27686_16_gram893 box27686_16_gram894
private theorem box27686_16_gram892_checked : box27686_16_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram888_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram892_run box27686_16_gram892_left_eq box27686_16_gram892_right_eq box27686_16_gram893_checked box27686_16_gram894_checked

def box27686_16_gram888 : Tree 12 := .split 7 0x547198308073765387a175a1a471 3 7 (105459651558444) box27686_16_gram889 box27686_16_gram892
private theorem box27686_16_gram888_checked : box27686_16_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram887_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram888_run box27686_16_gram888_left_eq box27686_16_gram888_right_eq box27686_16_gram889_checked box27686_16_gram892_checked

private def box27686_16_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram887_right.bind (run row27686Orientation.signs 6 0x983080737653547175a1a471))).map Grid.toRows)
private def box27686_16_gram895_run0 : Option (Grid 12) := box27686_16_gram895_run0Rows.map Grid.ofRows
private theorem box27686_16_gram895_run0_eq : (box27686_16_gram887_right.bind (run row27686Orientation.signs 6 0x983080737653547175a1a471)) = box27686_16_gram895_run0 := by decide +kernel

private theorem box27686_16_gram895_run : box27686_16_gram887_right.bind (run row27686Orientation.signs 6 0x983080737653547175a1a471) = box27686_16_gram895_run0 :=
  box27686_16_gram895_run0_eq

private def box27686_16_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram895_run0 0 0 3 7 (105459651558444) false).map Grid.toRows)
private def box27686_16_gram895_left : Option (Grid 12) := box27686_16_gram895_leftRows.map Grid.ofRows
private theorem box27686_16_gram895_left_eq : splitChild? row27686Orientation.signs box27686_16_gram895_run0 0 0 3 7 (105459651558444) false = box27686_16_gram895_left := by decide +kernel

private def box27686_16_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram895_run0 0 0 3 7 (105459651558444) true).map Grid.toRows)
private def box27686_16_gram895_right : Option (Grid 12) := box27686_16_gram895_rightRows.map Grid.ofRows
private theorem box27686_16_gram895_right_eq : splitChild? row27686Orientation.signs box27686_16_gram895_run0 0 0 3 7 (105459651558444) true = box27686_16_gram895_right := by decide +kernel

private def box27686_16_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram895_left.bind (run row27686Orientation.signs 19 0x817384a08490439087a14051503184a032706320a2732173a07380735073a371537170313270))).map Grid.toRows)
private def box27686_16_gram896_run0 : Option (Grid 12) := box27686_16_gram896_run0Rows.map Grid.ofRows
private theorem box27686_16_gram896_run0_eq : (box27686_16_gram895_left.bind (run row27686Orientation.signs 19 0x817384a08490439087a14051503184a032706320a2732173a07380735073a371537170313270)) = box27686_16_gram896_run0 := by decide +kernel

private theorem box27686_16_gram896_run : box27686_16_gram895_left.bind (run row27686Orientation.signs 19 0x817384a08490439087a14051503184a032706320a2732173a07380735073a371537170313270) = box27686_16_gram896_run0 :=
  box27686_16_gram896_run0_eq

private def box27686_16_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram896_run0 0 0 1 7 (-28002817334010) false).map Grid.toRows)
private def box27686_16_gram896_left : Option (Grid 12) := box27686_16_gram896_leftRows.map Grid.ofRows
private theorem box27686_16_gram896_left_eq : splitChild? row27686Orientation.signs box27686_16_gram896_run0 0 0 1 7 (-28002817334010) false = box27686_16_gram896_left := by decide +kernel

private def box27686_16_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram896_run0 0 0 1 7 (-28002817334010) true).map Grid.toRows)
private def box27686_16_gram896_right : Option (Grid 12) := box27686_16_gram896_rightRows.map Grid.ofRows
private theorem box27686_16_gram896_right_eq : splitChild? row27686Orientation.signs box27686_16_gram896_run0 0 0 1 7 (-28002817334010) true = box27686_16_gram896_right := by decide +kernel

private def box27686_16_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram896_left.bind (run row27686Orientation.signs 32 0x764176216490648086b996b861a56084849321738073a653645398439043967264726072635287a154715371437140519731503184a092a042a063703270a940864043a79174a983978352738173a0738073765364536472a072607287a175a184a142a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_16_gram897_run0 : Option (Grid 12) := box27686_16_gram897_run0Rows.map Grid.ofRows
private theorem box27686_16_gram897_run0_eq : (box27686_16_gram896_left.bind (run row27686Orientation.signs 32 0x764176216490648086b996b861a56084849321738073a653645398439043967264726072635287a154715371437140519731503184a092a042a063703270a940864043a79174a983978352738173a0738073765364536472a072607287a175a184a142a1a4715471a371637153714371a2717031)) = box27686_16_gram897_run0 := by decide +kernel

private def box27686_16_gram897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram897_run0.bind (run row27686Orientation.signs 26 0x764176216490648086b996b861a56084849321738073a653645398439043967264726072635287a1547153714371405197315031))).map Grid.toRows)
private def box27686_16_gram897_run32 : Option (Grid 12) := box27686_16_gram897_run32Rows.map Grid.ofRows
private theorem box27686_16_gram897_run32_eq : (box27686_16_gram897_run0.bind (run row27686Orientation.signs 26 0x764176216490648086b996b861a56084849321738073a653645398439043967264726072635287a1547153714371405197315031)) = box27686_16_gram897_run32 := by decide +kernel

private theorem box27686_16_gram897_run : box27686_16_gram896_left.bind (run row27686Orientation.signs 58 0x764176216490648086b996b861a56084849321738073a653645398439043967264726072635287a154715371437140519731503184a092a042a063703270a940864043a79174a983978352738173a0738073765364536472a072607287a175a184a142a1a4715471a371637153714371a2717031) = box27686_16_gram897_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x764176216490648086b996b861a56084849321738073a653645398439043967264726072635287a154715371437140519731503184a092a042a063703270a940864043a79174a983978352738173a0738073765364536472a072607287a175a184a142a1a4715471a371637153714371a2717031 box27686_16_gram897_run0_eq (box27686_16_gram897_run32_eq)

def box27686_16_gram897 : Tree 12 := .close 58 0x764176216490648086b996b861a56084849321738073a653645398439043967264726072635287a154715371437140519731503184a092a042a063703270a940864043a79174a983978352738173a0738073765364536472a072607287a175a184a142a1a4715471a371637153714371a2717031
private theorem box27686_16_gram897_checked : box27686_16_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram896_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram897_run (by decide +kernel)

private def box27686_16_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram896_right.bind (run row27686Orientation.signs 32 0x96b898b6967586759783857387a195417621983096b886a561a58573817321738073a6539143635287a154715371327098305273817387a175a1a371537143717031))).map Grid.toRows)
private def box27686_16_gram898_run0 : Option (Grid 12) := box27686_16_gram898_run0Rows.map Grid.ofRows
private theorem box27686_16_gram898_run0_eq : (box27686_16_gram896_right.bind (run row27686Orientation.signs 32 0x96b898b6967586759783857387a195417621983096b886a561a58573817321738073a6539143635287a154715371327098305273817387a175a1a371537143717031)) = box27686_16_gram898_run0 := by decide +kernel

private def box27686_16_gram898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram898_run0.bind (run row27686Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box27686_16_gram898_run32 : Option (Grid 12) := box27686_16_gram898_run32Rows.map Grid.ofRows
private theorem box27686_16_gram898_run32_eq : (box27686_16_gram898_run0.bind (run row27686Orientation.signs 1 0x96b8)) = box27686_16_gram898_run32 := by decide +kernel

private theorem box27686_16_gram898_run : box27686_16_gram896_right.bind (run row27686Orientation.signs 33 0x96b898b6967586759783857387a195417621983096b886a561a58573817321738073a6539143635287a154715371327098305273817387a175a1a371537143717031) = box27686_16_gram898_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x96b898b6967586759783857387a195417621983096b886a561a58573817321738073a6539143635287a154715371327098305273817387a175a1a371537143717031 box27686_16_gram898_run0_eq (box27686_16_gram898_run32_eq)

def box27686_16_gram898 : Tree 12 := .close 33 0x96b898b6967586759783857387a195417621983096b886a561a58573817321738073a6539143635287a154715371327098305273817387a175a1a371537143717031
private theorem box27686_16_gram898_checked : box27686_16_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram896_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram898_run (by decide +kernel)

def box27686_16_gram896 : Tree 12 := .split 19 0x817384a08490439087a14051503184a032706320a2732173a07380735073a371537170313270 1 7 (-28002817334010) box27686_16_gram897 box27686_16_gram898
private theorem box27686_16_gram896_checked : box27686_16_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram895_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram896_run box27686_16_gram896_left_eq box27686_16_gram896_right_eq box27686_16_gram897_checked box27686_16_gram898_checked

private def box27686_16_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram895_right.bind (run row27686Orientation.signs 23 0x817376539143647287a163204273817321734051503184a08490327043a7a983a0735073a0726072a37153717031))).map Grid.toRows)
private def box27686_16_gram899_run0 : Option (Grid 12) := box27686_16_gram899_run0Rows.map Grid.ofRows
private theorem box27686_16_gram899_run0_eq : (box27686_16_gram895_right.bind (run row27686Orientation.signs 23 0x817376539143647287a163204273817321734051503184a08490327043a7a983a0735073a0726072a37153717031)) = box27686_16_gram899_run0 := by decide +kernel

private theorem box27686_16_gram899_run : box27686_16_gram895_right.bind (run row27686Orientation.signs 23 0x817376539143647287a163204273817321734051503184a08490327043a7a983a0735073a0726072a37153717031) = box27686_16_gram899_run0 :=
  box27686_16_gram899_run0_eq

private def box27686_16_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram899_run0 0 0 1 7 (-28002817334010) false).map Grid.toRows)
private def box27686_16_gram899_left : Option (Grid 12) := box27686_16_gram899_leftRows.map Grid.ofRows
private theorem box27686_16_gram899_left_eq : splitChild? row27686Orientation.signs box27686_16_gram899_run0 0 0 1 7 (-28002817334010) false = box27686_16_gram899_left := by decide +kernel

private def box27686_16_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram899_run0 0 0 1 7 (-28002817334010) true).map Grid.toRows)
private def box27686_16_gram899_right : Option (Grid 12) := box27686_16_gram899_rightRows.map Grid.ofRows
private theorem box27686_16_gram899_right_eq : splitChild? row27686Orientation.signs box27686_16_gram899_run0 0 0 1 7 (-28002817334010) true = box27686_16_gram899_right := by decide +kernel

private def box27686_16_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram899_left.bind (run row27686Orientation.signs 32 0x649096806480864086b996b86084849380736453984390439672635287a15471537143714051973184a092a08640634043a7a983918352738173a073807364536472a072607287a175a184a142a1a971a4715471a371637153714371a271973170316370))).map Grid.toRows)
private def box27686_16_gram900_run0 : Option (Grid 12) := box27686_16_gram900_run0Rows.map Grid.ofRows
private theorem box27686_16_gram900_run0_eq : (box27686_16_gram899_left.bind (run row27686Orientation.signs 32 0x649096806480864086b996b86084849380736453984390439672635287a15471537143714051973184a092a08640634043a7a983918352738173a073807364536472a072607287a175a184a142a1a971a4715471a371637153714371a271973170316370)) = box27686_16_gram900_run0 := by decide +kernel

private def box27686_16_gram900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram900_run0.bind (run row27686Orientation.signs 18 0x649096806480864086b996b86084849380736453984390439672635287a1547153714371))).map Grid.toRows)
private def box27686_16_gram900_run32 : Option (Grid 12) := box27686_16_gram900_run32Rows.map Grid.ofRows
private theorem box27686_16_gram900_run32_eq : (box27686_16_gram900_run0.bind (run row27686Orientation.signs 18 0x649096806480864086b996b86084849380736453984390439672635287a1547153714371)) = box27686_16_gram900_run32 := by decide +kernel

private theorem box27686_16_gram900_run : box27686_16_gram899_left.bind (run row27686Orientation.signs 50 0x649096806480864086b996b86084849380736453984390439672635287a15471537143714051973184a092a08640634043a7a983918352738173a073807364536472a072607287a175a184a142a1a971a4715471a371637153714371a271973170316370) = box27686_16_gram900_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x649096806480864086b996b86084849380736453984390439672635287a15471537143714051973184a092a08640634043a7a983918352738173a073807364536472a072607287a175a184a142a1a971a4715471a371637153714371a271973170316370 box27686_16_gram900_run0_eq (box27686_16_gram900_run32_eq)

def box27686_16_gram900 : Tree 12 := .close 50 0x649096806480864086b996b86084849380736453984390439672635287a15471537143714051973184a092a08640634043a7a983918352738173a073807364536472a072607287a175a184a142a1a971a4715471a371637153714371a271973170316370
private theorem box27686_16_gram900_checked : box27686_16_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram899_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram900_run (by decide +kernel)

private def box27686_16_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram899_right.bind (run row27686Orientation.signs 32 0x2186867561758265762186b996b821a761a5857382732173a6539672635287a15371a27192a021a032708640983032a721a76175a983978352738173a073807364539043a072607287a175a184a1a971a4715471a371637153714371a271973170316370))).map Grid.toRows)
private def box27686_16_gram901_run0 : Option (Grid 12) := box27686_16_gram901_run0Rows.map Grid.ofRows
private theorem box27686_16_gram901_run0_eq : (box27686_16_gram899_right.bind (run row27686Orientation.signs 32 0x2186867561758265762186b996b821a761a5857382732173a6539672635287a15371a27192a021a032708640983032a721a76175a983978352738173a073807364539043a072607287a175a184a1a971a4715471a371637153714371a271973170316370)) = box27686_16_gram901_run0 := by decide +kernel

private def box27686_16_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram901_run0.bind (run row27686Orientation.signs 18 0x2186867561758265762186b996b821a761a5857382732173a6539672635287a15371a271))).map Grid.toRows)
private def box27686_16_gram901_run32 : Option (Grid 12) := box27686_16_gram901_run32Rows.map Grid.ofRows
private theorem box27686_16_gram901_run32_eq : (box27686_16_gram901_run0.bind (run row27686Orientation.signs 18 0x2186867561758265762186b996b821a761a5857382732173a6539672635287a15371a271)) = box27686_16_gram901_run32 := by decide +kernel

private theorem box27686_16_gram901_run : box27686_16_gram899_right.bind (run row27686Orientation.signs 50 0x2186867561758265762186b996b821a761a5857382732173a6539672635287a15371a27192a021a032708640983032a721a76175a983978352738173a073807364539043a072607287a175a184a1a971a4715471a371637153714371a271973170316370) = box27686_16_gram901_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x2186867561758265762186b996b821a761a5857382732173a6539672635287a15371a27192a021a032708640983032a721a76175a983978352738173a073807364539043a072607287a175a184a1a971a4715471a371637153714371a271973170316370 box27686_16_gram901_run0_eq (box27686_16_gram901_run32_eq)

def box27686_16_gram901 : Tree 12 := .close 50 0x2186867561758265762186b996b821a761a5857382732173a6539672635287a15371a27192a021a032708640983032a721a76175a983978352738173a073807364539043a072607287a175a184a1a971a4715471a371637153714371a271973170316370
private theorem box27686_16_gram901_checked : box27686_16_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram899_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram901_run (by decide +kernel)

def box27686_16_gram899 : Tree 12 := .split 23 0x817376539143647287a163204273817321734051503184a08490327043a7a983a0735073a0726072a37153717031 1 7 (-28002817334010) box27686_16_gram900 box27686_16_gram901
private theorem box27686_16_gram899_checked : box27686_16_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram895_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram899_run box27686_16_gram899_left_eq box27686_16_gram899_right_eq box27686_16_gram900_checked box27686_16_gram901_checked

def box27686_16_gram895 : Tree 12 := .split 6 0x983080737653547175a1a471 3 7 (105459651558444) box27686_16_gram896 box27686_16_gram899
private theorem box27686_16_gram895_checked : box27686_16_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram887_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram895_run box27686_16_gram895_left_eq box27686_16_gram895_right_eq box27686_16_gram896_checked box27686_16_gram899_checked

def box27686_16_gram887 : Tree 12 := .split 6 0x632032709143607243717031 1 10 (79948863757263) box27686_16_gram888 box27686_16_gram895
private theorem box27686_16_gram887_checked : box27686_16_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram885_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram887_run box27686_16_gram887_left_eq box27686_16_gram887_right_eq box27686_16_gram888_checked box27686_16_gram895_checked

def box27686_16_gram885 : Tree 12 := .split 3 0x923032707031 1 7 (-33774600269927) box27686_16_gram886 box27686_16_gram887
theorem box27686_16_gram885_checked : box27686_16_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram875_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram885_run box27686_16_gram885_left_eq box27686_16_gram885_right_eq box27686_16_gram886_checked box27686_16_gram887_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
