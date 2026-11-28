module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1360_left.bind (run row27686Orientation.signs 3 0x87a3a273a371))).map Grid.toRows)
private def box27686_23_gram1361_run0 : Option (Grid 12) := box27686_23_gram1361_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1361_run0_eq : (box27686_23_gram1360_left.bind (run row27686Orientation.signs 3 0x87a3a273a371)) = box27686_23_gram1361_run0 := by decide +kernel

private theorem box27686_23_gram1361_run : box27686_23_gram1360_left.bind (run row27686Orientation.signs 3 0x87a3a273a371) = box27686_23_gram1361_run0 :=
  box27686_23_gram1361_run0_eq

private def box27686_23_gram1361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1361_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1361_left : Option (Grid 12) := box27686_23_gram1361_leftRows.map Grid.ofRows
private theorem box27686_23_gram1361_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1361_run0 0 0 1 10 (105745263104631) false = box27686_23_gram1361_left := by decide +kernel

private def box27686_23_gram1361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1361_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1361_right : Option (Grid 12) := box27686_23_gram1361_rightRows.map Grid.ofRows
private theorem box27686_23_gram1361_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1361_run0 0 0 1 10 (105745263104631) true = box27686_23_gram1361_right := by decide +kernel

private def box27686_23_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1361_left.bind (run row27686Orientation.signs 3 0x43a775a1a471))).map Grid.toRows)
private def box27686_23_gram1362_run0 : Option (Grid 12) := box27686_23_gram1362_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1362_run0_eq : (box27686_23_gram1361_left.bind (run row27686Orientation.signs 3 0x43a775a1a471)) = box27686_23_gram1362_run0 := by decide +kernel

private theorem box27686_23_gram1362_run : box27686_23_gram1361_left.bind (run row27686Orientation.signs 3 0x43a775a1a471) = box27686_23_gram1362_run0 :=
  box27686_23_gram1362_run0_eq

private def box27686_23_gram1362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1362_run0 0 0 3 7 (107613615115600) false).map Grid.toRows)
private def box27686_23_gram1362_left : Option (Grid 12) := box27686_23_gram1362_leftRows.map Grid.ofRows
private theorem box27686_23_gram1362_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1362_run0 0 0 3 7 (107613615115600) false = box27686_23_gram1362_left := by decide +kernel

private def box27686_23_gram1362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1362_run0 0 0 3 7 (107613615115600) true).map Grid.toRows)
private def box27686_23_gram1362_right : Option (Grid 12) := box27686_23_gram1362_rightRows.map Grid.ofRows
private theorem box27686_23_gram1362_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1362_run0 0 0 3 7 (107613615115600) true = box27686_23_gram1362_right := by decide +kernel

private def box27686_23_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1362_left.bind (run row27686Orientation.signs 32 0x7653637276536372647242a021a0b1837653b398a27121a0984084a084908073637287a1a271403184a021a0327043a72173a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1363_run0 : Option (Grid 12) := box27686_23_gram1363_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1363_run0_eq : (box27686_23_gram1362_left.bind (run row27686Orientation.signs 32 0x7653637276536372647242a021a0b1837653b398a27121a0984084a084908073637287a1a271403184a021a0327043a72173a0738073a072a371537143717031)) = box27686_23_gram1363_run0 := by decide +kernel

private theorem box27686_23_gram1363_run : box27686_23_gram1362_left.bind (run row27686Orientation.signs 32 0x7653637276536372647242a021a0b1837653b398a27121a0984084a084908073637287a1a271403184a021a0327043a72173a0738073a072a371537143717031) = box27686_23_gram1363_run0 :=
  box27686_23_gram1363_run0_eq

private def box27686_23_gram1363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1363_run0 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1363_left : Option (Grid 12) := box27686_23_gram1363_leftRows.map Grid.ofRows
private theorem box27686_23_gram1363_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1363_run0 0 0 1 7 (-43121131988642) false = box27686_23_gram1363_left := by decide +kernel

private def box27686_23_gram1363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1363_run0 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1363_right : Option (Grid 12) := box27686_23_gram1363_rightRows.map Grid.ofRows
private theorem box27686_23_gram1363_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1363_run0 0 0 1 7 (-43121131988642) true = box27686_23_gram1363_right := by decide +kernel

private def box27686_23_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1363_left.bind (run row27686Orientation.signs 32 0x21b66175b281762182a0b198b297b19761a591749783b18381738073a6539843b792635287a152a1b7815371a2715271873184a092a021a063703270a940b793b1938193a98397838173a0738073765391436372a072607287a175a1a471a3715371437132717031))).map Grid.toRows)
private def box27686_23_gram1364_run0 : Option (Grid 12) := box27686_23_gram1364_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1364_run0_eq : (box27686_23_gram1363_left.bind (run row27686Orientation.signs 32 0x21b66175b281762182a0b198b297b19761a591749783b18381738073a6539843b792635287a152a1b7815371a2715271873184a092a021a063703270a940b793b1938193a98397838173a0738073765391436372a072607287a175a1a471a3715371437132717031)) = box27686_23_gram1364_run0 := by decide +kernel

private def box27686_23_gram1364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1364_run0.bind (run row27686Orientation.signs 20 0x21b66175b281762182a0b198b297b19761a591749783b18381738073a6539843b792635287a152a1))).map Grid.toRows)
private def box27686_23_gram1364_run32 : Option (Grid 12) := box27686_23_gram1364_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1364_run32_eq : (box27686_23_gram1364_run0.bind (run row27686Orientation.signs 20 0x21b66175b281762182a0b198b297b19761a591749783b18381738073a6539843b792635287a152a1)) = box27686_23_gram1364_run32 := by decide +kernel

private theorem box27686_23_gram1364_run : box27686_23_gram1363_left.bind (run row27686Orientation.signs 52 0x21b66175b281762182a0b198b297b19761a591749783b18381738073a6539843b792635287a152a1b7815371a2715271873184a092a021a063703270a940b793b1938193a98397838173a0738073765391436372a072607287a175a1a471a3715371437132717031) = box27686_23_gram1364_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x21b66175b281762182a0b198b297b19761a591749783b18381738073a6539843b792635287a152a1b7815371a2715271873184a092a021a063703270a940b793b1938193a98397838173a0738073765391436372a072607287a175a1a471a3715371437132717031 box27686_23_gram1364_run0_eq (box27686_23_gram1364_run32_eq)

def box27686_23_gram1364 : Tree 12 := .close 52 0x21b66175b281762182a0b198b297b19761a591749783b18381738073a6539843b792635287a152a1b7815371a2715271873184a092a021a063703270a940b793b1938193a98397838173a0738073765391436372a072607287a175a1a471a3715371437132717031
private theorem box27686_23_gram1364_checked : box27686_23_gram1364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1363_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1364_run (by decide +kernel)

private def box27686_23_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1363_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978397539843763287a1957185719541854184a0637086b996b8608484938193978381738073645398439143769296726472637287a15471537142719731403184a092a042a021a03270a940864043a732a787a384938193a9838173a073807376536453914390436372a072607275a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_23_gram1365_run0 : Option (Grid 12) := box27686_23_gram1365_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1365_run0_eq : (box27686_23_gram1363_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978397539843763287a1957185719541854184a0637086b996b8608484938193978381738073645398439143769296726472637287a15471537142719731403184a092a042a021a03270a940864043a732a787a384938193a9838173a073807376536453914390436372a072607275a1a4715471a371637153714371a2717031)) = box27686_23_gram1365_run0 := by decide +kernel

private def box27686_23_gram1365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1365_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978397539843763287a1957185719541854184a0637086b996b8608484938193978381738073645398439143769296726472637287a154715371427197314031))).map Grid.toRows)
private def box27686_23_gram1365_run32 : Option (Grid 12) := box27686_23_gram1365_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1365_run32_eq : (box27686_23_gram1365_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978397539843763287a1957185719541854184a0637086b996b8608484938193978381738073645398439143769296726472637287a154715371427197314031)) = box27686_23_gram1365_run32 := by decide +kernel

private def box27686_23_gram1365_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1365_run32.bind (run row27686Orientation.signs 5 0x86b996b898b696758675))).map Grid.toRows)
private def box27686_23_gram1365_run64 : Option (Grid 12) := box27686_23_gram1365_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1365_run64_eq : (box27686_23_gram1365_run32.bind (run row27686Orientation.signs 5 0x86b996b898b696758675)) = box27686_23_gram1365_run64 := by decide +kernel

private theorem box27686_23_gram1365_run : box27686_23_gram1363_right.bind (run row27686Orientation.signs 69 0x86b996b898b696758675978397539843763287a1957185719541854184a0637086b996b8608484938193978381738073645398439143769296726472637287a15471537142719731403184a092a042a021a03270a940864043a732a787a384938193a9838173a073807376536453914390436372a072607275a1a4715471a371637153714371a2717031) = box27686_23_gram1365_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x86b996b898b696758675978397539843763287a1957185719541854184a0637086b996b8608484938193978381738073645398439143769296726472637287a15471537142719731403184a092a042a021a03270a940864043a732a787a384938193a9838173a073807376536453914390436372a072607275a1a4715471a371637153714371a2717031 box27686_23_gram1365_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696758675978397539843763287a1957185719541854184a0637086b996b8608484938193978381738073645398439143769296726472637287a154715371427197314031 box27686_23_gram1365_run32_eq (box27686_23_gram1365_run64_eq))

def box27686_23_gram1365 : Tree 12 := .close 69 0x86b996b898b696758675978397539843763287a1957185719541854184a0637086b996b8608484938193978381738073645398439143769296726472637287a15471537142719731403184a092a042a021a03270a940864043a732a787a384938193a9838173a073807376536453914390436372a072607275a1a4715471a371637153714371a2717031
private theorem box27686_23_gram1365_checked : box27686_23_gram1365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1363_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1365_run (by decide +kernel)

def box27686_23_gram1363 : Tree 12 := .split 32 0x7653637276536372647242a021a0b1837653b398a27121a0984084a084908073637287a1a271403184a021a0327043a72173a0738073a072a371537143717031 1 7 (-43121131988642) box27686_23_gram1364 box27686_23_gram1365
private theorem box27686_23_gram1363_checked : box27686_23_gram1363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1362_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1363_run box27686_23_gram1363_left_eq box27686_23_gram1363_right_eq box27686_23_gram1364_checked box27686_23_gram1365_checked

private def box27686_23_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1362_right.bind (run row27686Orientation.signs 23 0x765321a0984064726372a27184a042a021a084908073765340313270213043a787a3a0736372a072a37153717031))).map Grid.toRows)
private def box27686_23_gram1366_run0 : Option (Grid 12) := box27686_23_gram1366_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1366_run0_eq : (box27686_23_gram1362_right.bind (run row27686Orientation.signs 23 0x765321a0984064726372a27184a042a021a084908073765340313270213043a787a3a0736372a072a37153717031)) = box27686_23_gram1366_run0 := by decide +kernel

private theorem box27686_23_gram1366_run : box27686_23_gram1362_right.bind (run row27686Orientation.signs 23 0x765321a0984064726372a27184a042a021a084908073765340313270213043a787a3a0736372a072a37153717031) = box27686_23_gram1366_run0 :=
  box27686_23_gram1366_run0_eq

private def box27686_23_gram1366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1366_run0 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1366_left : Option (Grid 12) := box27686_23_gram1366_leftRows.map Grid.ofRows
private theorem box27686_23_gram1366_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1366_run0 0 0 1 7 (-43121131988642) false = box27686_23_gram1366_left := by decide +kernel

private def box27686_23_gram1366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1366_run0 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1366_right : Option (Grid 12) := box27686_23_gram1366_rightRows.map Grid.ofRows
private theorem box27686_23_gram1366_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1366_run0 0 0 1 7 (-43121131988642) true = box27686_23_gram1366_right := by decide +kernel

private def box27686_23_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1366_left.bind (run row27686Orientation.signs 32 0x21868675617581938541762121a0849086b996b861a591749783867382738173a653984376929672635287a152a1857154715371a2715271974184a092a021a03270a94043a78193a98397838173a0738073914390436372a07287a175a1a471a37163714371a27132717031))).map Grid.toRows)
private def box27686_23_gram1367_run0 : Option (Grid 12) := box27686_23_gram1367_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1367_run0_eq : (box27686_23_gram1366_left.bind (run row27686Orientation.signs 32 0x21868675617581938541762121a0849086b996b861a591749783867382738173a653984376929672635287a152a1857154715371a2715271974184a092a021a03270a94043a78193a98397838173a0738073914390436372a07287a175a1a471a37163714371a27132717031)) = box27686_23_gram1367_run0 := by decide +kernel

private def box27686_23_gram1367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1367_run0.bind (run row27686Orientation.signs 22 0x21868675617581938541762121a0849086b996b861a591749783867382738173a653984376929672635287a1))).map Grid.toRows)
private def box27686_23_gram1367_run32 : Option (Grid 12) := box27686_23_gram1367_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1367_run32_eq : (box27686_23_gram1367_run0.bind (run row27686Orientation.signs 22 0x21868675617581938541762121a0849086b996b861a591749783867382738173a653984376929672635287a1)) = box27686_23_gram1367_run32 := by decide +kernel

private theorem box27686_23_gram1367_run : box27686_23_gram1366_left.bind (run row27686Orientation.signs 54 0x21868675617581938541762121a0849086b996b861a591749783867382738173a653984376929672635287a152a1857154715371a2715271974184a092a021a03270a94043a78193a98397838173a0738073914390436372a07287a175a1a471a37163714371a27132717031) = box27686_23_gram1367_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x21868675617581938541762121a0849086b996b861a591749783867382738173a653984376929672635287a152a1857154715371a2715271974184a092a021a03270a94043a78193a98397838173a0738073914390436372a07287a175a1a471a37163714371a27132717031 box27686_23_gram1367_run0_eq (box27686_23_gram1367_run32_eq)

def box27686_23_gram1367 : Tree 12 := .close 54 0x21868675617581938541762121a0849086b996b861a591749783867382738173a653984376929672635287a152a1857154715371a2715271974184a092a021a03270a94043a78193a98397838173a0738073914390436372a07287a175a1a471a37163714371a27132717031
private theorem box27686_23_gram1367_checked : box27686_23_gram1367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1366_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1367_run (by decide +kernel)

private def box27686_23_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1366_right.bind (run row27686Orientation.signs 32 0x98b69675867597839753984395418541762184a086b996b89843914376929672615287a152a185715471537152719731403184a092a021a0a940864043a78493a9838173a0738073645391436372a072607287a175a1a4715471a37163714371a2717031))).map Grid.toRows)
private def box27686_23_gram1368_run0 : Option (Grid 12) := box27686_23_gram1368_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1368_run0_eq : (box27686_23_gram1366_right.bind (run row27686Orientation.signs 32 0x98b69675867597839753984395418541762184a086b996b89843914376929672615287a152a185715471537152719731403184a092a021a0a940864043a78493a9838173a0738073645391436372a072607287a175a1a4715471a37163714371a2717031)) = box27686_23_gram1368_run0 := by decide +kernel

private def box27686_23_gram1368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1368_run0.bind (run row27686Orientation.signs 18 0x98b69675867597839753984395418541762184a086b996b89843914376929672615287a1))).map Grid.toRows)
private def box27686_23_gram1368_run32 : Option (Grid 12) := box27686_23_gram1368_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1368_run32_eq : (box27686_23_gram1368_run0.bind (run row27686Orientation.signs 18 0x98b69675867597839753984395418541762184a086b996b89843914376929672615287a1)) = box27686_23_gram1368_run32 := by decide +kernel

private theorem box27686_23_gram1368_run : box27686_23_gram1366_right.bind (run row27686Orientation.signs 50 0x98b69675867597839753984395418541762184a086b996b89843914376929672615287a152a185715471537152719731403184a092a021a0a940864043a78493a9838173a0738073645391436372a072607287a175a1a4715471a37163714371a2717031) = box27686_23_gram1368_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b69675867597839753984395418541762184a086b996b89843914376929672615287a152a185715471537152719731403184a092a021a0a940864043a78493a9838173a0738073645391436372a072607287a175a1a4715471a37163714371a2717031 box27686_23_gram1368_run0_eq (box27686_23_gram1368_run32_eq)

def box27686_23_gram1368 : Tree 12 := .close 50 0x98b69675867597839753984395418541762184a086b996b89843914376929672615287a152a185715471537152719731403184a092a021a0a940864043a78493a9838173a0738073645391436372a072607287a175a1a4715471a37163714371a2717031
private theorem box27686_23_gram1368_checked : box27686_23_gram1368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1366_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1368_run (by decide +kernel)

def box27686_23_gram1366 : Tree 12 := .split 23 0x765321a0984064726372a27184a042a021a084908073765340313270213043a787a3a0736372a072a37153717031 1 7 (-43121131988642) box27686_23_gram1367 box27686_23_gram1368
private theorem box27686_23_gram1366_checked : box27686_23_gram1366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1362_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1366_run box27686_23_gram1366_left_eq box27686_23_gram1366_right_eq box27686_23_gram1367_checked box27686_23_gram1368_checked

def box27686_23_gram1362 : Tree 12 := .split 3 0x43a775a1a471 3 7 (107613615115600) box27686_23_gram1363 box27686_23_gram1366
private theorem box27686_23_gram1362_checked : box27686_23_gram1362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1361_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1362_run box27686_23_gram1362_left_eq box27686_23_gram1362_right_eq box27686_23_gram1363_checked box27686_23_gram1366_checked

private def box27686_23_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1361_right.bind (run row27686Orientation.signs 5 0x403143a787a175a1a471))).map Grid.toRows)
private def box27686_23_gram1369_run0 : Option (Grid 12) := box27686_23_gram1369_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1369_run0_eq : (box27686_23_gram1361_right.bind (run row27686Orientation.signs 5 0x403143a787a175a1a471)) = box27686_23_gram1369_run0 := by decide +kernel

private theorem box27686_23_gram1369_run : box27686_23_gram1361_right.bind (run row27686Orientation.signs 5 0x403143a787a175a1a471) = box27686_23_gram1369_run0 :=
  box27686_23_gram1369_run0_eq

private def box27686_23_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1369_run0 0 0 3 7 (107613615115600) false).map Grid.toRows)
private def box27686_23_gram1369_left : Option (Grid 12) := box27686_23_gram1369_leftRows.map Grid.ofRows
private theorem box27686_23_gram1369_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1369_run0 0 0 3 7 (107613615115600) false = box27686_23_gram1369_left := by decide +kernel

private def box27686_23_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1369_run0 0 0 3 7 (107613615115600) true).map Grid.toRows)
private def box27686_23_gram1369_right : Option (Grid 12) := box27686_23_gram1369_rightRows.map Grid.ofRows
private theorem box27686_23_gram1369_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1369_run0 0 0 3 7 (107613615115600) true = box27686_23_gram1369_right := by decide +kernel

private def box27686_23_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1369_left.bind (run row27686Orientation.signs 10 0x765363722130327032a776536372a37153717031))).map Grid.toRows)
private def box27686_23_gram1370_run0 : Option (Grid 12) := box27686_23_gram1370_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1370_run0_eq : (box27686_23_gram1369_left.bind (run row27686Orientation.signs 10 0x765363722130327032a776536372a37153717031)) = box27686_23_gram1370_run0 := by decide +kernel

private theorem box27686_23_gram1370_run : box27686_23_gram1369_left.bind (run row27686Orientation.signs 10 0x765363722130327032a776536372a37153717031) = box27686_23_gram1370_run0 :=
  box27686_23_gram1370_run0_eq

private def box27686_23_gram1370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1370_run0 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1370_left : Option (Grid 12) := box27686_23_gram1370_leftRows.map Grid.ofRows
private theorem box27686_23_gram1370_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1370_run0 0 0 1 7 (-43121131988642) false = box27686_23_gram1370_left := by decide +kernel

private def box27686_23_gram1370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1370_run0 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1370_right : Option (Grid 12) := box27686_23_gram1370_rightRows.map Grid.ofRows
private theorem box27686_23_gram1370_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1370_run0 0 0 1 7 (-43121131988642) true = box27686_23_gram1370_right := by decide +kernel

private def box27686_23_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1370_left.bind (run row27686Orientation.signs 32 0x98b69675867597838573984387a195718571974195418621762184a082a0213061a581938073a65391436352547153715271403198a021a03270a94043a732a787a35273a07380736372a07275a1a471a37153714371a2717031))).map Grid.toRows)
private def box27686_23_gram1371_run0 : Option (Grid 12) := box27686_23_gram1371_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1371_run0_eq : (box27686_23_gram1370_left.bind (run row27686Orientation.signs 32 0x98b69675867597838573984387a195718571974195418621762184a082a0213061a581938073a65391436352547153715271403198a021a03270a94043a732a787a35273a07380736372a07275a1a471a37153714371a2717031)) = box27686_23_gram1371_run0 := by decide +kernel

private def box27686_23_gram1371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1371_run0.bind (run row27686Orientation.signs 13 0x98b69675867597838573984387a1957185719741954186217621))).map Grid.toRows)
private def box27686_23_gram1371_run32 : Option (Grid 12) := box27686_23_gram1371_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1371_run32_eq : (box27686_23_gram1371_run0.bind (run row27686Orientation.signs 13 0x98b69675867597838573984387a1957185719741954186217621)) = box27686_23_gram1371_run32 := by decide +kernel

private theorem box27686_23_gram1371_run : box27686_23_gram1370_left.bind (run row27686Orientation.signs 45 0x98b69675867597838573984387a195718571974195418621762184a082a0213061a581938073a65391436352547153715271403198a021a03270a94043a732a787a35273a07380736372a07275a1a471a37153714371a2717031) = box27686_23_gram1371_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b69675867597838573984387a195718571974195418621762184a082a0213061a581938073a65391436352547153715271403198a021a03270a94043a732a787a35273a07380736372a07275a1a471a37153714371a2717031 box27686_23_gram1371_run0_eq (box27686_23_gram1371_run32_eq)

def box27686_23_gram1371 : Tree 12 := .close 45 0x98b69675867597838573984387a195718571974195418621762184a082a0213061a581938073a65391436352547153715271403198a021a03270a94043a732a787a35273a07380736372a07275a1a471a37153714371a2717031
private theorem box27686_23_gram1371_checked : box27686_23_gram1371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1370_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1371_run (by decide +kernel)

private def box27686_23_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1370_right.bind (run row27686Orientation.signs 32 0x409898b69675867597539843957195418621762184a082a0213021a761a597838573a2738073a653635252a154715371403198a03270a9402130632043a732a787a35273a07380739143a072607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1372_run0 : Option (Grid 12) := box27686_23_gram1372_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1372_run0_eq : (box27686_23_gram1370_right.bind (run row27686Orientation.signs 32 0x409898b69675867597539843957195418621762184a082a0213021a761a597838573a2738073a653635252a154715371403198a03270a9402130632043a732a787a35273a07380739143a072607275a1a471a371537143717031)) = box27686_23_gram1372_run0 := by decide +kernel

private def box27686_23_gram1372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1372_run0.bind (run row27686Orientation.signs 13 0x409898b69675867597539843957195418621762184a082a02130))).map Grid.toRows)
private def box27686_23_gram1372_run32 : Option (Grid 12) := box27686_23_gram1372_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1372_run32_eq : (box27686_23_gram1372_run0.bind (run row27686Orientation.signs 13 0x409898b69675867597539843957195418621762184a082a02130)) = box27686_23_gram1372_run32 := by decide +kernel

private theorem box27686_23_gram1372_run : box27686_23_gram1370_right.bind (run row27686Orientation.signs 45 0x409898b69675867597539843957195418621762184a082a0213021a761a597838573a2738073a653635252a154715371403198a03270a9402130632043a732a787a35273a07380739143a072607275a1a471a371537143717031) = box27686_23_gram1372_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b69675867597539843957195418621762184a082a0213021a761a597838573a2738073a653635252a154715371403198a03270a9402130632043a732a787a35273a07380739143a072607275a1a471a371537143717031 box27686_23_gram1372_run0_eq (box27686_23_gram1372_run32_eq)

def box27686_23_gram1372 : Tree 12 := .close 45 0x409898b69675867597539843957195418621762184a082a0213021a761a597838573a2738073a653635252a154715371403198a03270a9402130632043a732a787a35273a07380739143a072607275a1a471a371537143717031
private theorem box27686_23_gram1372_checked : box27686_23_gram1372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1370_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1372_run (by decide +kernel)

def box27686_23_gram1370 : Tree 12 := .split 10 0x765363722130327032a776536372a37153717031 1 7 (-43121131988642) box27686_23_gram1371 box27686_23_gram1372
private theorem box27686_23_gram1370_checked : box27686_23_gram1370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1369_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1370_run box27686_23_gram1370_left_eq box27686_23_gram1370_right_eq box27686_23_gram1371_checked box27686_23_gram1372_checked

private def box27686_23_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1369_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b8967561758621762161a576a2a62182a09840615252a19571a27184a02130849397835273984391439043403198a084a084903270a94043a732a787a3a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1373_run0 : Option (Grid 12) := box27686_23_gram1373_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1373_run0_eq : (box27686_23_gram1369_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b8967561758621762161a576a2a62182a09840615252a19571a27184a02130849397835273984391439043403198a084a084903270a94043a732a787a3a0738073a072a371537143717031)) = box27686_23_gram1373_run0 := by decide +kernel

private def box27686_23_gram1373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1373_run0.bind (run row27686Orientation.signs 10 0x81628132826186b996b8967561758621762161a5))).map Grid.toRows)
private def box27686_23_gram1373_run32 : Option (Grid 12) := box27686_23_gram1373_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1373_run32_eq : (box27686_23_gram1373_run0.bind (run row27686Orientation.signs 10 0x81628132826186b996b8967561758621762161a5)) = box27686_23_gram1373_run32 := by decide +kernel

private theorem box27686_23_gram1373_run : box27686_23_gram1369_right.bind (run row27686Orientation.signs 42 0x81628132826186b996b8967561758621762161a576a2a62182a09840615252a19571a27184a02130849397835273984391439043403198a084a084903270a94043a732a787a3a0738073a072a371537143717031) = box27686_23_gram1373_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x81628132826186b996b8967561758621762161a576a2a62182a09840615252a19571a27184a02130849397835273984391439043403198a084a084903270a94043a732a787a3a0738073a072a371537143717031 box27686_23_gram1373_run0_eq (box27686_23_gram1373_run32_eq)

def box27686_23_gram1373 : Tree 12 := .close 42 0x81628132826186b996b8967561758621762161a576a2a62182a09840615252a19571a27184a02130849397835273984391439043403198a084a084903270a94043a732a787a3a0738073a072a371537143717031
private theorem box27686_23_gram1373_checked : box27686_23_gram1373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1369_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1373_run (by decide +kernel)

def box27686_23_gram1369 : Tree 12 := .split 5 0x403143a787a175a1a471 3 7 (107613615115600) box27686_23_gram1370 box27686_23_gram1373
private theorem box27686_23_gram1369_checked : box27686_23_gram1369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1361_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1369_run box27686_23_gram1369_left_eq box27686_23_gram1369_right_eq box27686_23_gram1370_checked box27686_23_gram1373_checked

def box27686_23_gram1361 : Tree 12 := .split 3 0x87a3a273a371 1 10 (105745263104631) box27686_23_gram1362 box27686_23_gram1369
theorem box27686_23_gram1361_checked : box27686_23_gram1361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1360_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1361_run box27686_23_gram1361_left_eq box27686_23_gram1361_right_eq box27686_23_gram1362_checked box27686_23_gram1369_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
