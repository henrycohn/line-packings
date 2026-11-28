module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram583_right.bind (run row27686Orientation.signs 10 0x3210217321303210217321303210217332102173))).map Grid.toRows)
private def box27686_8_gram589_run0 : Option (Grid 12) := box27686_8_gram589_run0Rows.map Grid.ofRows
private theorem box27686_8_gram589_run0_eq : (box27686_8_gram583_right.bind (run row27686Orientation.signs 10 0x3210217321303210217321303210217332102173)) = box27686_8_gram589_run0 := by decide +kernel

private theorem box27686_8_gram589_run : box27686_8_gram583_right.bind (run row27686Orientation.signs 10 0x3210217321303210217321303210217332102173) = box27686_8_gram589_run0 :=
  box27686_8_gram589_run0_eq

private def box27686_8_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram589_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram589_left : Option (Grid 12) := box27686_8_gram589_leftRows.map Grid.ofRows
private theorem box27686_8_gram589_left_eq : splitChild? row27686Orientation.signs box27686_8_gram589_run0 0 0 1 10 (88234466724835) false = box27686_8_gram589_left := by decide +kernel

private def box27686_8_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram589_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram589_right : Option (Grid 12) := box27686_8_gram589_rightRows.map Grid.ofRows
private theorem box27686_8_gram589_right_eq : splitChild? row27686Orientation.signs box27686_8_gram589_run0 0 0 1 10 (88234466724835) true = box27686_8_gram589_right := by decide +kernel

private def box27686_8_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram589_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_8_gram590_run0 : Option (Grid 12) := box27686_8_gram590_run0Rows.map Grid.ofRows
private theorem box27686_8_gram590_run0_eq : (box27686_8_gram589_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_8_gram590_run0 := by decide +kernel

private theorem box27686_8_gram590_run : box27686_8_gram589_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_8_gram590_run0 :=
  box27686_8_gram590_run0_eq

private def box27686_8_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram590_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram590_left : Option (Grid 12) := box27686_8_gram590_leftRows.map Grid.ofRows
private theorem box27686_8_gram590_left_eq : splitChild? row27686Orientation.signs box27686_8_gram590_run0 0 0 3 7 (72908962913483) false = box27686_8_gram590_left := by decide +kernel

private def box27686_8_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram590_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram590_right : Option (Grid 12) := box27686_8_gram590_rightRows.map Grid.ofRows
private theorem box27686_8_gram590_right_eq : splitChild? row27686Orientation.signs box27686_8_gram590_run0 0 0 3 7 (72908962913483) true = box27686_8_gram590_right := by decide +kernel

private def box27686_8_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram590_left.bind (run row27686Orientation.signs 21 0x76539830632032108073607287a121303210817387a121303210817387a121303210817387a121737031))).map Grid.toRows)
private def box27686_8_gram591_run0 : Option (Grid 12) := box27686_8_gram591_run0Rows.map Grid.ofRows
private theorem box27686_8_gram591_run0_eq : (box27686_8_gram590_left.bind (run row27686Orientation.signs 21 0x76539830632032108073607287a121303210817387a121303210817387a121303210817387a121737031)) = box27686_8_gram591_run0 := by decide +kernel

private theorem box27686_8_gram591_run : box27686_8_gram590_left.bind (run row27686Orientation.signs 21 0x76539830632032108073607287a121303210817387a121303210817387a121303210817387a121737031) = box27686_8_gram591_run0 :=
  box27686_8_gram591_run0_eq

private def box27686_8_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram591_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram591_left : Option (Grid 12) := box27686_8_gram591_leftRows.map Grid.ofRows
private theorem box27686_8_gram591_left_eq : splitChild? row27686Orientation.signs box27686_8_gram591_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram591_left := by decide +kernel

private def box27686_8_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram591_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram591_right : Option (Grid 12) := box27686_8_gram591_rightRows.map Grid.ofRows
private theorem box27686_8_gram591_right_eq : splitChild? row27686Orientation.signs box27686_8_gram591_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram591_right := by decide +kernel

private def box27686_8_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram591_left.bind (run row27686Orientation.signs 32 0x643164906480618086b961a960a996b896a564a5a685a9749174819397839573857391738073a6536072635287a19871957185719731403186219180984086a561a591748193a983978385735273a65376539843635284a15471537143719541849091806320981084a743a79174978382735273a0738073607287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_8_gram592_run0 : Option (Grid 12) := box27686_8_gram592_run0Rows.map Grid.ofRows
private theorem box27686_8_gram592_run0_eq : (box27686_8_gram591_left.bind (run row27686Orientation.signs 32 0x643164906480618086b961a960a996b896a564a5a685a9749174819397839573857391738073a6536072635287a19871957185719731403186219180984086a561a591748193a983978385735273a65376539843635284a15471537143719541849091806320981084a743a79174978382735273a0738073607287a175a1a471a37153717031)) = box27686_8_gram592_run0 := by decide +kernel

private def box27686_8_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram592_run0.bind (run row27686Orientation.signs 32 0x643164906480618086b961a960a996b896a564a5a685a9749174819397839573857391738073a6536072635287a19871957185719731403186219180984086a561a591748193))).map Grid.toRows)
private def box27686_8_gram592_run32 : Option (Grid 12) := box27686_8_gram592_run32Rows.map Grid.ofRows
private theorem box27686_8_gram592_run32_eq : (box27686_8_gram592_run0.bind (run row27686Orientation.signs 32 0x643164906480618086b961a960a996b896a564a5a685a9749174819397839573857391738073a6536072635287a19871957185719731403186219180984086a561a591748193)) = box27686_8_gram592_run32 := by decide +kernel

private def box27686_8_gram592_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram592_run32.bind (run row27686Orientation.signs 3 0x643164906480))).map Grid.toRows)
private def box27686_8_gram592_run64 : Option (Grid 12) := box27686_8_gram592_run64Rows.map Grid.ofRows
private theorem box27686_8_gram592_run64_eq : (box27686_8_gram592_run32.bind (run row27686Orientation.signs 3 0x643164906480)) = box27686_8_gram592_run64 := by decide +kernel

private theorem box27686_8_gram592_run : box27686_8_gram591_left.bind (run row27686Orientation.signs 67 0x643164906480618086b961a960a996b896a564a5a685a9749174819397839573857391738073a6536072635287a19871957185719731403186219180984086a561a591748193a983978385735273a65376539843635284a15471537143719541849091806320981084a743a79174978382735273a0738073607287a175a1a471a37153717031) = box27686_8_gram592_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x643164906480618086b961a960a996b896a564a5a685a9749174819397839573857391738073a6536072635287a19871957185719731403186219180984086a561a591748193a983978385735273a65376539843635284a15471537143719541849091806320981084a743a79174978382735273a0738073607287a175a1a471a37153717031 box27686_8_gram592_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x643164906480618086b961a960a996b896a564a5a685a9749174819397839573857391738073a6536072635287a19871957185719731403186219180984086a561a591748193 box27686_8_gram592_run32_eq (box27686_8_gram592_run64_eq))

def box27686_8_gram592 : Tree 12 := .close 67 0x643164906480618086b961a960a996b896a564a5a685a9749174819397839573857391738073a6536072635287a19871957185719731403186219180984086a561a591748193a983978385735273a65376539843635284a15471537143719541849091806320981084a743a79174978382735273a0738073607287a175a1a471a37153717031
private theorem box27686_8_gram592_checked : box27686_8_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram591_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram592_run (by decide +kernel)

private def box27686_8_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram591_right.bind (run row27686Orientation.signs 28 0x5286867582658673827352637632321063a886a5a6858573a65386537653635287a1857153712130321052738173217387a175a1a3715371))).map Grid.toRows)
private def box27686_8_gram593_run0 : Option (Grid 12) := box27686_8_gram593_run0Rows.map Grid.ofRows
private theorem box27686_8_gram593_run0_eq : (box27686_8_gram591_right.bind (run row27686Orientation.signs 28 0x5286867582658673827352637632321063a886a5a6858573a65386537653635287a1857153712130321052738173217387a175a1a3715371)) = box27686_8_gram593_run0 := by decide +kernel

private theorem box27686_8_gram593_run : box27686_8_gram591_right.bind (run row27686Orientation.signs 28 0x5286867582658673827352637632321063a886a5a6858573a65386537653635287a1857153712130321052738173217387a175a1a3715371) = box27686_8_gram593_run0 :=
  box27686_8_gram593_run0_eq

def box27686_8_gram593 : Tree 12 := .close 28 0x5286867582658673827352637632321063a886a5a6858573a65386537653635287a1857153712130321052738173217387a175a1a3715371
private theorem box27686_8_gram593_checked : box27686_8_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram591_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram593_run (by decide +kernel)

def box27686_8_gram591 : Tree 12 := .split 21 0x76539830632032108073607287a121303210817387a121303210817387a121303210817387a121737031 1 7 (-29626527727398) box27686_8_gram592 box27686_8_gram593
private theorem box27686_8_gram591_checked : box27686_8_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram590_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram591_run box27686_8_gram591_left_eq box27686_8_gram591_right_eq box27686_8_gram592_checked box27686_8_gram593_checked

private theorem box27686_8_gram594_run : box27686_8_gram590_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram590_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram590_right

private def box27686_8_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram590_right 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram594_left : Option (Grid 12) := box27686_8_gram594_leftRows.map Grid.ofRows
private theorem box27686_8_gram594_left_eq : splitChild? row27686Orientation.signs box27686_8_gram590_right 0 0 1 7 (-29626527727398) false = box27686_8_gram594_left := by decide +kernel

private def box27686_8_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram590_right 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram594_right : Option (Grid 12) := box27686_8_gram594_rightRows.map Grid.ofRows
private theorem box27686_8_gram594_right_eq : splitChild? row27686Orientation.signs box27686_8_gram590_right 0 0 1 7 (-29626527727398) true = box27686_8_gram594_right := by decide +kernel

private def box27686_8_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram594_left.bind (run row27686Orientation.signs 32 0xb09880948073b07287a1b2a1ba81b781408198718471a271973187319031b198b197719491748193978391838173807387a1b78198718741973184909840b794b194b18491748193978391738173807387a184a190314031918098409174849381939783a27321739843914384a14371403184a084903270983043a784a5a073807387a18571a4715471a3717031))).map Grid.toRows)
private def box27686_8_gram595_run0 : Option (Grid 12) := box27686_8_gram595_run0Rows.map Grid.ofRows
private theorem box27686_8_gram595_run0_eq : (box27686_8_gram594_left.bind (run row27686Orientation.signs 32 0xb09880948073b07287a1b2a1ba81b781408198718471a271973187319031b198b197719491748193978391838173807387a1b78198718741973184909840b794b194b18491748193978391738173807387a184a190314031918098409174849381939783a27321739843914384a14371403184a084903270983043a784a5a073807387a18571a4715471a3717031)) = box27686_8_gram595_run0 := by decide +kernel

private def box27686_8_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram595_run0.bind (run row27686Orientation.signs 32 0xb09880948073b07287a1b2a1ba81b781408198718471a271973187319031b198b197719491748193978391838173807387a1b78198718741973184909840b794b194b18491748193978391738173))).map Grid.toRows)
private def box27686_8_gram595_run32 : Option (Grid 12) := box27686_8_gram595_run32Rows.map Grid.ofRows
private theorem box27686_8_gram595_run32_eq : (box27686_8_gram595_run0.bind (run row27686Orientation.signs 32 0xb09880948073b07287a1b2a1ba81b781408198718471a271973187319031b198b197719491748193978391838173807387a1b78198718741973184909840b794b194b18491748193978391738173)) = box27686_8_gram595_run32 := by decide +kernel

private def box27686_8_gram595_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram595_run32.bind (run row27686Orientation.signs 7 0xb09880948073b07287a1b2a1ba81))).map Grid.toRows)
private def box27686_8_gram595_run64 : Option (Grid 12) := box27686_8_gram595_run64Rows.map Grid.ofRows
private theorem box27686_8_gram595_run64_eq : (box27686_8_gram595_run32.bind (run row27686Orientation.signs 7 0xb09880948073b07287a1b2a1ba81)) = box27686_8_gram595_run64 := by decide +kernel

private theorem box27686_8_gram595_run : box27686_8_gram594_left.bind (run row27686Orientation.signs 71 0xb09880948073b07287a1b2a1ba81b781408198718471a271973187319031b198b197719491748193978391838173807387a1b78198718741973184909840b794b194b18491748193978391738173807387a184a190314031918098409174849381939783a27321739843914384a14371403184a084903270983043a784a5a073807387a18571a4715471a3717031) = box27686_8_gram595_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xb09880948073b07287a1b2a1ba81b781408198718471a271973187319031b198b197719491748193978391838173807387a1b78198718741973184909840b794b194b18491748193978391738173807387a184a190314031918098409174849381939783a27321739843914384a14371403184a084903270983043a784a5a073807387a18571a4715471a3717031 box27686_8_gram595_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xb09880948073b07287a1b2a1ba81b781408198718471a271973187319031b198b197719491748193978391838173807387a1b78198718741973184909840b794b194b18491748193978391738173 box27686_8_gram595_run32_eq (box27686_8_gram595_run64_eq))

def box27686_8_gram595 : Tree 12 := .close 71 0xb09880948073b07287a1b2a1ba81b781408198718471a271973187319031b198b197719491748193978391838173807387a1b78198718741973184909840b794b194b18491748193978391738173807387a184a190314031918098409174849381939783a27321739843914384a14371403184a084903270983043a784a5a073807387a18571a4715471a3717031
private theorem box27686_8_gram595_checked : box27686_8_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram594_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram595_run (by decide +kernel)

private def box27686_8_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram594_right.bind (run row27686Orientation.signs 6 0x321053712130321021737031))).map Grid.toRows)
private def box27686_8_gram596_run0 : Option (Grid 12) := box27686_8_gram596_run0Rows.map Grid.ofRows
private theorem box27686_8_gram596_run0_eq : (box27686_8_gram594_right.bind (run row27686Orientation.signs 6 0x321053712130321021737031)) = box27686_8_gram596_run0 := by decide +kernel

private theorem box27686_8_gram596_run : box27686_8_gram594_right.bind (run row27686Orientation.signs 6 0x321053712130321021737031) = box27686_8_gram596_run0 :=
  box27686_8_gram596_run0_eq

private def box27686_8_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram596_run0 0 0 1 10 (76512878925347) false).map Grid.toRows)
private def box27686_8_gram596_left : Option (Grid 12) := box27686_8_gram596_leftRows.map Grid.ofRows
private theorem box27686_8_gram596_left_eq : splitChild? row27686Orientation.signs box27686_8_gram596_run0 0 0 1 10 (76512878925347) false = box27686_8_gram596_left := by decide +kernel

private def box27686_8_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram596_run0 0 0 1 10 (76512878925347) true).map Grid.toRows)
private def box27686_8_gram596_right : Option (Grid 12) := box27686_8_gram596_rightRows.map Grid.ofRows
private theorem box27686_8_gram596_right_eq : splitChild? row27686Orientation.signs box27686_8_gram596_run0 0 0 1 10 (76512878925347) true = box27686_8_gram596_right := by decide +kernel

private def box27686_8_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram596_left.bind (run row27686Orientation.signs 27 0x8265526385628671762163a886a561a5a6858265857382735273a65386537653635287a185715371632052738173607287a175a1a371))).map Grid.toRows)
private def box27686_8_gram597_run0 : Option (Grid 12) := box27686_8_gram597_run0Rows.map Grid.ofRows
private theorem box27686_8_gram597_run0_eq : (box27686_8_gram596_left.bind (run row27686Orientation.signs 27 0x8265526385628671762163a886a561a5a6858265857382735273a65386537653635287a185715371632052738173607287a175a1a371)) = box27686_8_gram597_run0 := by decide +kernel

private theorem box27686_8_gram597_run : box27686_8_gram596_left.bind (run row27686Orientation.signs 27 0x8265526385628671762163a886a561a5a6858265857382735273a65386537653635287a185715371632052738173607287a175a1a371) = box27686_8_gram597_run0 :=
  box27686_8_gram597_run0_eq

def box27686_8_gram597 : Tree 12 := .close 27 0x8265526385628671762163a886a561a5a6858265857382735273a65386537653635287a185715371632052738173607287a175a1a371
private theorem box27686_8_gram597_checked : box27686_8_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram596_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram597_run (by decide +kernel)

private def box27686_8_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram596_right.bind (run row27686Orientation.signs 28 0x85768675856276328671762163a886a561a5a6858265857382735273a65386537653635287a185715371632052738173607287a175a1a371))).map Grid.toRows)
private def box27686_8_gram598_run0 : Option (Grid 12) := box27686_8_gram598_run0Rows.map Grid.ofRows
private theorem box27686_8_gram598_run0_eq : (box27686_8_gram596_right.bind (run row27686Orientation.signs 28 0x85768675856276328671762163a886a561a5a6858265857382735273a65386537653635287a185715371632052738173607287a175a1a371)) = box27686_8_gram598_run0 := by decide +kernel

private theorem box27686_8_gram598_run : box27686_8_gram596_right.bind (run row27686Orientation.signs 28 0x85768675856276328671762163a886a561a5a6858265857382735273a65386537653635287a185715371632052738173607287a175a1a371) = box27686_8_gram598_run0 :=
  box27686_8_gram598_run0_eq

def box27686_8_gram598 : Tree 12 := .close 28 0x85768675856276328671762163a886a561a5a6858265857382735273a65386537653635287a185715371632052738173607287a175a1a371
private theorem box27686_8_gram598_checked : box27686_8_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram596_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram598_run (by decide +kernel)

def box27686_8_gram596 : Tree 12 := .split 6 0x321053712130321021737031 1 10 (76512878925347) box27686_8_gram597 box27686_8_gram598
private theorem box27686_8_gram596_checked : box27686_8_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram594_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram596_run box27686_8_gram596_left_eq box27686_8_gram596_right_eq box27686_8_gram597_checked box27686_8_gram598_checked

def box27686_8_gram594 : Tree 12 := .split 0 0x0 1 7 (-29626527727398) box27686_8_gram595 box27686_8_gram596
private theorem box27686_8_gram594_checked : box27686_8_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram590_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram594_run box27686_8_gram594_left_eq box27686_8_gram594_right_eq box27686_8_gram595_checked box27686_8_gram596_checked

def box27686_8_gram590 : Tree 12 := .split 1 0x75a1 3 7 (72908962913483) box27686_8_gram591 box27686_8_gram594
private theorem box27686_8_gram590_checked : box27686_8_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram589_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram590_run box27686_8_gram590_left_eq box27686_8_gram590_right_eq box27686_8_gram591_checked box27686_8_gram594_checked

private def box27686_8_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram589_right.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_8_gram599_run0 : Option (Grid 12) := box27686_8_gram599_run0Rows.map Grid.ofRows
private theorem box27686_8_gram599_run0_eq : (box27686_8_gram589_right.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_8_gram599_run0 := by decide +kernel

private theorem box27686_8_gram599_run : box27686_8_gram589_right.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_8_gram599_run0 :=
  box27686_8_gram599_run0_eq

private def box27686_8_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram599_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram599_left : Option (Grid 12) := box27686_8_gram599_leftRows.map Grid.ofRows
private theorem box27686_8_gram599_left_eq : splitChild? row27686Orientation.signs box27686_8_gram599_run0 0 0 3 7 (72908962913483) false = box27686_8_gram599_left := by decide +kernel

private def box27686_8_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram599_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram599_right : Option (Grid 12) := box27686_8_gram599_rightRows.map Grid.ofRows
private theorem box27686_8_gram599_right_eq : splitChild? row27686Orientation.signs box27686_8_gram599_run0 0 0 3 7 (72908962913483) true = box27686_8_gram599_right := by decide +kernel

private def box27686_8_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram599_left.bind (run row27686Orientation.signs 7 0x21303210817387a1213032102173))).map Grid.toRows)
private def box27686_8_gram600_run0 : Option (Grid 12) := box27686_8_gram600_run0Rows.map Grid.ofRows
private theorem box27686_8_gram600_run0_eq : (box27686_8_gram599_left.bind (run row27686Orientation.signs 7 0x21303210817387a1213032102173)) = box27686_8_gram600_run0 := by decide +kernel

private theorem box27686_8_gram600_run : box27686_8_gram599_left.bind (run row27686Orientation.signs 7 0x21303210817387a1213032102173) = box27686_8_gram600_run0 :=
  box27686_8_gram600_run0_eq

private def box27686_8_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram600_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram600_left : Option (Grid 12) := box27686_8_gram600_leftRows.map Grid.ofRows
private theorem box27686_8_gram600_left_eq : splitChild? row27686Orientation.signs box27686_8_gram600_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram600_left := by decide +kernel

private def box27686_8_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram600_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram600_right : Option (Grid 12) := box27686_8_gram600_rightRows.map Grid.ofRows
private theorem box27686_8_gram600_right_eq : splitChild? row27686Orientation.signs box27686_8_gram600_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram600_right := by decide +kernel

private def box27686_8_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram600_left.bind (run row27686Orientation.signs 32 0x98b6967186717621984096b861a587a184a19731a6218621984061a59174978382738173807387a184a1a621984061a584934031a621984061a5847381738073a65376539143635287a153714371632084a743a7a27352738173607287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_8_gram601_run0 : Option (Grid 12) := box27686_8_gram601_run0Rows.map Grid.ofRows
private theorem box27686_8_gram601_run0_eq : (box27686_8_gram600_left.bind (run row27686Orientation.signs 32 0x98b6967186717621984096b861a587a184a19731a6218621984061a59174978382738173807387a184a1a621984061a584934031a621984061a5847381738073a65376539143635287a153714371632084a743a7a27352738173607287a175a1a471a37153717031)) = box27686_8_gram601_run0 := by decide +kernel

private def box27686_8_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram601_run0.bind (run row27686Orientation.signs 20 0x98b6967186717621984096b861a587a184a19731a6218621984061a59174978382738173807387a1))).map Grid.toRows)
private def box27686_8_gram601_run32 : Option (Grid 12) := box27686_8_gram601_run32Rows.map Grid.ofRows
private theorem box27686_8_gram601_run32_eq : (box27686_8_gram601_run0.bind (run row27686Orientation.signs 20 0x98b6967186717621984096b861a587a184a19731a6218621984061a59174978382738173807387a1)) = box27686_8_gram601_run32 := by decide +kernel

private theorem box27686_8_gram601_run : box27686_8_gram600_left.bind (run row27686Orientation.signs 52 0x98b6967186717621984096b861a587a184a19731a6218621984061a59174978382738173807387a184a1a621984061a584934031a621984061a5847381738073a65376539143635287a153714371632084a743a7a27352738173607287a175a1a471a37153717031) = box27686_8_gram601_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b6967186717621984096b861a587a184a19731a6218621984061a59174978382738173807387a184a1a621984061a584934031a621984061a5847381738073a65376539143635287a153714371632084a743a7a27352738173607287a175a1a471a37153717031 box27686_8_gram601_run0_eq (box27686_8_gram601_run32_eq)

def box27686_8_gram601 : Tree 12 := .close 52 0x98b6967186717621984096b861a587a184a19731a6218621984061a59174978382738173807387a184a1a621984061a584934031a621984061a5847381738073a65376539143635287a153714371632084a743a7a27352738173607287a175a1a471a37153717031
private theorem box27686_8_gram601_checked : box27686_8_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram600_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram601_run (by decide +kernel)

private def box27686_8_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram600_right.bind (run row27686Orientation.signs 32 0x618261727681826186212130321061758273817387a176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a37153717031))).map Grid.toRows)
private def box27686_8_gram602_run0 : Option (Grid 12) := box27686_8_gram602_run0Rows.map Grid.ofRows
private theorem box27686_8_gram602_run0_eq : (box27686_8_gram600_right.bind (run row27686Orientation.signs 32 0x618261727681826186212130321061758273817387a176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a37153717031)) = box27686_8_gram602_run0 := by decide +kernel

private def box27686_8_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram602_run0.bind (run row27686Orientation.signs 1 0x6182))).map Grid.toRows)
private def box27686_8_gram602_run32 : Option (Grid 12) := box27686_8_gram602_run32Rows.map Grid.ofRows
private theorem box27686_8_gram602_run32_eq : (box27686_8_gram602_run0.bind (run row27686Orientation.signs 1 0x6182)) = box27686_8_gram602_run32 := by decide +kernel

private theorem box27686_8_gram602_run : box27686_8_gram600_right.bind (run row27686Orientation.signs 33 0x618261727681826186212130321061758273817387a176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a37153717031) = box27686_8_gram602_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x618261727681826186212130321061758273817387a176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a37153717031 box27686_8_gram602_run0_eq (box27686_8_gram602_run32_eq)

def box27686_8_gram602 : Tree 12 := .close 33 0x618261727681826186212130321061758273817387a176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a37153717031
private theorem box27686_8_gram602_checked : box27686_8_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram600_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram602_run (by decide +kernel)

def box27686_8_gram600 : Tree 12 := .split 7 0x21303210817387a1213032102173 1 7 (-29626527727398) box27686_8_gram601 box27686_8_gram602
private theorem box27686_8_gram600_checked : box27686_8_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram599_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram600_run box27686_8_gram600_left_eq box27686_8_gram600_right_eq box27686_8_gram601_checked box27686_8_gram602_checked

private def box27686_8_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram599_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_8_gram603_run0 : Option (Grid 12) := box27686_8_gram603_run0Rows.map Grid.ofRows
private theorem box27686_8_gram603_run0_eq : (box27686_8_gram599_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_8_gram603_run0 := by decide +kernel

private theorem box27686_8_gram603_run : box27686_8_gram599_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_8_gram603_run0 :=
  box27686_8_gram603_run0_eq

private def box27686_8_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram603_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram603_left : Option (Grid 12) := box27686_8_gram603_leftRows.map Grid.ofRows
private theorem box27686_8_gram603_left_eq : splitChild? row27686Orientation.signs box27686_8_gram603_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram603_left := by decide +kernel

private def box27686_8_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram603_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram603_right : Option (Grid 12) := box27686_8_gram603_rightRows.map Grid.ofRows
private theorem box27686_8_gram603_right_eq : splitChild? row27686Orientation.signs box27686_8_gram603_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram603_right := by decide +kernel

private def box27686_8_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram603_left.bind (run row27686Orientation.signs 32 0xb198b197b18491748193978391738073607287a1b7818471903184909840b1849174b79381939783b18391738073765387a18471b398917481939783917387a198406320917481939783917387a184719174819397839173807387a19840917481939783917387a184a1917481939783917387a191748193978387a191748193978387a19840849381935341403184a0984084938473217380739143607287a154715371437140313270983043a78173a0738073a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram604_run0 : Option (Grid 12) := box27686_8_gram604_run0Rows.map Grid.ofRows
private theorem box27686_8_gram604_run0_eq : (box27686_8_gram603_left.bind (run row27686Orientation.signs 32 0xb198b197b18491748193978391738073607287a1b7818471903184909840b1849174b79381939783b18391738073765387a18471b398917481939783917387a198406320917481939783917387a184719174819397839173807387a19840917481939783917387a184a1917481939783917387a191748193978387a191748193978387a19840849381935341403184a0984084938473217380739143607287a154715371437140313270983043a78173a0738073a07287a175a1a471a37143717031)) = box27686_8_gram604_run0 := by decide +kernel

private def box27686_8_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram604_run0.bind (run row27686Orientation.signs 32 0xb198b197b18491748193978391738073607287a1b7818471903184909840b1849174b79381939783b18391738073765387a18471b398917481939783917387a198406320917481939783917387a184719174819397839173807387a19840917481939783917387a184a1917481939783917387a191748193978387a1917481939783))).map Grid.toRows)
private def box27686_8_gram604_run32 : Option (Grid 12) := box27686_8_gram604_run32Rows.map Grid.ofRows
private theorem box27686_8_gram604_run32_eq : (box27686_8_gram604_run0.bind (run row27686Orientation.signs 32 0xb198b197b18491748193978391738073607287a1b7818471903184909840b1849174b79381939783b18391738073765387a18471b398917481939783917387a198406320917481939783917387a184719174819397839173807387a19840917481939783917387a184a1917481939783917387a191748193978387a1917481939783)) = box27686_8_gram604_run32 := by decide +kernel

private def box27686_8_gram604_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram604_run32.bind (run row27686Orientation.signs 32 0xb198b197b18491748193978391738073607287a1b7818471903184909840b1849174b79381939783b18391738073765387a18471b398917481939783917387a19840))).map Grid.toRows)
private def box27686_8_gram604_run64 : Option (Grid 12) := box27686_8_gram604_run64Rows.map Grid.ofRows
private theorem box27686_8_gram604_run64_eq : (box27686_8_gram604_run32.bind (run row27686Orientation.signs 32 0xb198b197b18491748193978391738073607287a1b7818471903184909840b1849174b79381939783b18391738073765387a18471b398917481939783917387a19840)) = box27686_8_gram604_run64 := by decide +kernel

private def box27686_8_gram604_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram604_run64.bind (run row27686Orientation.signs 1 0xb198))).map Grid.toRows)
private def box27686_8_gram604_run96 : Option (Grid 12) := box27686_8_gram604_run96Rows.map Grid.ofRows
private theorem box27686_8_gram604_run96_eq : (box27686_8_gram604_run64.bind (run row27686Orientation.signs 1 0xb198)) = box27686_8_gram604_run96 := by decide +kernel

private theorem box27686_8_gram604_run : box27686_8_gram603_left.bind (run row27686Orientation.signs 97 0xb198b197b18491748193978391738073607287a1b7818471903184909840b1849174b79381939783b18391738073765387a18471b398917481939783917387a198406320917481939783917387a184719174819397839173807387a19840917481939783917387a184a1917481939783917387a191748193978387a191748193978387a19840849381935341403184a0984084938473217380739143607287a154715371437140313270983043a78173a0738073a07287a175a1a471a37143717031) = box27686_8_gram604_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0xb198b197b18491748193978391738073607287a1b7818471903184909840b1849174b79381939783b18391738073765387a18471b398917481939783917387a198406320917481939783917387a184719174819397839173807387a19840917481939783917387a184a1917481939783917387a191748193978387a191748193978387a19840849381935341403184a0984084938473217380739143607287a154715371437140313270983043a78173a0738073a07287a175a1a471a37143717031 box27686_8_gram604_run0_eq (run_from_eq row27686Orientation.signs 32 33 0xb198b197b18491748193978391738073607287a1b7818471903184909840b1849174b79381939783b18391738073765387a18471b398917481939783917387a198406320917481939783917387a184719174819397839173807387a19840917481939783917387a184a1917481939783917387a191748193978387a1917481939783 box27686_8_gram604_run32_eq (run_from_eq row27686Orientation.signs 32 1 0xb198b197b18491748193978391738073607287a1b7818471903184909840b1849174b79381939783b18391738073765387a18471b398917481939783917387a19840 box27686_8_gram604_run64_eq (box27686_8_gram604_run96_eq)))

private def box27686_8_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram604_run96 0 0 1 10 (99956054524322) false).map Grid.toRows)
private def box27686_8_gram604_left : Option (Grid 12) := box27686_8_gram604_leftRows.map Grid.ofRows
private theorem box27686_8_gram604_left_eq : splitChild? row27686Orientation.signs box27686_8_gram604_run96 0 0 1 10 (99956054524322) false = box27686_8_gram604_left := by decide +kernel

private def box27686_8_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram604_run96 0 0 1 10 (99956054524322) true).map Grid.toRows)
private def box27686_8_gram604_right : Option (Grid 12) := box27686_8_gram604_rightRows.map Grid.ofRows
private theorem box27686_8_gram604_right_eq : splitChild? row27686Orientation.signs box27686_8_gram604_run96 0 0 1 10 (99956054524322) true = box27686_8_gram604_right := by decide +kernel

private def box27686_8_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram604_left.bind (run row27686Orientation.signs 28 0x7062765161a960a996b886a561a5a685a974a65386536352857153719731903198409174a98397838573527387a175a184a1a471a3716320))).map Grid.toRows)
private def box27686_8_gram605_run0 : Option (Grid 12) := box27686_8_gram605_run0Rows.map Grid.ofRows
private theorem box27686_8_gram605_run0_eq : (box27686_8_gram604_left.bind (run row27686Orientation.signs 28 0x7062765161a960a996b886a561a5a685a974a65386536352857153719731903198409174a98397838573527387a175a184a1a471a3716320)) = box27686_8_gram605_run0 := by decide +kernel

private theorem box27686_8_gram605_run : box27686_8_gram604_left.bind (run row27686Orientation.signs 28 0x7062765161a960a996b886a561a5a685a974a65386536352857153719731903198409174a98397838573527387a175a184a1a471a3716320) = box27686_8_gram605_run0 :=
  box27686_8_gram605_run0_eq

def box27686_8_gram605 : Tree 12 := .close 28 0x7062765161a960a996b886a561a5a685a974a65386536352857153719731903198409174a98397838573527387a175a184a1a471a3716320
private theorem box27686_8_gram605_checked : box27686_8_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram604_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram605_run (by decide +kernel)

private def box27686_8_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram604_right.bind (run row27686Orientation.signs 32 0x762176806180218086b961a960a996b882b661a5a685b265a974917496a397835273807360726352a63287a185715341973190318621984063b996b8b398b597b29752b686a561a5a685a9749174b2a3819397838273527391738073a65386537653635287a1ba81b78195718571847154715371954197319031403192a084909840b398b19843a7b597b184a97491748193a9839783a27352739173a073807387a175a154a1b781b4819571a4718471a371954197319031849098406320))).map Grid.toRows)
private def box27686_8_gram606_run0 : Option (Grid 12) := box27686_8_gram606_run0Rows.map Grid.ofRows
private theorem box27686_8_gram606_run0_eq : (box27686_8_gram604_right.bind (run row27686Orientation.signs 32 0x762176806180218086b961a960a996b882b661a5a685b265a974917496a397835273807360726352a63287a185715341973190318621984063b996b8b398b597b29752b686a561a5a685a9749174b2a3819397838273527391738073a65386537653635287a1ba81b78195718571847154715371954197319031403192a084909840b398b19843a7b597b184a97491748193a9839783a27352739173a073807387a175a154a1b781b4819571a4718471a371954197319031849098406320)) = box27686_8_gram606_run0 := by decide +kernel

private def box27686_8_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram606_run0.bind (run row27686Orientation.signs 32 0x762176806180218086b961a960a996b882b661a5a685b265a974917496a397835273807360726352a63287a185715341973190318621984063b996b8b398b597b29752b686a561a5a685a9749174b2a3819397838273527391738073a65386537653635287a1ba81b78195718571847154715371954197319031403192a0))).map Grid.toRows)
private def box27686_8_gram606_run32 : Option (Grid 12) := box27686_8_gram606_run32Rows.map Grid.ofRows
private theorem box27686_8_gram606_run32_eq : (box27686_8_gram606_run0.bind (run row27686Orientation.signs 32 0x762176806180218086b961a960a996b882b661a5a685b265a974917496a397835273807360726352a63287a185715341973190318621984063b996b8b398b597b29752b686a561a5a685a9749174b2a3819397838273527391738073a65386537653635287a1ba81b78195718571847154715371954197319031403192a0)) = box27686_8_gram606_run32 := by decide +kernel

private def box27686_8_gram606_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram606_run32.bind (run row27686Orientation.signs 31 0x762176806180218086b961a960a996b882b661a5a685b265a974917496a397835273807360726352a63287a185715341973190318621984063b996b8b398))).map Grid.toRows)
private def box27686_8_gram606_run64 : Option (Grid 12) := box27686_8_gram606_run64Rows.map Grid.ofRows
private theorem box27686_8_gram606_run64_eq : (box27686_8_gram606_run32.bind (run row27686Orientation.signs 31 0x762176806180218086b961a960a996b882b661a5a685b265a974917496a397835273807360726352a63287a185715341973190318621984063b996b8b398)) = box27686_8_gram606_run64 := by decide +kernel

private theorem box27686_8_gram606_run : box27686_8_gram604_right.bind (run row27686Orientation.signs 95 0x762176806180218086b961a960a996b882b661a5a685b265a974917496a397835273807360726352a63287a185715341973190318621984063b996b8b398b597b29752b686a561a5a685a9749174b2a3819397838273527391738073a65386537653635287a1ba81b78195718571847154715371954197319031403192a084909840b398b19843a7b597b184a97491748193a9839783a27352739173a073807387a175a154a1b781b4819571a4718471a371954197319031849098406320) = box27686_8_gram606_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x762176806180218086b961a960a996b882b661a5a685b265a974917496a397835273807360726352a63287a185715341973190318621984063b996b8b398b597b29752b686a561a5a685a9749174b2a3819397838273527391738073a65386537653635287a1ba81b78195718571847154715371954197319031403192a084909840b398b19843a7b597b184a97491748193a9839783a27352739173a073807387a175a154a1b781b4819571a4718471a371954197319031849098406320 box27686_8_gram606_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x762176806180218086b961a960a996b882b661a5a685b265a974917496a397835273807360726352a63287a185715341973190318621984063b996b8b398b597b29752b686a561a5a685a9749174b2a3819397838273527391738073a65386537653635287a1ba81b78195718571847154715371954197319031403192a0 box27686_8_gram606_run32_eq (box27686_8_gram606_run64_eq))

def box27686_8_gram606 : Tree 12 := .close 95 0x762176806180218086b961a960a996b882b661a5a685b265a974917496a397835273807360726352a63287a185715341973190318621984063b996b8b398b597b29752b686a561a5a685a9749174b2a3819397838273527391738073a65386537653635287a1ba81b78195718571847154715371954197319031403192a084909840b398b19843a7b597b184a97491748193a9839783a27352739173a073807387a175a154a1b781b4819571a4718471a371954197319031849098406320
private theorem box27686_8_gram606_checked : box27686_8_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram604_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram606_run (by decide +kernel)

def box27686_8_gram604 : Tree 12 := .split 97 0xb198b197b18491748193978391738073607287a1b7818471903184909840b1849174b79381939783b18391738073765387a18471b398917481939783917387a198406320917481939783917387a184719174819397839173807387a19840917481939783917387a184a1917481939783917387a191748193978387a191748193978387a19840849381935341403184a0984084938473217380739143607287a154715371437140313270983043a78173a0738073a07287a175a1a471a37143717031 1 10 (99956054524322) box27686_8_gram605 box27686_8_gram606
private theorem box27686_8_gram604_checked : box27686_8_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram603_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram604_run box27686_8_gram604_left_eq box27686_8_gram604_right_eq box27686_8_gram605_checked box27686_8_gram606_checked

private def box27686_8_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram603_right.bind (run row27686Orientation.signs 32 0x968098609640861086b996b898b664a5a6856175857380736072873276816081a6719671867185716471876182617621984096b884a7617587a186717621984061a5978382738173807387a1a62198402130321084a761a5a2738173807387a1a6212130321061a5a2738173a6537653635287a1213063203210527381739753607287a195412130321081737653914387a15371403121306320321043a781732173607287a175a1a4715471a37143717031))).map Grid.toRows)
private def box27686_8_gram607_run0 : Option (Grid 12) := box27686_8_gram607_run0Rows.map Grid.ofRows
private theorem box27686_8_gram607_run0_eq : (box27686_8_gram603_right.bind (run row27686Orientation.signs 32 0x968098609640861086b996b898b664a5a6856175857380736072873276816081a6719671867185716471876182617621984096b884a7617587a186717621984061a5978382738173807387a1a62198402130321084a761a5a2738173807387a1a6212130321061a5a2738173a6537653635287a1213063203210527381739753607287a195412130321081737653914387a15371403121306320321043a781732173607287a175a1a4715471a37143717031)) = box27686_8_gram607_run0 := by decide +kernel

private def box27686_8_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram607_run0.bind (run row27686Orientation.signs 32 0x968098609640861086b996b898b664a5a6856175857380736072873276816081a6719671867185716471876182617621984096b884a7617587a186717621984061a5978382738173807387a1a62198402130321084a761a5a2738173807387a1a6212130321061a5a2738173a65376536352))).map Grid.toRows)
private def box27686_8_gram607_run32 : Option (Grid 12) := box27686_8_gram607_run32Rows.map Grid.ofRows
private theorem box27686_8_gram607_run32_eq : (box27686_8_gram607_run0.bind (run row27686Orientation.signs 32 0x968098609640861086b996b898b664a5a6856175857380736072873276816081a6719671867185716471876182617621984096b884a7617587a186717621984061a5978382738173807387a1a62198402130321084a761a5a2738173807387a1a6212130321061a5a2738173a65376536352)) = box27686_8_gram607_run32 := by decide +kernel

private def box27686_8_gram607_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram607_run32.bind (run row27686Orientation.signs 25 0x968098609640861086b996b898b664a5a6856175857380736072873276816081a67196718671857164718761826176219840))).map Grid.toRows)
private def box27686_8_gram607_run64 : Option (Grid 12) := box27686_8_gram607_run64Rows.map Grid.ofRows
private theorem box27686_8_gram607_run64_eq : (box27686_8_gram607_run32.bind (run row27686Orientation.signs 25 0x968098609640861086b996b898b664a5a6856175857380736072873276816081a67196718671857164718761826176219840)) = box27686_8_gram607_run64 := by decide +kernel

private theorem box27686_8_gram607_run : box27686_8_gram603_right.bind (run row27686Orientation.signs 89 0x968098609640861086b996b898b664a5a6856175857380736072873276816081a6719671867185716471876182617621984096b884a7617587a186717621984061a5978382738173807387a1a62198402130321084a761a5a2738173807387a1a6212130321061a5a2738173a6537653635287a1213063203210527381739753607287a195412130321081737653914387a15371403121306320321043a781732173607287a175a1a4715471a37143717031) = box27686_8_gram607_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x968098609640861086b996b898b664a5a6856175857380736072873276816081a6719671867185716471876182617621984096b884a7617587a186717621984061a5978382738173807387a1a62198402130321084a761a5a2738173807387a1a6212130321061a5a2738173a6537653635287a1213063203210527381739753607287a195412130321081737653914387a15371403121306320321043a781732173607287a175a1a4715471a37143717031 box27686_8_gram607_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x968098609640861086b996b898b664a5a6856175857380736072873276816081a6719671867185716471876182617621984096b884a7617587a186717621984061a5978382738173807387a1a62198402130321084a761a5a2738173807387a1a6212130321061a5a2738173a65376536352 box27686_8_gram607_run32_eq (box27686_8_gram607_run64_eq))

def box27686_8_gram607 : Tree 12 := .close 89 0x968098609640861086b996b898b664a5a6856175857380736072873276816081a6719671867185716471876182617621984096b884a7617587a186717621984061a5978382738173807387a1a62198402130321084a761a5a2738173807387a1a6212130321061a5a2738173a6537653635287a1213063203210527381739753607287a195412130321081737653914387a15371403121306320321043a781732173607287a175a1a4715471a37143717031
private theorem box27686_8_gram607_checked : box27686_8_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram603_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram607_run (by decide +kernel)

def box27686_8_gram603 : Tree 12 := .split 1 0x9230 1 7 (-29626527727398) box27686_8_gram604 box27686_8_gram607
private theorem box27686_8_gram603_checked : box27686_8_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram599_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram603_run box27686_8_gram603_left_eq box27686_8_gram603_right_eq box27686_8_gram604_checked box27686_8_gram607_checked

def box27686_8_gram599 : Tree 12 := .split 2 0x75a154a1 3 7 (72908962913483) box27686_8_gram600 box27686_8_gram603
private theorem box27686_8_gram599_checked : box27686_8_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram589_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram599_run box27686_8_gram599_left_eq box27686_8_gram599_right_eq box27686_8_gram600_checked box27686_8_gram603_checked

def box27686_8_gram589 : Tree 12 := .split 10 0x3210217321303210217321303210217332102173 1 10 (88234466724835) box27686_8_gram590 box27686_8_gram599
theorem box27686_8_gram589_checked : box27686_8_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram583_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram589_run box27686_8_gram589_left_eq box27686_8_gram589_right_eq box27686_8_gram590_checked box27686_8_gram599_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
