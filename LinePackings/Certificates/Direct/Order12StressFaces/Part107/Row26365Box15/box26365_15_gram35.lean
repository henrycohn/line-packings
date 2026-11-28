module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

/-! # Gram checks for row 26365 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_15_gram35_run : box26365_15_gram23_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram23_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram23_right

private def box26365_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram23_right 0 0 2 9 (-175982141581470) false).map Grid.toRows)
private def box26365_15_gram35_left : Option (Grid 12) := box26365_15_gram35_leftRows.map Grid.ofRows
private theorem box26365_15_gram35_left_eq : splitChild? row26365Orientation.signs box26365_15_gram23_right 0 0 2 9 (-175982141581470) false = box26365_15_gram35_left := by decide +kernel

private def box26365_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram23_right 0 0 2 9 (-175982141581470) true).map Grid.toRows)
private def box26365_15_gram35_right : Option (Grid 12) := box26365_15_gram35_rightRows.map Grid.ofRows
private theorem box26365_15_gram35_right_eq : splitChild? row26365Orientation.signs box26365_15_gram23_right 0 0 2 9 (-175982141581470) true = box26365_15_gram35_right := by decide +kernel

private def box26365_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram35_left.bind (run row26365Orientation.signs 13 0xa186907263527042a821a297a1656394659352937492a7429642))).map Grid.toRows)
private def box26365_15_gram36_run0 : Option (Grid 12) := box26365_15_gram36_run0Rows.map Grid.ofRows
private theorem box26365_15_gram36_run0_eq : (box26365_15_gram35_left.bind (run row26365Orientation.signs 13 0xa186907263527042a821a297a1656394659352937492a7429642)) = box26365_15_gram36_run0 := by decide +kernel

private theorem box26365_15_gram36_run : box26365_15_gram35_left.bind (run row26365Orientation.signs 13 0xa186907263527042a821a297a1656394659352937492a7429642) = box26365_15_gram36_run0 :=
  box26365_15_gram36_run0_eq

private def box26365_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram36_run0 0 0 2 4 (-113552515855432) false).map Grid.toRows)
private def box26365_15_gram36_left : Option (Grid 12) := box26365_15_gram36_leftRows.map Grid.ofRows
private theorem box26365_15_gram36_left_eq : splitChild? row26365Orientation.signs box26365_15_gram36_run0 0 0 2 4 (-113552515855432) false = box26365_15_gram36_left := by decide +kernel

private def box26365_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram36_run0 0 0 2 4 (-113552515855432) true).map Grid.toRows)
private def box26365_15_gram36_right : Option (Grid 12) := box26365_15_gram36_rightRows.map Grid.ofRows
private theorem box26365_15_gram36_right_eq : splitChild? row26365Orientation.signs box26365_15_gram36_run0 0 0 2 4 (-113552515855432) true = box26365_15_gram36_right := by decide +kernel

private def box26365_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram36_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26365_15_gram37_run0 : Option (Grid 12) := box26365_15_gram37_run0Rows.map Grid.ofRows
private theorem box26365_15_gram37_run0_eq : (box26365_15_gram36_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_15_gram37_run0 := by decide +kernel

private theorem box26365_15_gram37_run : box26365_15_gram36_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_15_gram37_run0 :=
  box26365_15_gram37_run0_eq

private def box26365_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram37_run0 0 0 2 9 (-181601594259465) false).map Grid.toRows)
private def box26365_15_gram37_left : Option (Grid 12) := box26365_15_gram37_leftRows.map Grid.ofRows
private theorem box26365_15_gram37_left_eq : splitChild? row26365Orientation.signs box26365_15_gram37_run0 0 0 2 9 (-181601594259465) false = box26365_15_gram37_left := by decide +kernel

private def box26365_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram37_run0 0 0 2 9 (-181601594259465) true).map Grid.toRows)
private def box26365_15_gram37_right : Option (Grid 12) := box26365_15_gram37_rightRows.map Grid.ofRows
private theorem box26365_15_gram37_right_eq : splitChild? row26365Orientation.signs box26365_15_gram37_run0 0 0 2 9 (-181601594259465) true = box26365_15_gram37_right := by decide +kernel

private def box26365_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram37_left.bind (run row26365Orientation.signs 32 0xb6a8a861a821a297b287a165a74265a18761a261526185217196a186a1656194916265a19140a186a165619465939072916271427042a82163409140a276a1659165639460946593529376927492907296429042))).map Grid.toRows)
private def box26365_15_gram38_run0 : Option (Grid 12) := box26365_15_gram38_run0Rows.map Grid.ofRows
private theorem box26365_15_gram38_run0_eq : (box26365_15_gram37_left.bind (run row26365Orientation.signs 32 0xb6a8a861a821a297b287a165a74265a18761a261526185217196a186a1656194916265a19140a186a165619465939072916271427042a82163409140a276a1659165639460946593529376927492907296429042)) = box26365_15_gram38_run0 := by decide +kernel

private def box26365_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram38_run0.bind (run row26365Orientation.signs 10 0xb6a8a861a821a297b287a165a74265a18761a261))).map Grid.toRows)
private def box26365_15_gram38_run32 : Option (Grid 12) := box26365_15_gram38_run32Rows.map Grid.ofRows
private theorem box26365_15_gram38_run32_eq : (box26365_15_gram38_run0.bind (run row26365Orientation.signs 10 0xb6a8a861a821a297b287a165a74265a18761a261)) = box26365_15_gram38_run32 := by decide +kernel

private theorem box26365_15_gram38_run : box26365_15_gram37_left.bind (run row26365Orientation.signs 42 0xb6a8a861a821a297b287a165a74265a18761a261526185217196a186a1656194916265a19140a186a165619465939072916271427042a82163409140a276a1659165639460946593529376927492907296429042) = box26365_15_gram38_run32 :=
  run_from_eq row26365Orientation.signs 32 10 0xb6a8a861a821a297b287a165a74265a18761a261526185217196a186a1656194916265a19140a186a165619465939072916271427042a82163409140a276a1659165639460946593529376927492907296429042 box26365_15_gram38_run0_eq (box26365_15_gram38_run32_eq)

private def box26365_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram38_run32 0 0 2 4 (-117208994901896) false).map Grid.toRows)
private def box26365_15_gram38_left : Option (Grid 12) := box26365_15_gram38_leftRows.map Grid.ofRows
private theorem box26365_15_gram38_left_eq : splitChild? row26365Orientation.signs box26365_15_gram38_run32 0 0 2 4 (-117208994901896) false = box26365_15_gram38_left := by decide +kernel

private def box26365_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram38_run32 0 0 2 4 (-117208994901896) true).map Grid.toRows)
private def box26365_15_gram38_right : Option (Grid 12) := box26365_15_gram38_rightRows.map Grid.ofRows
private theorem box26365_15_gram38_right_eq : splitChild? row26365Orientation.signs box26365_15_gram38_run32 0 0 2 4 (-117208994901896) true = box26365_15_gram38_right := by decide +kernel

private def box26365_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram38_left.bind (run row26365Orientation.signs 32 0x71b881b771b6b1a5a165b58265a1b681b671b271876185ba71b8a186b1a5a1656194b182916265a18761b5618561b5217140b6a882b7b287b1a6a186b1a5a1656194b5a2916276427142704265a1a8618761a26191407140a297b2877196a186a165619487645293769274929162a74296427642714290427042843265a132402140))).map Grid.toRows)
private def box26365_15_gram39_run0 : Option (Grid 12) := box26365_15_gram39_run0Rows.map Grid.ofRows
private theorem box26365_15_gram39_run0_eq : (box26365_15_gram38_left.bind (run row26365Orientation.signs 32 0x71b881b771b6b1a5a165b58265a1b681b671b271876185ba71b8a186b1a5a1656194b182916265a18761b5618561b5217140b6a882b7b287b1a6a186b1a5a1656194b5a2916276427142704265a1a8618761a26191407140a297b2877196a186a165619487645293769274929162a74296427642714290427042843265a132402140)) = box26365_15_gram39_run0 := by decide +kernel

private def box26365_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram39_run0.bind (run row26365Orientation.signs 32 0x71b881b771b6b1a5a165b58265a1b681b671b271876185ba71b8a186b1a5a1656194b182916265a18761b5618561b5217140b6a882b7b287b1a6a186b1a5a1656194))).map Grid.toRows)
private def box26365_15_gram39_run32 : Option (Grid 12) := box26365_15_gram39_run32Rows.map Grid.ofRows
private theorem box26365_15_gram39_run32_eq : (box26365_15_gram39_run0.bind (run row26365Orientation.signs 32 0x71b881b771b6b1a5a165b58265a1b681b671b271876185ba71b8a186b1a5a1656194b182916265a18761b5618561b5217140b6a882b7b287b1a6a186b1a5a1656194)) = box26365_15_gram39_run32 := by decide +kernel

private def box26365_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram39_run32.bind (run row26365Orientation.signs 1 0x71b8))).map Grid.toRows)
private def box26365_15_gram39_run64 : Option (Grid 12) := box26365_15_gram39_run64Rows.map Grid.ofRows
private theorem box26365_15_gram39_run64_eq : (box26365_15_gram39_run32.bind (run row26365Orientation.signs 1 0x71b8)) = box26365_15_gram39_run64 := by decide +kernel

private theorem box26365_15_gram39_run : box26365_15_gram38_left.bind (run row26365Orientation.signs 65 0x71b881b771b6b1a5a165b58265a1b681b671b271876185ba71b8a186b1a5a1656194b182916265a18761b5618561b5217140b6a882b7b287b1a6a186b1a5a1656194b5a2916276427142704265a1a8618761a26191407140a297b2877196a186a165619487645293769274929162a74296427642714290427042843265a132402140) = box26365_15_gram39_run64 :=
  run_from_eq row26365Orientation.signs 32 33 0x71b881b771b6b1a5a165b58265a1b681b671b271876185ba71b8a186b1a5a1656194b182916265a18761b5618561b5217140b6a882b7b287b1a6a186b1a5a1656194b5a2916276427142704265a1a8618761a26191407140a297b2877196a186a165619487645293769274929162a74296427642714290427042843265a132402140 box26365_15_gram39_run0_eq (run_from_eq row26365Orientation.signs 32 1 0x71b881b771b6b1a5a165b58265a1b681b671b271876185ba71b8a186b1a5a1656194b182916265a18761b5618561b5217140b6a882b7b287b1a6a186b1a5a1656194 box26365_15_gram39_run32_eq (box26365_15_gram39_run64_eq))

def box26365_15_gram39 : Tree 12 := .close 65 0x71b881b771b6b1a5a165b58265a1b681b671b271876185ba71b8a186b1a5a1656194b182916265a18761b5618561b5217140b6a882b7b287b1a6a186b1a5a1656194b5a2916276427142704265a1a8618761a26191407140a297b2877196a186a165619487645293769274929162a74296427642714290427042843265a132402140
private theorem box26365_15_gram39_checked : box26365_15_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram39_run (by decide +kernel)

private def box26365_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram38_right.bind (run row26365Orientation.signs 32 0xb281b2717140214071b882b781b7b186b1a5a16571427042b53265a1b671b2718761526153213290216093407140b1a6a186b1a561946094b5a276927492916296427142904270426042))).map Grid.toRows)
private def box26365_15_gram40_run0 : Option (Grid 12) := box26365_15_gram40_run0Rows.map Grid.ofRows
private theorem box26365_15_gram40_run0_eq : (box26365_15_gram38_right.bind (run row26365Orientation.signs 32 0xb281b2717140214071b882b781b7b186b1a5a16571427042b53265a1b671b2718761526153213290216093407140b1a6a186b1a561946094b5a276927492916296427142904270426042)) = box26365_15_gram40_run0 := by decide +kernel

private def box26365_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram40_run0.bind (run row26365Orientation.signs 5 0xb281b2717140214071b8))).map Grid.toRows)
private def box26365_15_gram40_run32 : Option (Grid 12) := box26365_15_gram40_run32Rows.map Grid.ofRows
private theorem box26365_15_gram40_run32_eq : (box26365_15_gram40_run0.bind (run row26365Orientation.signs 5 0xb281b2717140214071b8)) = box26365_15_gram40_run32 := by decide +kernel

private theorem box26365_15_gram40_run : box26365_15_gram38_right.bind (run row26365Orientation.signs 37 0xb281b2717140214071b882b781b7b186b1a5a16571427042b53265a1b671b2718761526153213290216093407140b1a6a186b1a561946094b5a276927492916296427142904270426042) = box26365_15_gram40_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0xb281b2717140214071b882b781b7b186b1a5a16571427042b53265a1b671b2718761526153213290216093407140b1a6a186b1a561946094b5a276927492916296427142904270426042 box26365_15_gram40_run0_eq (box26365_15_gram40_run32_eq)

def box26365_15_gram40 : Tree 12 := .close 37 0xb281b2717140214071b882b781b7b186b1a5a16571427042b53265a1b671b2718761526153213290216093407140b1a6a186b1a561946094b5a276927492916296427142904270426042
private theorem box26365_15_gram40_checked : box26365_15_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram40_run (by decide +kernel)

def box26365_15_gram38 : Tree 12 := .split 42 0xb6a8a861a821a297b287a165a74265a18761a261526185217196a186a1656194916265a19140a186a165619465939072916271427042a82163409140a276a1659165639460946593529376927492907296429042 2 4 (-117208994901896) box26365_15_gram39 box26365_15_gram40
private theorem box26365_15_gram38_checked : box26365_15_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram38_run box26365_15_gram38_left_eq box26365_15_gram38_right_eq box26365_15_gram39_checked box26365_15_gram40_checked

private def box26365_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram37_right.bind (run row26365Orientation.signs 15 0xa18661949140a2979165659390727042a821852163945293749291629642))).map Grid.toRows)
private def box26365_15_gram41_run0 : Option (Grid 12) := box26365_15_gram41_run0Rows.map Grid.ofRows
private theorem box26365_15_gram41_run0_eq : (box26365_15_gram37_right.bind (run row26365Orientation.signs 15 0xa18661949140a2979165659390727042a821852163945293749291629642)) = box26365_15_gram41_run0 := by decide +kernel

private theorem box26365_15_gram41_run : box26365_15_gram37_right.bind (run row26365Orientation.signs 15 0xa18661949140a2979165659390727042a821852163945293749291629642) = box26365_15_gram41_run0 :=
  box26365_15_gram41_run0_eq

private def box26365_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram41_run0 0 0 2 4 (-117208994901896) false).map Grid.toRows)
private def box26365_15_gram41_left : Option (Grid 12) := box26365_15_gram41_leftRows.map Grid.ofRows
private theorem box26365_15_gram41_left_eq : splitChild? row26365Orientation.signs box26365_15_gram41_run0 0 0 2 4 (-117208994901896) false = box26365_15_gram41_left := by decide +kernel

private def box26365_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram41_run0 0 0 2 4 (-117208994901896) true).map Grid.toRows)
private def box26365_15_gram41_right : Option (Grid 12) := box26365_15_gram41_rightRows.map Grid.ofRows
private theorem box26365_15_gram41_right_eq : splitChild? row26365Orientation.signs box26365_15_gram41_run0 0 0 2 4 (-117208994901896) true = box26365_15_gram41_right := by decide +kernel

private def box26365_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram41_left.bind (run row26365Orientation.signs 32 0x6581856185bab582b53265a1a8618561532185ba82b7b287a16587b2b382b53265a1a861876182b7b287a186a16561948764529391627642714265a18761a821532191407140a2977196a186a16561945293769274929162a7429642714290427042843265a1a2618261a821532132402140))).map Grid.toRows)
private def box26365_15_gram42_run0 : Option (Grid 12) := box26365_15_gram42_run0Rows.map Grid.ofRows
private theorem box26365_15_gram42_run0_eq : (box26365_15_gram41_left.bind (run row26365Orientation.signs 32 0x6581856185bab582b53265a1a8618561532185ba82b7b287a16587b2b382b53265a1a861876182b7b287a186a16561948764529391627642714265a18761a821532191407140a2977196a186a16561945293769274929162a7429642714290427042843265a1a2618261a821532132402140)) = box26365_15_gram42_run0 := by decide +kernel

private def box26365_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram42_run0.bind (run row26365Orientation.signs 25 0x6581856185bab582b53265a1a8618561532185ba82b7b287a16587b2b382b53265a1a861876182b7b287a186a16561948764))).map Grid.toRows)
private def box26365_15_gram42_run32 : Option (Grid 12) := box26365_15_gram42_run32Rows.map Grid.ofRows
private theorem box26365_15_gram42_run32_eq : (box26365_15_gram42_run0.bind (run row26365Orientation.signs 25 0x6581856185bab582b53265a1a8618561532185ba82b7b287a16587b2b382b53265a1a861876182b7b287a186a16561948764)) = box26365_15_gram42_run32 := by decide +kernel

private theorem box26365_15_gram42_run : box26365_15_gram41_left.bind (run row26365Orientation.signs 57 0x6581856185bab582b53265a1a8618561532185ba82b7b287a16587b2b382b53265a1a861876182b7b287a186a16561948764529391627642714265a18761a821532191407140a2977196a186a16561945293769274929162a7429642714290427042843265a1a2618261a821532132402140) = box26365_15_gram42_run32 :=
  run_from_eq row26365Orientation.signs 32 25 0x6581856185bab582b53265a1a8618561532185ba82b7b287a16587b2b382b53265a1a861876182b7b287a186a16561948764529391627642714265a18761a821532191407140a2977196a186a16561945293769274929162a7429642714290427042843265a1a2618261a821532132402140 box26365_15_gram42_run0_eq (box26365_15_gram42_run32_eq)

def box26365_15_gram42 : Tree 12 := .close 57 0x6581856185bab582b53265a1a8618561532185ba82b7b287a16587b2b382b53265a1a861876182b7b287a186a16561948764529391627642714265a18761a821532191407140a2977196a186a16561945293769274929162a7429642714290427042843265a1a2618261a821532132402140
private theorem box26365_15_gram42_checked : box26365_15_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram42_run (by decide +kernel)

private def box26365_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram41_right.bind (run row26365Orientation.signs 32 0xb1a5a165b582b182b532813265a1b27182618521324071402140b1a681a6a186b1a5a1656194326471427042b53265a1a8215321329021609340634091406140b287a186a1657194619460948764b69276927492964290426042a821))).map Grid.toRows)
private def box26365_15_gram43_run0 : Option (Grid 12) := box26365_15_gram43_run0Rows.map Grid.ofRows
private theorem box26365_15_gram43_run0_eq : (box26365_15_gram41_right.bind (run row26365Orientation.signs 32 0xb1a5a165b582b182b532813265a1b27182618521324071402140b1a681a6a186b1a5a1656194326471427042b53265a1a8215321329021609340634091406140b287a186a1657194619460948764b69276927492964290426042a821)) = box26365_15_gram43_run0 := by decide +kernel

private def box26365_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram43_run0.bind (run row26365Orientation.signs 14 0xb1a5a165b582b182b532813265a1b27182618521324071402140b1a6))).map Grid.toRows)
private def box26365_15_gram43_run32 : Option (Grid 12) := box26365_15_gram43_run32Rows.map Grid.ofRows
private theorem box26365_15_gram43_run32_eq : (box26365_15_gram43_run0.bind (run row26365Orientation.signs 14 0xb1a5a165b582b182b532813265a1b27182618521324071402140b1a6)) = box26365_15_gram43_run32 := by decide +kernel

private theorem box26365_15_gram43_run : box26365_15_gram41_right.bind (run row26365Orientation.signs 46 0xb1a5a165b582b182b532813265a1b27182618521324071402140b1a681a6a186b1a5a1656194326471427042b53265a1a8215321329021609340634091406140b287a186a1657194619460948764b69276927492964290426042a821) = box26365_15_gram43_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0xb1a5a165b582b182b532813265a1b27182618521324071402140b1a681a6a186b1a5a1656194326471427042b53265a1a8215321329021609340634091406140b287a186a1657194619460948764b69276927492964290426042a821 box26365_15_gram43_run0_eq (box26365_15_gram43_run32_eq)

def box26365_15_gram43 : Tree 12 := .close 46 0xb1a5a165b582b182b532813265a1b27182618521324071402140b1a681a6a186b1a5a1656194326471427042b53265a1a8215321329021609340634091406140b287a186a1657194619460948764b69276927492964290426042a821
private theorem box26365_15_gram43_checked : box26365_15_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram43_run (by decide +kernel)

def box26365_15_gram41 : Tree 12 := .split 15 0xa18661949140a2979165659390727042a821852163945293749291629642 2 4 (-117208994901896) box26365_15_gram42 box26365_15_gram43
private theorem box26365_15_gram41_checked : box26365_15_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram41_run box26365_15_gram41_left_eq box26365_15_gram41_right_eq box26365_15_gram42_checked box26365_15_gram43_checked

def box26365_15_gram37 : Tree 12 := .split 2 0x32402140 2 9 (-181601594259465) box26365_15_gram38 box26365_15_gram41
private theorem box26365_15_gram37_checked : box26365_15_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram37_run box26365_15_gram37_left_eq box26365_15_gram37_right_eq box26365_15_gram38_checked box26365_15_gram41_checked

private def box26365_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram36_right.bind (run row26365Orientation.signs 32 0xb084b074b483b382b472b372b07284328032b28182613240b297b1a5a16561948143b5a2b972914265a152a1a2613241b9809860846073402140b287a186a165b0a46194219498648764a0646593b4838043b072764270426042a8218460934063409140a297a1659165639460947364a264659374927092a7429642764290426042a261))).map Grid.toRows)
private def box26365_15_gram44_run0 : Option (Grid 12) := box26365_15_gram44_run0Rows.map Grid.ofRows
private theorem box26365_15_gram44_run0_eq : (box26365_15_gram36_right.bind (run row26365Orientation.signs 32 0xb084b074b483b382b472b372b07284328032b28182613240b297b1a5a16561948143b5a2b972914265a152a1a2613241b9809860846073402140b287a186a165b0a46194219498648764a0646593b4838043b072764270426042a8218460934063409140a297a1659165639460947364a264659374927092a7429642764290426042a261)) = box26365_15_gram44_run0 := by decide +kernel

private def box26365_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram44_run0.bind (run row26365Orientation.signs 32 0xb084b074b483b382b472b372b07284328032b28182613240b297b1a5a16561948143b5a2b972914265a152a1a2613241b9809860846073402140b287a186a165b0a46194))).map Grid.toRows)
private def box26365_15_gram44_run32 : Option (Grid 12) := box26365_15_gram44_run32Rows.map Grid.ofRows
private theorem box26365_15_gram44_run32_eq : (box26365_15_gram44_run0.bind (run row26365Orientation.signs 32 0xb084b074b483b382b472b372b07284328032b28182613240b297b1a5a16561948143b5a2b972914265a152a1a2613241b9809860846073402140b287a186a165b0a46194)) = box26365_15_gram44_run32 := by decide +kernel

private def box26365_15_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram44_run32.bind (run row26365Orientation.signs 2 0xb084b074))).map Grid.toRows)
private def box26365_15_gram44_run64 : Option (Grid 12) := box26365_15_gram44_run64Rows.map Grid.ofRows
private theorem box26365_15_gram44_run64_eq : (box26365_15_gram44_run32.bind (run row26365Orientation.signs 2 0xb084b074)) = box26365_15_gram44_run64 := by decide +kernel

private theorem box26365_15_gram44_run : box26365_15_gram36_right.bind (run row26365Orientation.signs 66 0xb084b074b483b382b472b372b07284328032b28182613240b297b1a5a16561948143b5a2b972914265a152a1a2613241b9809860846073402140b287a186a165b0a46194219498648764a0646593b4838043b072764270426042a8218460934063409140a297a1659165639460947364a264659374927092a7429642764290426042a261) = box26365_15_gram44_run64 :=
  run_from_eq row26365Orientation.signs 32 34 0xb084b074b483b382b472b372b07284328032b28182613240b297b1a5a16561948143b5a2b972914265a152a1a2613241b9809860846073402140b287a186a165b0a46194219498648764a0646593b4838043b072764270426042a8218460934063409140a297a1659165639460947364a264659374927092a7429642764290426042a261 box26365_15_gram44_run0_eq (run_from_eq row26365Orientation.signs 32 2 0xb084b074b483b382b472b372b07284328032b28182613240b297b1a5a16561948143b5a2b972914265a152a1a2613241b9809860846073402140b287a186a165b0a46194 box26365_15_gram44_run32_eq (box26365_15_gram44_run64_eq))

def box26365_15_gram44 : Tree 12 := .close 66 0xb084b074b483b382b472b372b07284328032b28182613240b297b1a5a16561948143b5a2b972914265a152a1a2613241b9809860846073402140b287a186a165b0a46194219498648764a0646593b4838043b072764270426042a8218460934063409140a297a1659165639460947364a264659374927092a7429642764290426042a261
private theorem box26365_15_gram44_checked : box26365_15_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram44_run (by decide +kernel)

def box26365_15_gram36 : Tree 12 := .split 13 0xa186907263527042a821a297a1656394659352937492a7429642 2 4 (-113552515855432) box26365_15_gram37 box26365_15_gram44
private theorem box26365_15_gram36_checked : box26365_15_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram36_run box26365_15_gram36_left_eq box26365_15_gram36_right_eq box26365_15_gram37_checked box26365_15_gram44_checked

private def box26365_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram35_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_15_gram45_run0 : Option (Grid 12) := box26365_15_gram45_run0Rows.map Grid.ofRows
private theorem box26365_15_gram45_run0_eq : (box26365_15_gram35_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_15_gram45_run0 := by decide +kernel

private theorem box26365_15_gram45_run : box26365_15_gram35_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_15_gram45_run0 :=
  box26365_15_gram45_run0_eq

private def box26365_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram45_run0 0 0 2 4 (-113552515855432) false).map Grid.toRows)
private def box26365_15_gram45_left : Option (Grid 12) := box26365_15_gram45_leftRows.map Grid.ofRows
private theorem box26365_15_gram45_left_eq : splitChild? row26365Orientation.signs box26365_15_gram45_run0 0 0 2 4 (-113552515855432) false = box26365_15_gram45_left := by decide +kernel

private def box26365_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram45_run0 0 0 2 4 (-113552515855432) true).map Grid.toRows)
private def box26365_15_gram45_right : Option (Grid 12) := box26365_15_gram45_rightRows.map Grid.ofRows
private theorem box26365_15_gram45_right_eq : splitChild? row26365Orientation.signs box26365_15_gram45_run0 0 0 2 4 (-113552515855432) true = box26365_15_gram45_right := by decide +kernel

private def box26365_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram45_left.bind (run row26365Orientation.signs 3 0x843232402140))).map Grid.toRows)
private def box26365_15_gram46_run0 : Option (Grid 12) := box26365_15_gram46_run0Rows.map Grid.ofRows
private theorem box26365_15_gram46_run0_eq : (box26365_15_gram45_left.bind (run row26365Orientation.signs 3 0x843232402140)) = box26365_15_gram46_run0 := by decide +kernel

private theorem box26365_15_gram46_run : box26365_15_gram45_left.bind (run row26365Orientation.signs 3 0x843232402140) = box26365_15_gram46_run0 :=
  box26365_15_gram46_run0_eq

private def box26365_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram46_run0 0 0 2 9 (-170362688903475) false).map Grid.toRows)
private def box26365_15_gram46_left : Option (Grid 12) := box26365_15_gram46_leftRows.map Grid.ofRows
private theorem box26365_15_gram46_left_eq : splitChild? row26365Orientation.signs box26365_15_gram46_run0 0 0 2 9 (-170362688903475) false = box26365_15_gram46_left := by decide +kernel

private def box26365_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram46_run0 0 0 2 9 (-170362688903475) true).map Grid.toRows)
private def box26365_15_gram46_right : Option (Grid 12) := box26365_15_gram46_rightRows.map Grid.ofRows
private theorem box26365_15_gram46_right_eq : splitChild? row26365Orientation.signs box26365_15_gram46_run0 0 0 2 9 (-170362688903475) true = box26365_15_gram46_right := by decide +kernel

private def box26365_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram46_left.bind (run row26365Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26365_15_gram47_run0 : Option (Grid 12) := box26365_15_gram47_run0Rows.map Grid.ofRows
private theorem box26365_15_gram47_run0_eq : (box26365_15_gram46_left.bind (run row26365Orientation.signs 1 0x9072)) = box26365_15_gram47_run0 := by decide +kernel

private theorem box26365_15_gram47_run : box26365_15_gram46_left.bind (run row26365Orientation.signs 1 0x9072) = box26365_15_gram47_run0 :=
  box26365_15_gram47_run0_eq

private def box26365_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram47_run0 0 0 2 4 (-117208994901896) false).map Grid.toRows)
private def box26365_15_gram47_left : Option (Grid 12) := box26365_15_gram47_leftRows.map Grid.ofRows
private theorem box26365_15_gram47_left_eq : splitChild? row26365Orientation.signs box26365_15_gram47_run0 0 0 2 4 (-117208994901896) false = box26365_15_gram47_left := by decide +kernel

private def box26365_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram47_run0 0 0 2 4 (-117208994901896) true).map Grid.toRows)
private def box26365_15_gram47_right : Option (Grid 12) := box26365_15_gram47_rightRows.map Grid.ofRows
private theorem box26365_15_gram47_right_eq : splitChild? row26365Orientation.signs box26365_15_gram47_run0 0 0 2 4 (-117208994901896) true = box26365_15_gram47_right := by decide +kernel

private def box26365_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram47_left.bind (run row26365Orientation.signs 32 0xb472b462b681b281b671b471b27171b8b1a5b582b182b5328532b132b32185ba82b7b287b1a6b1a5a16587b2b692b382b972b53265a1a8618761a821532182b7a297b287a186a165619452939162a74265a18761a261532171407196a186619487649162764271427042a82191409130a297a16565935293749263929642904232402140))).map Grid.toRows)
private def box26365_15_gram48_run0 : Option (Grid 12) := box26365_15_gram48_run0Rows.map Grid.ofRows
private theorem box26365_15_gram48_run0_eq : (box26365_15_gram47_left.bind (run row26365Orientation.signs 32 0xb472b462b681b281b671b471b27171b8b1a5b582b182b5328532b132b32185ba82b7b287b1a6b1a5a16587b2b692b382b972b53265a1a8618761a821532182b7a297b287a186a165619452939162a74265a18761a261532171407196a186619487649162764271427042a82191409130a297a16565935293749263929642904232402140)) = box26365_15_gram48_run0 := by decide +kernel

private def box26365_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram48_run0.bind (run row26365Orientation.signs 32 0xb472b462b681b281b671b471b27171b8b1a5b582b182b5328532b132b32185ba82b7b287b1a6b1a5a16587b2b692b382b972b53265a1a8618761a821532182b7a297b287))).map Grid.toRows)
private def box26365_15_gram48_run32 : Option (Grid 12) := box26365_15_gram48_run32Rows.map Grid.ofRows
private theorem box26365_15_gram48_run32_eq : (box26365_15_gram48_run0.bind (run row26365Orientation.signs 32 0xb472b462b681b281b671b471b27171b8b1a5b582b182b5328532b132b32185ba82b7b287b1a6b1a5a16587b2b692b382b972b53265a1a8618761a821532182b7a297b287)) = box26365_15_gram48_run32 := by decide +kernel

private def box26365_15_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram48_run32.bind (run row26365Orientation.signs 2 0xb472b462))).map Grid.toRows)
private def box26365_15_gram48_run64 : Option (Grid 12) := box26365_15_gram48_run64Rows.map Grid.ofRows
private theorem box26365_15_gram48_run64_eq : (box26365_15_gram48_run32.bind (run row26365Orientation.signs 2 0xb472b462)) = box26365_15_gram48_run64 := by decide +kernel

private theorem box26365_15_gram48_run : box26365_15_gram47_left.bind (run row26365Orientation.signs 66 0xb472b462b681b281b671b471b27171b8b1a5b582b182b5328532b132b32185ba82b7b287b1a6b1a5a16587b2b692b382b972b53265a1a8618761a821532182b7a297b287a186a165619452939162a74265a18761a261532171407196a186619487649162764271427042a82191409130a297a16565935293749263929642904232402140) = box26365_15_gram48_run64 :=
  run_from_eq row26365Orientation.signs 32 34 0xb472b462b681b281b671b471b27171b8b1a5b582b182b5328532b132b32185ba82b7b287b1a6b1a5a16587b2b692b382b972b53265a1a8618761a821532182b7a297b287a186a165619452939162a74265a18761a261532171407196a186619487649162764271427042a82191409130a297a16565935293749263929642904232402140 box26365_15_gram48_run0_eq (run_from_eq row26365Orientation.signs 32 2 0xb472b462b681b281b671b471b27171b8b1a5b582b182b5328532b132b32185ba82b7b287b1a6b1a5a16587b2b692b382b972b53265a1a8618761a821532182b7a297b287 box26365_15_gram48_run32_eq (box26365_15_gram48_run64_eq))

def box26365_15_gram48 : Tree 12 := .close 66 0xb472b462b681b281b671b471b27171b8b1a5b582b182b5328532b132b32185ba82b7b287b1a6b1a5a16587b2b692b382b972b53265a1a8618761a821532182b7a297b287a186a165619452939162a74265a18761a261532171407196a186619487649162764271427042a82191409130a297a16565935293749263929642904232402140
private theorem box26365_15_gram48_checked : box26365_15_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram48_run (by decide +kernel)

private def box26365_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram47_right.bind (run row26365Orientation.signs 23 0x61a565935321634021406310a1866194219452936042a8213290934091409130a297a16560946593a74296429042))).map Grid.toRows)
private def box26365_15_gram49_run0 : Option (Grid 12) := box26365_15_gram49_run0Rows.map Grid.ofRows
private theorem box26365_15_gram49_run0_eq : (box26365_15_gram47_right.bind (run row26365Orientation.signs 23 0x61a565935321634021406310a1866194219452936042a8213290934091409130a297a16560946593a74296429042)) = box26365_15_gram49_run0 := by decide +kernel

private theorem box26365_15_gram49_run : box26365_15_gram47_right.bind (run row26365Orientation.signs 23 0x61a565935321634021406310a1866194219452936042a8213290934091409130a297a16560946593a74296429042) = box26365_15_gram49_run0 :=
  box26365_15_gram49_run0_eq

def box26365_15_gram49 : Tree 12 := .close 23 0x61a565935321634021406310a1866194219452936042a8213290934091409130a297a16560946593a74296429042
private theorem box26365_15_gram49_checked : box26365_15_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram49_run (by decide +kernel)

def box26365_15_gram47 : Tree 12 := .split 1 0x9072 2 4 (-117208994901896) box26365_15_gram48 box26365_15_gram49
private theorem box26365_15_gram47_checked : box26365_15_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram47_run box26365_15_gram47_left_eq box26365_15_gram47_right_eq box26365_15_gram48_checked box26365_15_gram49_checked

private def box26365_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram46_right.bind (run row26365Orientation.signs 3 0x532152939072))).map Grid.toRows)
private def box26365_15_gram50_run0 : Option (Grid 12) := box26365_15_gram50_run0Rows.map Grid.ofRows
private theorem box26365_15_gram50_run0_eq : (box26365_15_gram46_right.bind (run row26365Orientation.signs 3 0x532152939072)) = box26365_15_gram50_run0 := by decide +kernel

private theorem box26365_15_gram50_run : box26365_15_gram46_right.bind (run row26365Orientation.signs 3 0x532152939072) = box26365_15_gram50_run0 :=
  box26365_15_gram50_run0_eq

private def box26365_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram50_run0 0 0 2 4 (-117208994901896) false).map Grid.toRows)
private def box26365_15_gram50_left : Option (Grid 12) := box26365_15_gram50_leftRows.map Grid.ofRows
private theorem box26365_15_gram50_left_eq : splitChild? row26365Orientation.signs box26365_15_gram50_run0 0 0 2 4 (-117208994901896) false = box26365_15_gram50_left := by decide +kernel

private def box26365_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram50_run0 0 0 2 4 (-117208994901896) true).map Grid.toRows)
private def box26365_15_gram50_right : Option (Grid 12) := box26365_15_gram50_rightRows.map Grid.ofRows
private theorem box26365_15_gram50_right_eq : splitChild? row26365Orientation.signs box26365_15_gram50_run0 0 0 2 4 (-117208994901896) true = box26365_15_gram50_right := by decide +kernel

private def box26365_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram50_left.bind (run row26365Orientation.signs 32 0x74b6b486b472b681b281b671b271b1a6b1a5a165b582b532853265a1b681b32185bab287b1a6b1a5a165529387b2b692b382b972b53265a1a821b3215321a297b287b1a6b1a5a165529387b2b692b382a742b53265a1a26182b7b287a18687b2b3828761a821532182b7a297b287a16561945293916287615321714071946194876465935293764271427042914074926392916296429042913232402140))).map Grid.toRows)
private def box26365_15_gram51_run0 : Option (Grid 12) := box26365_15_gram51_run0Rows.map Grid.ofRows
private theorem box26365_15_gram51_run0_eq : (box26365_15_gram50_left.bind (run row26365Orientation.signs 32 0x74b6b486b472b681b281b671b271b1a6b1a5a165b582b532853265a1b681b32185bab287b1a6b1a5a165529387b2b692b382b972b53265a1a821b3215321a297b287b1a6b1a5a165529387b2b692b382a742b53265a1a26182b7b287a18687b2b3828761a821532182b7a297b287a16561945293916287615321714071946194876465935293764271427042914074926392916296429042913232402140)) = box26365_15_gram51_run0 := by decide +kernel

private def box26365_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram51_run0.bind (run row26365Orientation.signs 32 0x74b6b486b472b681b281b671b271b1a6b1a5a165b582b532853265a1b681b32185bab287b1a6b1a5a165529387b2b692b382b972b53265a1a821b3215321a297b287b1a6b1a5a165529387b2b692b382a742b53265a1a26182b7b287a186))).map Grid.toRows)
private def box26365_15_gram51_run32 : Option (Grid 12) := box26365_15_gram51_run32Rows.map Grid.ofRows
private theorem box26365_15_gram51_run32_eq : (box26365_15_gram51_run0.bind (run row26365Orientation.signs 32 0x74b6b486b472b681b281b671b271b1a6b1a5a165b582b532853265a1b681b32185bab287b1a6b1a5a165529387b2b692b382b972b53265a1a821b3215321a297b287b1a6b1a5a165529387b2b692b382a742b53265a1a26182b7b287a186)) = box26365_15_gram51_run32 := by decide +kernel

private def box26365_15_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram51_run32.bind (run row26365Orientation.signs 15 0x74b6b486b472b681b281b671b271b1a6b1a5a165b582b532853265a1b681))).map Grid.toRows)
private def box26365_15_gram51_run64 : Option (Grid 12) := box26365_15_gram51_run64Rows.map Grid.ofRows
private theorem box26365_15_gram51_run64_eq : (box26365_15_gram51_run32.bind (run row26365Orientation.signs 15 0x74b6b486b472b681b281b671b271b1a6b1a5a165b582b532853265a1b681)) = box26365_15_gram51_run64 := by decide +kernel

private theorem box26365_15_gram51_run : box26365_15_gram50_left.bind (run row26365Orientation.signs 79 0x74b6b486b472b681b281b671b271b1a6b1a5a165b582b532853265a1b681b32185bab287b1a6b1a5a165529387b2b692b382b972b53265a1a821b3215321a297b287b1a6b1a5a165529387b2b692b382a742b53265a1a26182b7b287a18687b2b3828761a821532182b7a297b287a16561945293916287615321714071946194876465935293764271427042914074926392916296429042913232402140) = box26365_15_gram51_run64 :=
  run_from_eq row26365Orientation.signs 32 47 0x74b6b486b472b681b281b671b271b1a6b1a5a165b582b532853265a1b681b32185bab287b1a6b1a5a165529387b2b692b382b972b53265a1a821b3215321a297b287b1a6b1a5a165529387b2b692b382a742b53265a1a26182b7b287a18687b2b3828761a821532182b7a297b287a16561945293916287615321714071946194876465935293764271427042914074926392916296429042913232402140 box26365_15_gram51_run0_eq (run_from_eq row26365Orientation.signs 32 15 0x74b6b486b472b681b281b671b271b1a6b1a5a165b582b532853265a1b681b32185bab287b1a6b1a5a165529387b2b692b382b972b53265a1a821b3215321a297b287b1a6b1a5a165529387b2b692b382a742b53265a1a26182b7b287a186 box26365_15_gram51_run32_eq (box26365_15_gram51_run64_eq))

def box26365_15_gram51 : Tree 12 := .close 79 0x74b6b486b472b681b281b671b271b1a6b1a5a165b582b532853265a1b681b32185bab287b1a6b1a5a165529387b2b692b382b972b53265a1a821b3215321a297b287b1a6b1a5a165529387b2b692b382a742b53265a1a26182b7b287a18687b2b3828761a821532182b7a297b287a16561945293916287615321714071946194876465935293764271427042914074926392916296429042913232402140
private theorem box26365_15_gram51_checked : box26365_15_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram51_run (by decide +kernel)

private def box26365_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram50_right.bind (run row26365Orientation.signs 11 0x7142704291409130a297a16565937492964290426042))).map Grid.toRows)
private def box26365_15_gram52_run0 : Option (Grid 12) := box26365_15_gram52_run0Rows.map Grid.ofRows
private theorem box26365_15_gram52_run0_eq : (box26365_15_gram50_right.bind (run row26365Orientation.signs 11 0x7142704291409130a297a16565937492964290426042)) = box26365_15_gram52_run0 := by decide +kernel

private theorem box26365_15_gram52_run : box26365_15_gram50_right.bind (run row26365Orientation.signs 11 0x7142704291409130a297a16565937492964290426042) = box26365_15_gram52_run0 :=
  box26365_15_gram52_run0_eq

private def box26365_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram52_run0 0 0 2 9 (-167552962564478) false).map Grid.toRows)
private def box26365_15_gram52_left : Option (Grid 12) := box26365_15_gram52_leftRows.map Grid.ofRows
private theorem box26365_15_gram52_left_eq : splitChild? row26365Orientation.signs box26365_15_gram52_run0 0 0 2 9 (-167552962564478) false = box26365_15_gram52_left := by decide +kernel

private def box26365_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram52_run0 0 0 2 9 (-167552962564478) true).map Grid.toRows)
private def box26365_15_gram52_right : Option (Grid 12) := box26365_15_gram52_rightRows.map Grid.ofRows
private theorem box26365_15_gram52_right_eq : splitChild? row26365Orientation.signs box26365_15_gram52_run0 0 0 2 9 (-167552962564478) true = box26365_15_gram52_right := by decide +kernel

private def box26365_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram52_left.bind (run row26365Orientation.signs 32 0xb172b132b281b271b3213240214082b7b387b287b1a681a6a186b1a5a16561748764736465937142b532876153213290846021609340634071406140b287a18671946194609487645293b6927692749263927092916296429042a821))).map Grid.toRows)
private def box26365_15_gram53_run0 : Option (Grid 12) := box26365_15_gram53_run0Rows.map Grid.ofRows
private theorem box26365_15_gram53_run0_eq : (box26365_15_gram52_left.bind (run row26365Orientation.signs 32 0xb172b132b281b271b3213240214082b7b387b287b1a681a6a186b1a5a16561748764736465937142b532876153213290846021609340634071406140b287a18671946194609487645293b6927692749263927092916296429042a821)) = box26365_15_gram53_run0 := by decide +kernel

private def box26365_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram53_run0.bind (run row26365Orientation.signs 14 0xb172b132b281b271b3213240214082b7b387b287b1a681a6a186b1a5))).map Grid.toRows)
private def box26365_15_gram53_run32 : Option (Grid 12) := box26365_15_gram53_run32Rows.map Grid.ofRows
private theorem box26365_15_gram53_run32_eq : (box26365_15_gram53_run0.bind (run row26365Orientation.signs 14 0xb172b132b281b271b3213240214082b7b387b287b1a681a6a186b1a5)) = box26365_15_gram53_run32 := by decide +kernel

private theorem box26365_15_gram53_run : box26365_15_gram52_left.bind (run row26365Orientation.signs 46 0xb172b132b281b271b3213240214082b7b387b287b1a681a6a186b1a5a16561748764736465937142b532876153213290846021609340634071406140b287a18671946194609487645293b6927692749263927092916296429042a821) = box26365_15_gram53_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0xb172b132b281b271b3213240214082b7b387b287b1a681a6a186b1a5a16561748764736465937142b532876153213290846021609340634071406140b287a18671946194609487645293b6927692749263927092916296429042a821 box26365_15_gram53_run0_eq (box26365_15_gram53_run32_eq)

def box26365_15_gram53 : Tree 12 := .close 46 0xb172b132b281b271b3213240214082b7b387b287b1a681a6a186b1a5a16561748764736465937142b532876153213290846021609340634071406140b287a18671946194609487645293b6927692749263927092916296429042a821
private theorem box26365_15_gram53_checked : box26365_15_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram53_run (by decide +kernel)

private def box26365_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram52_right.bind (run row26365Orientation.signs 30 0xa261a2512140a18661a5a16565935293532132902160934063406140a18660946174529371429042a821532171406394719452937692749290729642))).map Grid.toRows)
private def box26365_15_gram54_run0 : Option (Grid 12) := box26365_15_gram54_run0Rows.map Grid.ofRows
private theorem box26365_15_gram54_run0_eq : (box26365_15_gram52_right.bind (run row26365Orientation.signs 30 0xa261a2512140a18661a5a16565935293532132902160934063406140a18660946174529371429042a821532171406394719452937692749290729642)) = box26365_15_gram54_run0 := by decide +kernel

private theorem box26365_15_gram54_run : box26365_15_gram52_right.bind (run row26365Orientation.signs 30 0xa261a2512140a18661a5a16565935293532132902160934063406140a18660946174529371429042a821532171406394719452937692749290729642) = box26365_15_gram54_run0 :=
  box26365_15_gram54_run0_eq

def box26365_15_gram54 : Tree 12 := .close 30 0xa261a2512140a18661a5a16565935293532132902160934063406140a18660946174529371429042a821532171406394719452937692749290729642
private theorem box26365_15_gram54_checked : box26365_15_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram54_run (by decide +kernel)

def box26365_15_gram52 : Tree 12 := .split 11 0x7142704291409130a297a16565937492964290426042 2 9 (-167552962564478) box26365_15_gram53 box26365_15_gram54
private theorem box26365_15_gram52_checked : box26365_15_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram52_run box26365_15_gram52_left_eq box26365_15_gram52_right_eq box26365_15_gram53_checked box26365_15_gram54_checked

def box26365_15_gram50 : Tree 12 := .split 3 0x532152939072 2 4 (-117208994901896) box26365_15_gram51 box26365_15_gram52
private theorem box26365_15_gram50_checked : box26365_15_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram50_run box26365_15_gram50_left_eq box26365_15_gram50_right_eq box26365_15_gram51_checked box26365_15_gram52_checked

def box26365_15_gram46 : Tree 12 := .split 3 0x843232402140 2 9 (-170362688903475) box26365_15_gram47 box26365_15_gram50
private theorem box26365_15_gram46_checked : box26365_15_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram46_run box26365_15_gram46_left_eq box26365_15_gram46_right_eq box26365_15_gram47_checked box26365_15_gram50_checked

private def box26365_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram45_right.bind (run row26365Orientation.signs 1 0x6340))).map Grid.toRows)
private def box26365_15_gram55_run0 : Option (Grid 12) := box26365_15_gram55_run0Rows.map Grid.ofRows
private theorem box26365_15_gram55_run0_eq : (box26365_15_gram45_right.bind (run row26365Orientation.signs 1 0x6340)) = box26365_15_gram55_run0 := by decide +kernel

private theorem box26365_15_gram55_run : box26365_15_gram45_right.bind (run row26365Orientation.signs 1 0x6340) = box26365_15_gram55_run0 :=
  box26365_15_gram55_run0_eq

private def box26365_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram55_run0 0 0 2 9 (-170362688903475) false).map Grid.toRows)
private def box26365_15_gram55_left : Option (Grid 12) := box26365_15_gram55_leftRows.map Grid.ofRows
private theorem box26365_15_gram55_left_eq : splitChild? row26365Orientation.signs box26365_15_gram55_run0 0 0 2 9 (-170362688903475) false = box26365_15_gram55_left := by decide +kernel

private def box26365_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram55_run0 0 0 2 9 (-170362688903475) true).map Grid.toRows)
private def box26365_15_gram55_right : Option (Grid 12) := box26365_15_gram55_rightRows.map Grid.ofRows
private theorem box26365_15_gram55_right_eq : splitChild? row26365Orientation.signs box26365_15_gram55_run0 0 0 2 9 (-170362688903475) true = box26365_15_gram55_right := by decide +kernel

private def box26365_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram55_left.bind (run row26365Orientation.signs 32 0x71b881b7b187b1a5a165b1827142b53265a152a18761a261826132418721532171402140b287b1a6a186a16561942194876465935293b692b38271427042a8213290846093406340914091307120a297a16563946094a764659376927492709296429042))).map Grid.toRows)
private def box26365_15_gram56_run0 : Option (Grid 12) := box26365_15_gram56_run0Rows.map Grid.ofRows
private theorem box26365_15_gram56_run0_eq : (box26365_15_gram55_left.bind (run row26365Orientation.signs 32 0x71b881b7b187b1a5a165b1827142b53265a152a18761a261826132418721532171402140b287b1a6a186a16561942194876465935293b692b38271427042a8213290846093406340914091307120a297a16563946094a764659376927492709296429042)) = box26365_15_gram56_run0 := by decide +kernel

private def box26365_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram56_run0.bind (run row26365Orientation.signs 18 0x71b881b7b187b1a5a165b1827142b53265a152a18761a261826132418721532171402140))).map Grid.toRows)
private def box26365_15_gram56_run32 : Option (Grid 12) := box26365_15_gram56_run32Rows.map Grid.ofRows
private theorem box26365_15_gram56_run32_eq : (box26365_15_gram56_run0.bind (run row26365Orientation.signs 18 0x71b881b7b187b1a5a165b1827142b53265a152a18761a261826132418721532171402140)) = box26365_15_gram56_run32 := by decide +kernel

private theorem box26365_15_gram56_run : box26365_15_gram55_left.bind (run row26365Orientation.signs 50 0x71b881b7b187b1a5a165b1827142b53265a152a18761a261826132418721532171402140b287b1a6a186a16561942194876465935293b692b38271427042a8213290846093406340914091307120a297a16563946094a764659376927492709296429042) = box26365_15_gram56_run32 :=
  run_from_eq row26365Orientation.signs 32 18 0x71b881b7b187b1a5a165b1827142b53265a152a18761a261826132418721532171402140b287b1a6a186a16561942194876465935293b692b38271427042a8213290846093406340914091307120a297a16563946094a764659376927492709296429042 box26365_15_gram56_run0_eq (box26365_15_gram56_run32_eq)

def box26365_15_gram56 : Tree 12 := .close 50 0x71b881b7b187b1a5a165b1827142b53265a152a18761a261826132418721532171402140b287b1a6a186a16561942194876465935293b692b38271427042a8213290846093406340914091307120a297a16563946094a764659376927492709296429042
private theorem box26365_15_gram56_checked : box26365_15_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram56_run (by decide +kernel)

private def box26365_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram55_right.bind (run row26365Orientation.signs 32 0x71b881b7b187b1a5a165b1827142b53265a152a18761a261826187215321324071402140b287b1a6a186a16561942194876465935293714270428761a821329093409140714091307120a297a1656593b69276927492709296429042))).map Grid.toRows)
private def box26365_15_gram57_run0 : Option (Grid 12) := box26365_15_gram57_run0Rows.map Grid.ofRows
private theorem box26365_15_gram57_run0_eq : (box26365_15_gram55_right.bind (run row26365Orientation.signs 32 0x71b881b7b187b1a5a165b1827142b53265a152a18761a261826187215321324071402140b287b1a6a186a16561942194876465935293714270428761a821329093409140714091307120a297a1656593b69276927492709296429042)) = box26365_15_gram57_run0 := by decide +kernel

private def box26365_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram57_run0.bind (run row26365Orientation.signs 14 0x71b881b7b187b1a5a165b1827142b53265a152a18761a26182618721))).map Grid.toRows)
private def box26365_15_gram57_run32 : Option (Grid 12) := box26365_15_gram57_run32Rows.map Grid.ofRows
private theorem box26365_15_gram57_run32_eq : (box26365_15_gram57_run0.bind (run row26365Orientation.signs 14 0x71b881b7b187b1a5a165b1827142b53265a152a18761a26182618721)) = box26365_15_gram57_run32 := by decide +kernel

private theorem box26365_15_gram57_run : box26365_15_gram55_right.bind (run row26365Orientation.signs 46 0x71b881b7b187b1a5a165b1827142b53265a152a18761a261826187215321324071402140b287b1a6a186a16561942194876465935293714270428761a821329093409140714091307120a297a1656593b69276927492709296429042) = box26365_15_gram57_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0x71b881b7b187b1a5a165b1827142b53265a152a18761a261826187215321324071402140b287b1a6a186a16561942194876465935293714270428761a821329093409140714091307120a297a1656593b69276927492709296429042 box26365_15_gram57_run0_eq (box26365_15_gram57_run32_eq)

def box26365_15_gram57 : Tree 12 := .close 46 0x71b881b7b187b1a5a165b1827142b53265a152a18761a261826187215321324071402140b287b1a6a186a16561942194876465935293714270428761a821329093409140714091307120a297a1656593b69276927492709296429042
private theorem box26365_15_gram57_checked : box26365_15_gram57.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram57_run (by decide +kernel)

def box26365_15_gram55 : Tree 12 := .split 1 0x6340 2 9 (-170362688903475) box26365_15_gram56 box26365_15_gram57
private theorem box26365_15_gram55_checked : box26365_15_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram55_run box26365_15_gram55_left_eq box26365_15_gram55_right_eq box26365_15_gram56_checked box26365_15_gram57_checked

def box26365_15_gram45 : Tree 12 := .split 3 0x907270427492 2 4 (-113552515855432) box26365_15_gram46 box26365_15_gram55
private theorem box26365_15_gram45_checked : box26365_15_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram45_run box26365_15_gram45_left_eq box26365_15_gram45_right_eq box26365_15_gram46_checked box26365_15_gram55_checked

def box26365_15_gram35 : Tree 12 := .split 0 0x0 2 9 (-175982141581470) box26365_15_gram36 box26365_15_gram45
theorem box26365_15_gram35_checked : box26365_15_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram35_run box26365_15_gram35_left_eq box26365_15_gram35_right_eq box26365_15_gram36_checked box26365_15_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
