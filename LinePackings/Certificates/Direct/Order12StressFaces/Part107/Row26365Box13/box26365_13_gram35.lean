module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

/-! # Gram checks for row 26365 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_13_gram35_run : box26365_13_gram23_right.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram23_right :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram23_right

private def box26365_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram23_right 0 0 2 9 (-174970418260590) false).map Grid.toRows)
private def box26365_13_gram35_left : Option (Grid 12) := box26365_13_gram35_leftRows.map Grid.ofRows
private theorem box26365_13_gram35_left_eq : splitChild? row26365Orientation.signs box26365_13_gram23_right 0 0 2 9 (-174970418260590) false = box26365_13_gram35_left := by decide +kernel

private def box26365_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram23_right 0 0 2 9 (-174970418260590) true).map Grid.toRows)
private def box26365_13_gram35_right : Option (Grid 12) := box26365_13_gram35_rightRows.map Grid.ofRows
private theorem box26365_13_gram35_right_eq : splitChild? row26365Orientation.signs box26365_13_gram23_right 0 0 2 9 (-174970418260590) true = box26365_13_gram35_right := by decide +kernel

private def box26365_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram35_left.bind (run row26365Orientation.signs 5 0x90726352704252937492))).map Grid.toRows)
private def box26365_13_gram36_run0 : Option (Grid 12) := box26365_13_gram36_run0Rows.map Grid.ofRows
private theorem box26365_13_gram36_run0_eq : (box26365_13_gram35_left.bind (run row26365Orientation.signs 5 0x90726352704252937492)) = box26365_13_gram36_run0 := by decide +kernel

private theorem box26365_13_gram36_run : box26365_13_gram35_left.bind (run row26365Orientation.signs 5 0x90726352704252937492) = box26365_13_gram36_run0 :=
  box26365_13_gram36_run0_eq

private def box26365_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram36_run0 0 0 2 4 (-114718709138019) false).map Grid.toRows)
private def box26365_13_gram36_left : Option (Grid 12) := box26365_13_gram36_leftRows.map Grid.ofRows
private theorem box26365_13_gram36_left_eq : splitChild? row26365Orientation.signs box26365_13_gram36_run0 0 0 2 4 (-114718709138019) false = box26365_13_gram36_left := by decide +kernel

private def box26365_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram36_run0 0 0 2 4 (-114718709138019) true).map Grid.toRows)
private def box26365_13_gram36_right : Option (Grid 12) := box26365_13_gram36_rightRows.map Grid.ofRows
private theorem box26365_13_gram36_right_eq : splitChild? row26365Orientation.signs box26365_13_gram36_run0 0 0 2 4 (-114718709138019) true = box26365_13_gram36_right := by decide +kernel

private def box26365_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram36_left.bind (run row26365Orientation.signs 2 0x90423240))).map Grid.toRows)
private def box26365_13_gram37_run0 : Option (Grid 12) := box26365_13_gram37_run0Rows.map Grid.ofRows
private theorem box26365_13_gram37_run0_eq : (box26365_13_gram36_left.bind (run row26365Orientation.signs 2 0x90423240)) = box26365_13_gram37_run0 := by decide +kernel

private theorem box26365_13_gram37_run : box26365_13_gram36_left.bind (run row26365Orientation.signs 2 0x90423240) = box26365_13_gram37_run0 :=
  box26365_13_gram37_run0_eq

private def box26365_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram37_run0 0 0 2 9 (-180635346189754) false).map Grid.toRows)
private def box26365_13_gram37_left : Option (Grid 12) := box26365_13_gram37_leftRows.map Grid.ofRows
private theorem box26365_13_gram37_left_eq : splitChild? row26365Orientation.signs box26365_13_gram37_run0 0 0 2 9 (-180635346189754) false = box26365_13_gram37_left := by decide +kernel

private def box26365_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram37_run0 0 0 2 9 (-180635346189754) true).map Grid.toRows)
private def box26365_13_gram37_right : Option (Grid 12) := box26365_13_gram37_rightRows.map Grid.ofRows
private theorem box26365_13_gram37_right_eq : splitChild? row26365Orientation.signs box26365_13_gram37_run0 0 0 2 9 (-180635346189754) true = box26365_13_gram37_right := by decide +kernel

private def box26365_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram37_left.bind (run row26365Orientation.signs 32 0xb287a16587b265a1b287a186a165619487b2a821a297b2879162a74265a18761a261a186a1657194619465937142a821634091409130a276a1656394609465935293769274929072916296429042a261))).map Grid.toRows)
private def box26365_13_gram38_run0 : Option (Grid 12) := box26365_13_gram38_run0Rows.map Grid.ofRows
private theorem box26365_13_gram38_run0_eq : (box26365_13_gram37_left.bind (run row26365Orientation.signs 32 0xb287a16587b265a1b287a186a165619487b2a821a297b2879162a74265a18761a261a186a1657194619465937142a821634091409130a276a1656394609465935293769274929072916296429042a261)) = box26365_13_gram38_run0 := by decide +kernel

private def box26365_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram38_run0.bind (run row26365Orientation.signs 8 0xb287a16587b265a1b287a186a1656194))).map Grid.toRows)
private def box26365_13_gram38_run32 : Option (Grid 12) := box26365_13_gram38_run32Rows.map Grid.ofRows
private theorem box26365_13_gram38_run32_eq : (box26365_13_gram38_run0.bind (run row26365Orientation.signs 8 0xb287a16587b265a1b287a186a1656194)) = box26365_13_gram38_run32 := by decide +kernel

private theorem box26365_13_gram38_run : box26365_13_gram37_left.bind (run row26365Orientation.signs 40 0xb287a16587b265a1b287a186a165619487b2a821a297b2879162a74265a18761a261a186a1657194619465937142a821634091409130a276a1656394609465935293769274929072916296429042a261) = box26365_13_gram38_run32 :=
  run_from_eq row26365Orientation.signs 32 8 0xb287a16587b265a1b287a186a165619487b2a821a297b2879162a74265a18761a261a186a1657194619465937142a821634091409130a276a1656394609465935293769274929072916296429042a261 box26365_13_gram38_run0_eq (box26365_13_gram38_run32_eq)

private def box26365_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram38_run32 0 0 2 4 (-118559022093222) false).map Grid.toRows)
private def box26365_13_gram38_left : Option (Grid 12) := box26365_13_gram38_leftRows.map Grid.ofRows
private theorem box26365_13_gram38_left_eq : splitChild? row26365Orientation.signs box26365_13_gram38_run32 0 0 2 4 (-118559022093222) false = box26365_13_gram38_left := by decide +kernel

private def box26365_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram38_run32 0 0 2 4 (-118559022093222) true).map Grid.toRows)
private def box26365_13_gram38_right : Option (Grid 12) := box26365_13_gram38_rightRows.map Grid.ofRows
private theorem box26365_13_gram38_right_eq : splitChild? row26365Orientation.signs box26365_13_gram38_run32 0 0 2 4 (-118559022093222) true = box26365_13_gram38_right := by decide +kernel

private def box26365_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram38_left.bind (run row26365Orientation.signs 32 0xb472b462b681b281b671b471b27171b8b1a5b182b561b6a882b7b287b1a6b1a5a165619487b2b53265a1a861876191407140b6a8b2877196a1866194529387b2916296427642714290427042a8618261a82132402140))).map Grid.toRows)
private def box26365_13_gram39_run0 : Option (Grid 12) := box26365_13_gram39_run0Rows.map Grid.ofRows
private theorem box26365_13_gram39_run0_eq : (box26365_13_gram38_left.bind (run row26365Orientation.signs 32 0xb472b462b681b281b671b471b27171b8b1a5b182b561b6a882b7b287b1a6b1a5a165619487b2b53265a1a861876191407140b6a8b2877196a1866194529387b2916296427642714290427042a8618261a82132402140)) = box26365_13_gram39_run0 := by decide +kernel

private def box26365_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram39_run0.bind (run row26365Orientation.signs 11 0xb472b462b681b281b671b471b27171b8b1a5b182b561))).map Grid.toRows)
private def box26365_13_gram39_run32 : Option (Grid 12) := box26365_13_gram39_run32Rows.map Grid.ofRows
private theorem box26365_13_gram39_run32_eq : (box26365_13_gram39_run0.bind (run row26365Orientation.signs 11 0xb472b462b681b281b671b471b27171b8b1a5b182b561)) = box26365_13_gram39_run32 := by decide +kernel

private theorem box26365_13_gram39_run : box26365_13_gram38_left.bind (run row26365Orientation.signs 43 0xb472b462b681b281b671b471b27171b8b1a5b182b561b6a882b7b287b1a6b1a5a165619487b2b53265a1a861876191407140b6a8b2877196a1866194529387b2916296427642714290427042a8618261a82132402140) = box26365_13_gram39_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0xb472b462b681b281b671b471b27171b8b1a5b182b561b6a882b7b287b1a6b1a5a165619487b2b53265a1a861876191407140b6a8b2877196a1866194529387b2916296427642714290427042a8618261a82132402140 box26365_13_gram39_run0_eq (box26365_13_gram39_run32_eq)

def box26365_13_gram39 : Tree 12 := .close 43 0xb472b462b681b281b671b471b27171b8b1a5b182b561b6a882b7b287b1a6b1a5a165619487b2b53265a1a861876191407140b6a8b2877196a1866194529387b2916296427642714290427042a8618261a82132402140
private theorem box26365_13_gram39_checked : box26365_13_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram39_run (by decide +kernel)

private def box26365_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram38_right.bind (run row26365Orientation.signs 32 0xb082b0728032b281b27132402140b1a9b9a882b781a6a186b1a5a1656194986471427042b53265a1a8618761a951a8215321329084602160934091407140b287a1866194609487b276927492916296427142904270426042))).map Grid.toRows)
private def box26365_13_gram40_run0 : Option (Grid 12) := box26365_13_gram40_run0Rows.map Grid.ofRows
private theorem box26365_13_gram40_run0_eq : (box26365_13_gram38_right.bind (run row26365Orientation.signs 32 0xb082b0728032b281b27132402140b1a9b9a882b781a6a186b1a5a1656194986471427042b53265a1a8618761a951a8215321329084602160934091407140b287a1866194609487b276927492916296427142904270426042)) = box26365_13_gram40_run0 := by decide +kernel

private def box26365_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram40_run0.bind (run row26365Orientation.signs 12 0xb082b0728032b281b27132402140b1a9b9a882b781a6a186))).map Grid.toRows)
private def box26365_13_gram40_run32 : Option (Grid 12) := box26365_13_gram40_run32Rows.map Grid.ofRows
private theorem box26365_13_gram40_run32_eq : (box26365_13_gram40_run0.bind (run row26365Orientation.signs 12 0xb082b0728032b281b27132402140b1a9b9a882b781a6a186)) = box26365_13_gram40_run32 := by decide +kernel

private theorem box26365_13_gram40_run : box26365_13_gram38_right.bind (run row26365Orientation.signs 44 0xb082b0728032b281b27132402140b1a9b9a882b781a6a186b1a5a1656194986471427042b53265a1a8618761a951a8215321329084602160934091407140b287a1866194609487b276927492916296427142904270426042) = box26365_13_gram40_run32 :=
  run_from_eq row26365Orientation.signs 32 12 0xb082b0728032b281b27132402140b1a9b9a882b781a6a186b1a5a1656194986471427042b53265a1a8618761a951a8215321329084602160934091407140b287a1866194609487b276927492916296427142904270426042 box26365_13_gram40_run0_eq (box26365_13_gram40_run32_eq)

def box26365_13_gram40 : Tree 12 := .close 44 0xb082b0728032b281b27132402140b1a9b9a882b781a6a186b1a5a1656194986471427042b53265a1a8618761a951a8215321329084602160934091407140b287a1866194609487b276927492916296427142904270426042
private theorem box26365_13_gram40_checked : box26365_13_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram40_run (by decide +kernel)

def box26365_13_gram38 : Tree 12 := .split 40 0xb287a16587b265a1b287a186a165619487b2a821a297b2879162a74265a18761a261a186a1657194619465937142a821634091409130a276a1656394609465935293769274929072916296429042a261 2 4 (-118559022093222) box26365_13_gram39 box26365_13_gram40
private theorem box26365_13_gram38_checked : box26365_13_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram38_run box26365_13_gram38_left_eq box26365_13_gram38_right_eq box26365_13_gram39_checked box26365_13_gram40_checked

private def box26365_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram37_right.bind (run row26365Orientation.signs 32 0xa186a1656194a821a2979162a74265a18761a261a186a165719461946593a8218521634091409130a276a165639460946593529376927492907291629642a261))).map Grid.toRows)
private def box26365_13_gram41_run0 : Option (Grid 12) := box26365_13_gram41_run0Rows.map Grid.ofRows
private theorem box26365_13_gram41_run0_eq : (box26365_13_gram37_right.bind (run row26365Orientation.signs 32 0xa186a1656194a821a2979162a74265a18761a261a186a165719461946593a8218521634091409130a276a165639460946593529376927492907291629642a261)) = box26365_13_gram41_run0 := by decide +kernel

private theorem box26365_13_gram41_run : box26365_13_gram37_right.bind (run row26365Orientation.signs 32 0xa186a1656194a821a2979162a74265a18761a261a186a165719461946593a8218521634091409130a276a165639460946593529376927492907291629642a261) = box26365_13_gram41_run0 :=
  box26365_13_gram41_run0_eq

private def box26365_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram41_run0 0 0 2 4 (-118559022093222) false).map Grid.toRows)
private def box26365_13_gram41_left : Option (Grid 12) := box26365_13_gram41_leftRows.map Grid.ofRows
private theorem box26365_13_gram41_left_eq : splitChild? row26365Orientation.signs box26365_13_gram41_run0 0 0 2 4 (-118559022093222) false = box26365_13_gram41_left := by decide +kernel

private def box26365_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram41_run0 0 0 2 4 (-118559022093222) true).map Grid.toRows)
private def box26365_13_gram41_right : Option (Grid 12) := box26365_13_gram41_rightRows.map Grid.ofRows
private theorem box26365_13_gram41_right_eq : splitChild? row26365Orientation.signs box26365_13_gram41_run0 0 0 2 4 (-118559022093222) true = box26365_13_gram41_right := by decide +kernel

private def box26365_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram41_left.bind (run row26365Orientation.signs 32 0x71b881b771b6b1a5a165b582b182b53265a1b68185bab287b1a6a186b1a5a165619487b2b382b53285615321b6a882b7b28765a1a8618761a82191407140a297a186a165719461945293769274929162a742964271429042704265a1a261826132402140))).map Grid.toRows)
private def box26365_13_gram42_run0 : Option (Grid 12) := box26365_13_gram42_run0Rows.map Grid.ofRows
private theorem box26365_13_gram42_run0_eq : (box26365_13_gram41_left.bind (run row26365Orientation.signs 32 0x71b881b771b6b1a5a165b582b182b53265a1b68185bab287b1a6a186b1a5a165619487b2b382b53285615321b6a882b7b28765a1a8618761a82191407140a297a186a165719461945293769274929162a742964271429042704265a1a261826132402140)) = box26365_13_gram42_run0 := by decide +kernel

private def box26365_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram42_run0.bind (run row26365Orientation.signs 18 0x71b881b771b6b1a5a165b582b182b53265a1b68185bab287b1a6a186b1a5a165619487b2))).map Grid.toRows)
private def box26365_13_gram42_run32 : Option (Grid 12) := box26365_13_gram42_run32Rows.map Grid.ofRows
private theorem box26365_13_gram42_run32_eq : (box26365_13_gram42_run0.bind (run row26365Orientation.signs 18 0x71b881b771b6b1a5a165b582b182b53265a1b68185bab287b1a6a186b1a5a165619487b2)) = box26365_13_gram42_run32 := by decide +kernel

private theorem box26365_13_gram42_run : box26365_13_gram41_left.bind (run row26365Orientation.signs 50 0x71b881b771b6b1a5a165b582b182b53265a1b68185bab287b1a6a186b1a5a165619487b2b382b53285615321b6a882b7b28765a1a8618761a82191407140a297a186a165719461945293769274929162a742964271429042704265a1a261826132402140) = box26365_13_gram42_run32 :=
  run_from_eq row26365Orientation.signs 32 18 0x71b881b771b6b1a5a165b582b182b53265a1b68185bab287b1a6a186b1a5a165619487b2b382b53285615321b6a882b7b28765a1a8618761a82191407140a297a186a165719461945293769274929162a742964271429042704265a1a261826132402140 box26365_13_gram42_run0_eq (box26365_13_gram42_run32_eq)

def box26365_13_gram42 : Tree 12 := .close 50 0x71b881b771b6b1a5a165b582b182b53265a1b68185bab287b1a6a186b1a5a165619487b2b382b53285615321b6a882b7b28765a1a8618761a82191407140a297a186a165719461945293769274929162a742964271429042704265a1a261826132402140
private theorem box26365_13_gram42_checked : box26365_13_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram42_run (by decide +kernel)

private def box26365_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram41_right.bind (run row26365Orientation.signs 32 0xb182b152b532813252a1b271a26132402140b1a9b9a882b7a186b1a56174986452937142b532a8618761a951a82153213290846021609340914071406140b287a1866194609487647692749296427142904270426042))).map Grid.toRows)
private def box26365_13_gram43_run0 : Option (Grid 12) := box26365_13_gram43_run0Rows.map Grid.ofRows
private theorem box26365_13_gram43_run0_eq : (box26365_13_gram41_right.bind (run row26365Orientation.signs 32 0xb182b152b532813252a1b271a26132402140b1a9b9a882b7a186b1a56174986452937142b532a8618761a951a82153213290846021609340914071406140b287a1866194609487647692749296427142904270426042)) = box26365_13_gram43_run0 := by decide +kernel

private def box26365_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram43_run0.bind (run row26365Orientation.signs 11 0xb182b152b532813252a1b271a26132402140b1a9b9a8))).map Grid.toRows)
private def box26365_13_gram43_run32 : Option (Grid 12) := box26365_13_gram43_run32Rows.map Grid.ofRows
private theorem box26365_13_gram43_run32_eq : (box26365_13_gram43_run0.bind (run row26365Orientation.signs 11 0xb182b152b532813252a1b271a26132402140b1a9b9a8)) = box26365_13_gram43_run32 := by decide +kernel

private theorem box26365_13_gram43_run : box26365_13_gram41_right.bind (run row26365Orientation.signs 43 0xb182b152b532813252a1b271a26132402140b1a9b9a882b7a186b1a56174986452937142b532a8618761a951a82153213290846021609340914071406140b287a1866194609487647692749296427142904270426042) = box26365_13_gram43_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0xb182b152b532813252a1b271a26132402140b1a9b9a882b7a186b1a56174986452937142b532a8618761a951a82153213290846021609340914071406140b287a1866194609487647692749296427142904270426042 box26365_13_gram43_run0_eq (box26365_13_gram43_run32_eq)

def box26365_13_gram43 : Tree 12 := .close 43 0xb182b152b532813252a1b271a26132402140b1a9b9a882b7a186b1a56174986452937142b532a8618761a951a82153213290846021609340914071406140b287a1866194609487647692749296427142904270426042
private theorem box26365_13_gram43_checked : box26365_13_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram43_run (by decide +kernel)

def box26365_13_gram41 : Tree 12 := .split 32 0xa186a1656194a821a2979162a74265a18761a261a186a165719461946593a8218521634091409130a276a165639460946593529376927492907291629642a261 2 4 (-118559022093222) box26365_13_gram42 box26365_13_gram43
private theorem box26365_13_gram41_checked : box26365_13_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram41_run box26365_13_gram41_left_eq box26365_13_gram41_right_eq box26365_13_gram42_checked box26365_13_gram43_checked

def box26365_13_gram37 : Tree 12 := .split 2 0x90423240 2 9 (-180635346189754) box26365_13_gram38 box26365_13_gram41
private theorem box26365_13_gram37_checked : box26365_13_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram37_run box26365_13_gram37_left_eq box26365_13_gram37_right_eq box26365_13_gram38_checked box26365_13_gram41_checked

private def box26365_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram36_right.bind (run row26365Orientation.signs 32 0xb182b172b2818261b297b1a5a165b97271426142b532813265a152a1a2618261526132415321b98098602140b287b1a6a186a165b0a471946194219498648764a06465935293b4838043b072764270426042a8218460934063409140a297a165916563946094a26465937492a74296429042a261))).map Grid.toRows)
private def box26365_13_gram44_run0 : Option (Grid 12) := box26365_13_gram44_run0Rows.map Grid.ofRows
private theorem box26365_13_gram44_run0_eq : (box26365_13_gram36_right.bind (run row26365Orientation.signs 32 0xb182b172b2818261b297b1a5a165b97271426142b532813265a152a1a2618261526132415321b98098602140b287b1a6a186a165b0a471946194219498648764a06465935293b4838043b072764270426042a8218460934063409140a297a165916563946094a26465937492a74296429042a261)) = box26365_13_gram44_run0 := by decide +kernel

private def box26365_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram44_run0.bind (run row26365Orientation.signs 26 0xb182b172b2818261b297b1a5a165b97271426142b532813265a152a1a2618261526132415321b98098602140b287b1a6a186a165))).map Grid.toRows)
private def box26365_13_gram44_run32 : Option (Grid 12) := box26365_13_gram44_run32Rows.map Grid.ofRows
private theorem box26365_13_gram44_run32_eq : (box26365_13_gram44_run0.bind (run row26365Orientation.signs 26 0xb182b172b2818261b297b1a5a165b97271426142b532813265a152a1a2618261526132415321b98098602140b287b1a6a186a165)) = box26365_13_gram44_run32 := by decide +kernel

private theorem box26365_13_gram44_run : box26365_13_gram36_right.bind (run row26365Orientation.signs 58 0xb182b172b2818261b297b1a5a165b97271426142b532813265a152a1a2618261526132415321b98098602140b287b1a6a186a165b0a471946194219498648764a06465935293b4838043b072764270426042a8218460934063409140a297a165916563946094a26465937492a74296429042a261) = box26365_13_gram44_run32 :=
  run_from_eq row26365Orientation.signs 32 26 0xb182b172b2818261b297b1a5a165b97271426142b532813265a152a1a2618261526132415321b98098602140b287b1a6a186a165b0a471946194219498648764a06465935293b4838043b072764270426042a8218460934063409140a297a165916563946094a26465937492a74296429042a261 box26365_13_gram44_run0_eq (box26365_13_gram44_run32_eq)

def box26365_13_gram44 : Tree 12 := .close 58 0xb182b172b2818261b297b1a5a165b97271426142b532813265a152a1a2618261526132415321b98098602140b287b1a6a186a165b0a471946194219498648764a06465935293b4838043b072764270426042a8218460934063409140a297a165916563946094a26465937492a74296429042a261
private theorem box26365_13_gram44_checked : box26365_13_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram44_run (by decide +kernel)

def box26365_13_gram36 : Tree 12 := .split 5 0x90726352704252937492 2 4 (-114718709138019) box26365_13_gram37 box26365_13_gram44
private theorem box26365_13_gram36_checked : box26365_13_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram36_run box26365_13_gram36_left_eq box26365_13_gram36_right_eq box26365_13_gram37_checked box26365_13_gram44_checked

private def box26365_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram35_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_13_gram45_run0 : Option (Grid 12) := box26365_13_gram45_run0Rows.map Grid.ofRows
private theorem box26365_13_gram45_run0_eq : (box26365_13_gram35_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_13_gram45_run0 := by decide +kernel

private theorem box26365_13_gram45_run : box26365_13_gram35_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_13_gram45_run0 :=
  box26365_13_gram45_run0_eq

private def box26365_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram45_run0 0 0 2 4 (-114718709138019) false).map Grid.toRows)
private def box26365_13_gram45_left : Option (Grid 12) := box26365_13_gram45_leftRows.map Grid.ofRows
private theorem box26365_13_gram45_left_eq : splitChild? row26365Orientation.signs box26365_13_gram45_run0 0 0 2 4 (-114718709138019) false = box26365_13_gram45_left := by decide +kernel

private def box26365_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram45_run0 0 0 2 4 (-114718709138019) true).map Grid.toRows)
private def box26365_13_gram45_right : Option (Grid 12) := box26365_13_gram45_rightRows.map Grid.ofRows
private theorem box26365_13_gram45_right_eq : splitChild? row26365Orientation.signs box26365_13_gram45_run0 0 0 2 4 (-114718709138019) true = box26365_13_gram45_right := by decide +kernel

private def box26365_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram45_left.bind (run row26365Orientation.signs 3 0x904270423240))).map Grid.toRows)
private def box26365_13_gram46_run0 : Option (Grid 12) := box26365_13_gram46_run0Rows.map Grid.ofRows
private theorem box26365_13_gram46_run0_eq : (box26365_13_gram45_left.bind (run row26365Orientation.signs 3 0x904270423240)) = box26365_13_gram46_run0 := by decide +kernel

private theorem box26365_13_gram46_run : box26365_13_gram45_left.bind (run row26365Orientation.signs 3 0x904270423240) = box26365_13_gram46_run0 :=
  box26365_13_gram46_run0_eq

private def box26365_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram46_run0 0 0 2 9 (-169305490331426) false).map Grid.toRows)
private def box26365_13_gram46_left : Option (Grid 12) := box26365_13_gram46_leftRows.map Grid.ofRows
private theorem box26365_13_gram46_left_eq : splitChild? row26365Orientation.signs box26365_13_gram46_run0 0 0 2 9 (-169305490331426) false = box26365_13_gram46_left := by decide +kernel

private def box26365_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram46_run0 0 0 2 9 (-169305490331426) true).map Grid.toRows)
private def box26365_13_gram46_right : Option (Grid 12) := box26365_13_gram46_rightRows.map Grid.ofRows
private theorem box26365_13_gram46_right_eq : splitChild? row26365Orientation.signs box26365_13_gram46_run0 0 0 2 9 (-169305490331426) true = box26365_13_gram46_right := by decide +kernel

private def box26365_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram46_left.bind (run row26365Orientation.signs 32 0xa186a16565a18761a821a297a186a16561949162a74265a1a261a821a297a186a165719461946593a7427142a82191409130a297a16563946593529376927492907296429042))).map Grid.toRows)
private def box26365_13_gram47_run0 : Option (Grid 12) := box26365_13_gram47_run0Rows.map Grid.ofRows
private theorem box26365_13_gram47_run0_eq : (box26365_13_gram46_left.bind (run row26365Orientation.signs 32 0xa186a16565a18761a821a297a186a16561949162a74265a1a261a821a297a186a165719461946593a7427142a82191409130a297a16563946593529376927492907296429042)) = box26365_13_gram47_run0 := by decide +kernel

private def box26365_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram47_run0.bind (run row26365Orientation.signs 3 0xa186a16565a1))).map Grid.toRows)
private def box26365_13_gram47_run32 : Option (Grid 12) := box26365_13_gram47_run32Rows.map Grid.ofRows
private theorem box26365_13_gram47_run32_eq : (box26365_13_gram47_run0.bind (run row26365Orientation.signs 3 0xa186a16565a1)) = box26365_13_gram47_run32 := by decide +kernel

private theorem box26365_13_gram47_run : box26365_13_gram46_left.bind (run row26365Orientation.signs 35 0xa186a16565a18761a821a297a186a16561949162a74265a1a261a821a297a186a165719461946593a7427142a82191409130a297a16563946593529376927492907296429042) = box26365_13_gram47_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0xa186a16565a18761a821a297a186a16561949162a74265a1a261a821a297a186a165719461946593a7427142a82191409130a297a16563946593529376927492907296429042 box26365_13_gram47_run0_eq (box26365_13_gram47_run32_eq)

private def box26365_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram47_run32 0 0 2 4 (-118559022093222) false).map Grid.toRows)
private def box26365_13_gram47_left : Option (Grid 12) := box26365_13_gram47_leftRows.map Grid.ofRows
private theorem box26365_13_gram47_left_eq : splitChild? row26365Orientation.signs box26365_13_gram47_run32 0 0 2 4 (-118559022093222) false = box26365_13_gram47_left := by decide +kernel

private def box26365_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram47_run32 0 0 2 4 (-118559022093222) true).map Grid.toRows)
private def box26365_13_gram47_right : Option (Grid 12) := box26365_13_gram47_rightRows.map Grid.ofRows
private theorem box26365_13_gram47_right_eq : splitChild? row26365Orientation.signs box26365_13_gram47_run32 0 0 2 4 (-118559022093222) true = box26365_13_gram47_right := by decide +kernel

private def box26365_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram47_left.bind (run row26365Orientation.signs 32 0xb681b671b1a6b1a5b582b5328532b681b321532185bab6a882b7b287b1a6b1a5529387b2b532a8618761a8215321714082b7a297b287a186a165619487645293b6929162a74276427142704265a18761a261532191407140a186a165719461947692749291629642714290427042843265a1a82132402140))).map Grid.toRows)
private def box26365_13_gram48_run0 : Option (Grid 12) := box26365_13_gram48_run0Rows.map Grid.ofRows
private theorem box26365_13_gram48_run0_eq : (box26365_13_gram47_left.bind (run row26365Orientation.signs 32 0xb681b671b1a6b1a5b582b5328532b681b321532185bab6a882b7b287b1a6b1a5529387b2b532a8618761a8215321714082b7a297b287a186a165619487645293b6929162a74276427142704265a18761a261532191407140a186a165719461947692749291629642714290427042843265a1a82132402140)) = box26365_13_gram48_run0 := by decide +kernel

private def box26365_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram48_run0.bind (run row26365Orientation.signs 28 0xb681b671b1a6b1a5b582b5328532b681b321532185bab6a882b7b287b1a6b1a5529387b2b532a8618761a8215321714082b7a297b287a186))).map Grid.toRows)
private def box26365_13_gram48_run32 : Option (Grid 12) := box26365_13_gram48_run32Rows.map Grid.ofRows
private theorem box26365_13_gram48_run32_eq : (box26365_13_gram48_run0.bind (run row26365Orientation.signs 28 0xb681b671b1a6b1a5b582b5328532b681b321532185bab6a882b7b287b1a6b1a5529387b2b532a8618761a8215321714082b7a297b287a186)) = box26365_13_gram48_run32 := by decide +kernel

private theorem box26365_13_gram48_run : box26365_13_gram47_left.bind (run row26365Orientation.signs 60 0xb681b671b1a6b1a5b582b5328532b681b321532185bab6a882b7b287b1a6b1a5529387b2b532a8618761a8215321714082b7a297b287a186a165619487645293b6929162a74276427142704265a18761a261532191407140a186a165719461947692749291629642714290427042843265a1a82132402140) = box26365_13_gram48_run32 :=
  run_from_eq row26365Orientation.signs 32 28 0xb681b671b1a6b1a5b582b5328532b681b321532185bab6a882b7b287b1a6b1a5529387b2b532a8618761a8215321714082b7a297b287a186a165619487645293b6929162a74276427142704265a18761a261532191407140a186a165719461947692749291629642714290427042843265a1a82132402140 box26365_13_gram48_run0_eq (box26365_13_gram48_run32_eq)

def box26365_13_gram48 : Tree 12 := .close 60 0xb681b671b1a6b1a5b582b5328532b681b321532185bab6a882b7b287b1a6b1a5529387b2b532a8618761a8215321714082b7a297b287a186a165619487645293b6929162a74276427142704265a18761a261532191407140a186a165719461947692749291629642714290427042843265a1a82132402140
private theorem box26365_13_gram48_checked : box26365_13_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram48_run (by decide +kernel)

private def box26365_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram47_right.bind (run row26365Orientation.signs 32 0xb182b172b1527142813252a1b281b271a2613240214082b7b1a681a6a186b1a5a16561747142b53265a18761532132902160934071406140b287a186619460948764b69276927492916296427142904270426042))).map Grid.toRows)
private def box26365_13_gram49_run0 : Option (Grid 12) := box26365_13_gram49_run0Rows.map Grid.ofRows
private theorem box26365_13_gram49_run0_eq : (box26365_13_gram47_right.bind (run row26365Orientation.signs 32 0xb182b172b1527142813252a1b281b271a2613240214082b7b1a681a6a186b1a5a16561747142b53265a18761532132902160934071406140b287a186619460948764b69276927492916296427142904270426042)) = box26365_13_gram49_run0 := by decide +kernel

private def box26365_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram49_run0.bind (run row26365Orientation.signs 10 0xb182b172b1527142813252a1b281b271a2613240))).map Grid.toRows)
private def box26365_13_gram49_run32 : Option (Grid 12) := box26365_13_gram49_run32Rows.map Grid.ofRows
private theorem box26365_13_gram49_run32_eq : (box26365_13_gram49_run0.bind (run row26365Orientation.signs 10 0xb182b172b1527142813252a1b281b271a2613240)) = box26365_13_gram49_run32 := by decide +kernel

private theorem box26365_13_gram49_run : box26365_13_gram47_right.bind (run row26365Orientation.signs 42 0xb182b172b1527142813252a1b281b271a2613240214082b7b1a681a6a186b1a5a16561747142b53265a18761532132902160934071406140b287a186619460948764b69276927492916296427142904270426042) = box26365_13_gram49_run32 :=
  run_from_eq row26365Orientation.signs 32 10 0xb182b172b1527142813252a1b281b271a2613240214082b7b1a681a6a186b1a5a16561747142b53265a18761532132902160934071406140b287a186619460948764b69276927492916296427142904270426042 box26365_13_gram49_run0_eq (box26365_13_gram49_run32_eq)

def box26365_13_gram49 : Tree 12 := .close 42 0xb182b172b1527142813252a1b281b271a2613240214082b7b1a681a6a186b1a5a16561747142b53265a18761532132902160934071406140b287a186619460948764b69276927492916296427142904270426042
private theorem box26365_13_gram49_checked : box26365_13_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram49_run (by decide +kernel)

def box26365_13_gram47 : Tree 12 := .split 35 0xa186a16565a18761a821a297a186a16561949162a74265a1a261a821a297a186a165719461946593a7427142a82191409130a297a16563946593529376927492907296429042 2 4 (-118559022093222) box26365_13_gram48 box26365_13_gram49
private theorem box26365_13_gram47_checked : box26365_13_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram47_run box26365_13_gram47_left_eq box26365_13_gram47_right_eq box26365_13_gram48_checked box26365_13_gram49_checked

private def box26365_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram46_right.bind (run row26365Orientation.signs 15 0xa261a297a186a742a82191409130a297a165659352937492639290729642))).map Grid.toRows)
private def box26365_13_gram50_run0 : Option (Grid 12) := box26365_13_gram50_run0Rows.map Grid.ofRows
private theorem box26365_13_gram50_run0_eq : (box26365_13_gram46_right.bind (run row26365Orientation.signs 15 0xa261a297a186a742a82191409130a297a165659352937492639290729642)) = box26365_13_gram50_run0 := by decide +kernel

private theorem box26365_13_gram50_run : box26365_13_gram46_right.bind (run row26365Orientation.signs 15 0xa261a297a186a742a82191409130a297a165659352937492639290729642) = box26365_13_gram50_run0 :=
  box26365_13_gram50_run0_eq

private def box26365_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram50_run0 0 0 2 4 (-118559022093222) false).map Grid.toRows)
private def box26365_13_gram50_left : Option (Grid 12) := box26365_13_gram50_leftRows.map Grid.ofRows
private theorem box26365_13_gram50_left_eq : splitChild? row26365Orientation.signs box26365_13_gram50_run0 0 0 2 4 (-118559022093222) false = box26365_13_gram50_left := by decide +kernel

private def box26365_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram50_run0 0 0 2 4 (-118559022093222) true).map Grid.toRows)
private def box26365_13_gram50_right : Option (Grid 12) := box26365_13_gram50_rightRows.map Grid.ofRows
private theorem box26365_13_gram50_right_eq : splitChild? row26365Orientation.signs box26365_13_gram50_run0 0 0 2 4 (-118559022093222) true = box26365_13_gram50_right := by decide +kernel

private def box26365_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram50_left.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b932b281b297b1a5a165b483b582b382b972b932b532853265a1b32185ba82b7b287b1a6a186b1a5a165529387b2b692b382b53265a18761a8215321714082b7b287a186617487645293764271427042876171407194619480437692749291629642714270428432532132402140))).map Grid.toRows)
private def box26365_13_gram51_run0 : Option (Grid 12) := box26365_13_gram51_run0Rows.map Grid.ofRows
private theorem box26365_13_gram51_run0_eq : (box26365_13_gram50_left.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b932b281b297b1a5a165b483b582b382b972b932b532853265a1b32185ba82b7b287b1a6a186b1a5a165529387b2b692b382b53265a18761a8215321714082b7b287a186617487645293764271427042876171407194619480437692749291629642714270428432532132402140)) = box26365_13_gram51_run0 := by decide +kernel

private def box26365_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram51_run0.bind (run row26365Orientation.signs 30 0xb043b392b382b082b972b472b072b932b281b297b1a5a165b483b582b382b972b932b532853265a1b32185ba82b7b287b1a6a186b1a5a165529387b2))).map Grid.toRows)
private def box26365_13_gram51_run32 : Option (Grid 12) := box26365_13_gram51_run32Rows.map Grid.ofRows
private theorem box26365_13_gram51_run32_eq : (box26365_13_gram51_run0.bind (run row26365Orientation.signs 30 0xb043b392b382b082b972b472b072b932b281b297b1a5a165b483b582b382b972b932b532853265a1b32185ba82b7b287b1a6a186b1a5a165529387b2)) = box26365_13_gram51_run32 := by decide +kernel

private theorem box26365_13_gram51_run : box26365_13_gram50_left.bind (run row26365Orientation.signs 62 0xb043b392b382b082b972b472b072b932b281b297b1a5a165b483b582b382b972b932b532853265a1b32185ba82b7b287b1a6a186b1a5a165529387b2b692b382b53265a18761a8215321714082b7b287a186617487645293764271427042876171407194619480437692749291629642714270428432532132402140) = box26365_13_gram51_run32 :=
  run_from_eq row26365Orientation.signs 32 30 0xb043b392b382b082b972b472b072b932b281b297b1a5a165b483b582b382b972b932b532853265a1b32185ba82b7b287b1a6a186b1a5a165529387b2b692b382b53265a18761a8215321714082b7b287a186617487645293764271427042876171407194619480437692749291629642714270428432532132402140 box26365_13_gram51_run0_eq (box26365_13_gram51_run32_eq)

def box26365_13_gram51 : Tree 12 := .close 62 0xb043b392b382b082b972b472b072b932b281b297b1a5a165b483b582b382b972b932b532853265a1b32185ba82b7b287b1a6a186b1a5a165529387b2b692b382b53265a18761a8215321714082b7b287a186617487645293764271427042876171407194619480437692749291629642714270428432532132402140
private theorem box26365_13_gram51_checked : box26365_13_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram51_run (by decide +kernel)

private def box26365_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram50_right.bind (run row26365Orientation.signs 14 0x61a5659353212160934063406140a18661946094964290426042a821))).map Grid.toRows)
private def box26365_13_gram52_run0 : Option (Grid 12) := box26365_13_gram52_run0Rows.map Grid.ofRows
private theorem box26365_13_gram52_run0_eq : (box26365_13_gram50_right.bind (run row26365Orientation.signs 14 0x61a5659353212160934063406140a18661946094964290426042a821)) = box26365_13_gram52_run0 := by decide +kernel

private theorem box26365_13_gram52_run : box26365_13_gram50_right.bind (run row26365Orientation.signs 14 0x61a5659353212160934063406140a18661946094964290426042a821) = box26365_13_gram52_run0 :=
  box26365_13_gram52_run0_eq

def box26365_13_gram52 : Tree 12 := .close 14 0x61a5659353212160934063406140a18661946094964290426042a821
private theorem box26365_13_gram52_checked : box26365_13_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram52_run (by decide +kernel)

def box26365_13_gram50 : Tree 12 := .split 15 0xa261a297a186a742a82191409130a297a165659352937492639290729642 2 4 (-118559022093222) box26365_13_gram51 box26365_13_gram52
private theorem box26365_13_gram50_checked : box26365_13_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram50_run box26365_13_gram50_left_eq box26365_13_gram50_right_eq box26365_13_gram51_checked box26365_13_gram52_checked

def box26365_13_gram46 : Tree 12 := .split 3 0x904270423240 2 9 (-169305490331426) box26365_13_gram47 box26365_13_gram50
private theorem box26365_13_gram46_checked : box26365_13_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram46_run box26365_13_gram46_left_eq box26365_13_gram46_right_eq box26365_13_gram47_checked box26365_13_gram50_checked

private def box26365_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram45_right.bind (run row26365Orientation.signs 32 0xb182b172b2818261b287b1a6a186b1a571426142b532813252a18761a26182613241872153212140b2877196a186a16561942194876465935293a821329084609340634091409130a297a16563946094a26465937492a7429642764271429042))).map Grid.toRows)
private def box26365_13_gram53_run0 : Option (Grid 12) := box26365_13_gram53_run0Rows.map Grid.ofRows
private theorem box26365_13_gram53_run0_eq : (box26365_13_gram45_right.bind (run row26365Orientation.signs 32 0xb182b172b2818261b287b1a6a186b1a571426142b532813252a18761a26182613241872153212140b2877196a186a16561942194876465935293a821329084609340634091409130a297a16563946094a26465937492a7429642764271429042)) = box26365_13_gram53_run0 := by decide +kernel

private def box26365_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram53_run0.bind (run row26365Orientation.signs 16 0xb182b172b2818261b287b1a6a186b1a571426142b532813252a18761a2618261))).map Grid.toRows)
private def box26365_13_gram53_run32 : Option (Grid 12) := box26365_13_gram53_run32Rows.map Grid.ofRows
private theorem box26365_13_gram53_run32_eq : (box26365_13_gram53_run0.bind (run row26365Orientation.signs 16 0xb182b172b2818261b287b1a6a186b1a571426142b532813252a18761a2618261)) = box26365_13_gram53_run32 := by decide +kernel

private theorem box26365_13_gram53_run : box26365_13_gram45_right.bind (run row26365Orientation.signs 48 0xb182b172b2818261b287b1a6a186b1a571426142b532813252a18761a26182613241872153212140b2877196a186a16561942194876465935293a821329084609340634091409130a297a16563946094a26465937492a7429642764271429042) = box26365_13_gram53_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0xb182b172b2818261b287b1a6a186b1a571426142b532813252a18761a26182613241872153212140b2877196a186a16561942194876465935293a821329084609340634091409130a297a16563946094a26465937492a7429642764271429042 box26365_13_gram53_run0_eq (box26365_13_gram53_run32_eq)

def box26365_13_gram53 : Tree 12 := .close 48 0xb182b172b2818261b287b1a6a186b1a571426142b532813252a18761a26182613241872153212140b2877196a186a16561942194876465935293a821329084609340634091409130a297a16563946094a26465937492a7429642764271429042
private theorem box26365_13_gram53_checked : box26365_13_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram53_run (by decide +kernel)

def box26365_13_gram45 : Tree 12 := .split 3 0x907270427492 2 4 (-114718709138019) box26365_13_gram46 box26365_13_gram53
private theorem box26365_13_gram45_checked : box26365_13_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram45_run box26365_13_gram45_left_eq box26365_13_gram45_right_eq box26365_13_gram46_checked box26365_13_gram53_checked

def box26365_13_gram35 : Tree 12 := .split 0 0x0 2 9 (-174970418260590) box26365_13_gram36 box26365_13_gram45
theorem box26365_13_gram35_checked : box26365_13_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram35_run box26365_13_gram35_left_eq box26365_13_gram35_right_eq box26365_13_gram36_checked box26365_13_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
